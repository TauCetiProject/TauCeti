/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import TauCeti.Analysis.Sobolev.GraphStep.Derivative
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Changes of variables in `W^{k,p}`

Let `E` be a finite-dimensional real normed space with an additive Haar measure, and let `X` be a
real Banach space.

An invertible affine map `x ↦ A x + b` of `E` which maps the open set `Ω'` into the open set `Ω`
pulls `W^{k,p}(Ω; X)` (`TauCeti.MemWkp`) back to `W^{k,p}(Ω'; X)`, for every order `k` and every
exponent `p`. The first weak derivative of `x ↦ u (A x + b)` in the direction `v` is the pullback of
that of `u` in the direction `A v`, and the higher orders follow by induction.

A nonlinear map `Φ` of class `Cᵏ` and `C¹` with invertible derivative does the same on every open
`Ω'` with compact closure on which it is controlled: there `DΦ` is bounded and its determinant is
bounded below. `Φ` need not be injective. The weak derivative of `u ∘ Φ` in the direction `v` is
`∑ⱼ (DΦ v)ⱼ (∂ⱼu) ∘ Φ`, in coordinates of `E`. So the induction also needs that `W^{k,p}` is stable
under finite sums of products with `Cᵏ` functions.

## Main results

* `TauCeti.MemWkp.comp_continuousLinearEquiv_add`: invertible affine maps act on `W^{k,p}`.
* `TauCeti.memWkp_sum_contDiffOn_smul`: finite sums `∑ᵢ ψᵢ uᵢ` with `ψᵢ` of class `Cᵏ` and
  `uᵢ ∈ W^{k,p}`.
* `TauCeti.MemWkp.comp_contDiffOn_diffeo`: maps of class `Cᵏ` with invertible derivative act on
  `W^{k,p}`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.6.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω Ω' : Opens E} {p : ℝ≥0∞} {k : ℕ} {u : E → X}

/-- **Affine changes of variables in `W^{k,p}`.** For `A : E ≃L[ℝ] E` and `b : E` with
`x ↦ A x + b` mapping `Ω'` into `Ω`, if `u ∈ W^{k,p}(Ω; X)` then `x ↦ u (A x + b)` lies in
`W^{k,p}(Ω'; X)`. -/
theorem MemWkp.comp_continuousLinearEquiv_add (hu : MemWkp k p Ω u μ) (A : E ≃L[ℝ] E) (b : E)
    (hΩ : MapsTo (fun x => A x + b) Ω' Ω) : MemWkp k p Ω' (fun x => u (A x + b)) μ := by
  have := hu.completeSpace
  have hLp {f : E → X} (hf : MemLp f p (μ.restrict Ω)) :
      MemLp (fun x => f (A x + b)) p (μ.restrict Ω') :=
    ((hf.comp_add_right_restrict_of_mapsTo (mapsTo_preimage (· + b) Ω)
      ).comp_continuousLinearEquiv_restrict_preimage A).mono_measure
        (Measure.restrict_mono_set μ hΩ)
  have h₀ {k : ℕ} {f : E → X} (hf : MemWkp k p Ω f μ) (v : Fin 0 → E) :
      ∃ f' : E → X, MemLp f' p (μ.restrict Ω') ∧
        HasWeakIteratedLineDerivOn μ Ω' (fun x => f (A x + b)) f' v :=
    ⟨_, hLp hf.memLp, hasWeakIteratedLineDerivOn_self
      ((hf.locallyIntegrableOn.comp_add_right_of_mapsTo (mapsTo_preimage (· + b) Ω)
        ).comp_continuousLinearEquiv_of_mapsTo A hΩ) v⟩
  induction k generalizing u with
  | zero =>
    refine memWkp_iff.2 ⟨hLp hu.memLp, fun n hn v => ?_⟩
    obtain rfl := Nat.le_zero.1 hn
    exact h₀ hu v
  | succ k ih =>
    refine memWkp_iff.2 ⟨hLp hu.memLp, fun n hn v => ?_⟩
    cases n with
    | zero => exact h₀ hu v
    | succ n =>
      -- The derivative of `u ∘ φ` in the direction `v 0` is `D (φ x) (A (v 0))`, of order `k`.
      obtain ⟨D, -, hD⟩ := hu.exists_memLp_hasWeakFDerivOn
      obtain ⟨g, hgp, hg⟩ := (ih ((hu.memWkp_of_hasWeakFDerivOn hD).clm_comp
        (ContinuousLinearMap.apply ℝ X (A (v 0))))).exists_hasWeakIteratedLineDerivOn
          (Nat.succ_le_succ_iff.1 hn) (Fin.tail v)
      refine ⟨g, hgp, ?_⟩
      simpa only [Fin.cons_self_tail] using HasWeakIteratedLineDerivOn.cons
        (hasWeakFDerivOn_iff.1 (hD.comp_continuousLinearEquiv_add A b hΩ) (v 0)) hg

/-- **Smooth coefficients in `W^{k,p}`.** Let `Ω` have compact closure in the open set `U`. If the
functions `ψ i` are `Cᵏ` on `U` and `u i ∈ W^{k,p}(Ω; X)` for `i` in a finite type, then
`∑ i, ψ i • u i ∈ W^{k,p}(Ω; X)`. -/
theorem memWkp_sum_contDiffOn_smul [CompleteSpace X] {ι : Type*} [Fintype ι] {ψ : ι → E → ℝ}
    {u : ι → E → X} {U : Set E} (hψ : ∀ i, ContDiffOn ℝ k (ψ i) U) (hU : IsOpen U)
    (hΩ : IsCompact (closure (Ω : Set E))) (hΩU : closure (Ω : Set E) ⊆ U)
    (hu : ∀ i, MemWkp k p Ω (u i) μ) : MemWkp k p Ω (fun x => ∑ i, ψ i x • u i x) μ := by
  have hΩ' : (Ω : Set E) ⊆ U := subset_closure.trans hΩU
  have hLp : MemLp (fun x => ∑ i, ψ i x • u i x) p (μ.restrict Ω) :=
    memLp_finsetSum _ fun i _ => ((hψ i).memWkp (p := ∞) hU hΩ hΩU).memLp.smul
      (hu i).memLp
  -- The derivative of the sum in the direction `e` is a sum of the same form over `ι ⊕ ι`.
  induction k generalizing ι with
  | zero =>
    refine memWkp_iff.2 ⟨hLp, fun n hn v => ?_⟩
    obtain rfl := Nat.le_zero.1 hn
    exact ⟨_, hLp, hasWeakIteratedLineDerivOn_self (locallyIntegrableOn_finsetSum _ fun i _ =>
      (hu i).locallyIntegrableOn.continuousOn_smul Ω.isOpen.isLocallyClosed
        ((hψ i).continuousOn.mono hΩ')) v⟩
  | succ k ih =>
    refine memWkp_succ_iff_forall_hasWeakLineDerivOn.2 ⟨hLp, fun e => ?_⟩
    choose D hD hDk using fun i => (memWkp_succ_iff_forall_hasWeakLineDerivOn.1 (hu i)).2 e
    refine ⟨_, HasWeakLineDerivOn.sum _ fun i _ =>
      (hD i).contDiffOn_smul_of_ne_zero ((hψ i).mono hΩ') (by simp), ?_⟩
    have hψ' (j : ι ⊕ ι) : ContDiffOn ℝ k
        (Sum.elim ψ (fun i x => fderiv ℝ (ψ i) x e) j) U := by
      cases j with
      | inl i => exact (hψ i).of_le (by exact_mod_cast k.le_succ)
      | inr i => exact ((hψ i).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    have hu' (j : ι ⊕ ι) : MemWkp k p Ω (Sum.elim D u j) μ := by
      cases j with
      | inl i => exact hDk i
      | inr i => exact (hu i).of_le k.le_succ
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib] using
      ih hψ' hu' (memLp_finsetSum _ fun j _ =>
        ((hψ' j).memWkp (p := ∞) hU hΩ hΩU).memLp.smul (hu' j).memLp)

/-- **Changes of variables in `W^{k,p}`.** Let `Ω'` have compact closure in the open set `U`, and
let `Φ` be `C¹` and `Cᵏ` on `U`, with invertible derivative on `closure Ω'`, which it maps into `Ω`.
If `u ∈ W^{k,p}(Ω; X)` then `u ∘ Φ ∈ W^{k,p}(Ω'; X)`. The map `Φ` need not be injective. For
`k ≥ 1` the first regularity hypothesis follows from the second. -/
theorem MemWkp.comp_contDiffOn_diffeo (hu : MemWkp k p Ω u μ) {Φ : E → E} {U : Set E}
    (hΦ₁ : ContDiffOn ℝ 1 Φ U) (hΦ : ContDiffOn ℝ k Φ U) (hU : IsOpen U)
    (hΩ' : IsCompact (closure (Ω' : Set E))) (hΩ'U : closure (Ω' : Set E) ⊆ U)
    (hdet : ∀ x ∈ closure (Ω' : Set E), (fderiv ℝ Φ x).det ≠ 0)
    (hmaps : MapsTo Φ (closure Ω') Ω) : MemWkp k p Ω' (fun x => u (Φ x)) μ := by
  have := hu.completeSpace
  have hsub : (Ω' : Set E) ⊆ closure Ω' := subset_closure
  have hLp {f : E → X} (hf : MemLp f p (μ.restrict Ω)) :
      MemLp (fun x => f (Φ x)) p (μ.restrict Ω') :=
    (MemLp.comp_restrict_of_isCompact (hf.mono_measure
      (Measure.restrict_mono_set μ hmaps.image_subset)) hU hΦ₁ hdet hΩ' hΩ'U).mono_measure
        (Measure.restrict_mono_set μ hsub)
  induction k generalizing u with
  | zero =>
    refine memWkp_iff.2 ⟨hLp hu.memLp, fun n hn v => ?_⟩
    obtain rfl := Nat.le_zero.1 hn
    exact ⟨_, hLp hu.memLp, hasWeakIteratedLineDerivOn_self
      (hu.locallyIntegrableOn.comp_contDiffOn_diffeo Ω'.isOpen (hΦ₁.mono (hsub.trans hΩ'U))
        (fun x hx => hdet x (hsub hx)) (hmaps.mono_left hsub)) v⟩
  | succ k ih =>
    refine memWkp_succ_iff_forall_hasWeakLineDerivOn.2 ⟨hLp hu.memLp, fun e => ?_⟩
    obtain ⟨D, -, hD⟩ := hu.exists_memLp_hasWeakFDerivOn
    refine ⟨_, (hD.comp_contDiffOn_diffeo (hΦ₁.mono (hsub.trans hΩ'U))
      (fun x hx => hdet x (hsub hx)) (hmaps.mono_left hsub)).hasWeakLineDerivOn e, ?_⟩
    -- Expand `DΦ(x) e` in a basis `b` of `E`: the derivative is `∑ⱼ (DΦ(x) e)ⱼ • D (Φ x) (b j)`.
    let b := Module.finBasis ℝ E
    have hsum := memWkp_sum_contDiffOn_smul (Ω := Ω') (μ := μ) (p := p) (k := k)
      (ψ := fun j x => LinearMap.toContinuousLinearMap (b.coord j) (fderiv ℝ Φ x e))
      (u := fun j x => D (Φ x) (b j))
      (fun j => (ContinuousLinearMap.contDiff _).comp_contDiffOn
        ((hΦ.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)) hU hΩ' hΩ'U
      fun j => ih ((hu.memWkp_of_hasWeakFDerivOn hD).clm_comp
        (ContinuousLinearMap.apply ℝ X (b j))) (hΦ.of_le (by exact_mod_cast k.le_succ))
    refine hsum.congr_ae (.of_forall fun x => ?_)
    simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
      ContinuousLinearMap.comp_apply]
    conv_rhs => rw [← b.sum_repr (fderiv ℝ Φ x e)]
    simp only [map_sum, map_smul]

end TauCeti
