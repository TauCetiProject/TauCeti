/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Basic
-- Private: used only inside proofs.
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.GraphStep.Coordinates
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Smooth compactly supported fields are dense in vector-valued `W^{1,p}(ℝⁿ)`

For a real Banach space `F` and `1 ≤ p < ∞`, every element of the first-order weak-derivative
graph over `Lᵖ(ℝⁿ, F)` is a limit of the graph elements of smooth compactly supported fields
`ℝⁿ → F` (`TauCeti.WeakDerivStep.dense_setOf_exists_contDiff_hasCompactSupport`). A priori
estimates proved for smooth compactly supported fields therefore extend to the whole Sobolev space
by continuity. No finite dimensionality of `F` is assumed, so this applies to paths in an
infinite-dimensional Hilbert space, the setting of the linearized operators `d/ds + A(s)` on a
strip.

The proof mollifies, then cuts off. Convolving a field `u` with weak derivative `Du` against a
normalized smooth bump gives a smooth field whose classical derivative is the mollification of
`Du` (`TauCeti.HasWeakFDerivOn.hasFDerivAt_convolution_right`), and the mollifications converge to
`u` and `Du` in `Lᵖ` (`TauCeti.tendsto_eLpNorm_normed_convolution_sub`). A smooth field with
derivative in `Lᵖ` is in turn the limit of its products with the expanding cutoffs `χ (x / n)`
(`TauCeti.exists_contDiff_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub`), and a smooth
compactly supported field has its classical derivative as weak derivative
(`TauCeti.WeakDerivStep.exists_prev_ae_eq_and_weakFDeriv_ae_eq_of_differentiableOn`).

## Main declarations

* `TauCeti.WeakDerivStep.dense_setOf_exists_contDiff_hasCompactSupport`: the fields with a smooth
  compactly supported representative are dense.
* `TauCeti.WeakDerivStep.induction_on_contDiff_hasCompactSupport`: a closed property that holds for
  the fields with a smooth compactly supported representative holds for all fields.
* `TauCeti.WeakDerivStep.denseRange_compLpL_comp_prevL_two`: on an open set `Ω`, for
  `ι T : D →L[ℝ] F` with `T` of dense range into a real Hilbert space `F`, the fields `T ∘ u` are
  dense in `L²(Ω, F)`, where `u` ranges over the `D`-valued `L²` fields for which `ι ∘ u` lies in
  `W^{1,2}(Ω, F)`. In particular (`TauCeti.WeakDerivStep.denseRange_prevL_two`) the fields of
  `W^{1,2}(Ω, F)` are dense in `L²(Ω, F)`. The proof pairs an orthogonal field with the fields
  `x ↦ φ x • a` for test functions `φ` on `Ω`.

## References

L. C. Evans, *Partial Differential Equations*, §5.3.1; H. Brezis, *Functional Analysis, Sobolev
Spaces and Partial Differential Equations*, Theorem 9.2 (mollification and cutoff, in the scalar
case).
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace Set
open scoped Convolution ENNReal Topology InnerProductSpace Distributions

namespace TauCeti.WeakDerivStep

section Density

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {mu : Measure E} [mu.IsAddHaarMeasure] {p : ENNReal} [Fact (1 ≤ p)]

/-- **Cutting off a smooth field.** An element of the weak-derivative graph over `Lᵖ(ℝⁿ, F)`
represented by a smooth field `g` whose derivative lies in `Lᵖ` is a limit of elements represented
by smooth compactly supported fields: the expanding cutoffs `χ (x / (n + 1)) • g x`. -/
private theorem mem_closure_setOf_exists_contDiff_hasCompactSupport (hp : p ≠ ∞)
    {v : WeakDerivStep mu ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict (⊤ : Opens E))))}
    {g : E → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hvg : ⇑(prev _ v) =ᵐ[mu.restrict (⊤ : Opens E)] g)
    (hdg : MemLp (fderiv ℝ g) p (mu.restrict (⊤ : Opens E))) :
    v ∈ closure {u : WeakDerivStep mu ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict (⊤ : Opens E)))) |
      ∃ φ : E → F, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
        ⇑(prev _ u) =ᵐ[mu.restrict (⊤ : Opens E)] φ} := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  have hgp : MemLp g p (mu.restrict (⊤ : Opens E)) := (Lp.memLp (prev _ v)).ae_eq hvg
  obtain ⟨h, hh, hconv, hdconv⟩ :=
    exists_contDiff_hasCompactSupport_tendsto_eLpNorm_sub_fderiv_sub hp hg le_top hgp hdg
  have hh1 (n : ℕ) : ContDiff ℝ 1 (h n) := (hh n).1.of_le (by exact_mod_cast le_top)
  have hhp (n : ℕ) : MemLp (h n) p (mu.restrict (⊤ : Opens E)) :=
    (hh1 n).continuous.memLp_of_hasCompactSupport (hh n).2
  have hdhp (n : ℕ) : MemLp (fderiv ℝ (h n)) p (mu.restrict (⊤ : Opens E)) :=
    ((hh1 n).continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport ((hh n).2.fderiv ℝ)
  -- The weak derivative of `v` is the classical derivative of its smooth representative.
  have hdv : ⇑(weakFDeriv _ v) =ᵐ[mu.restrict (⊤ : Opens E)] fderiv ℝ g :=
    ((hasWeakFDerivOn_base_prev _ v).congr_ae hvg).ae_eq_fderiv
      ((hg1.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
      fun x _ ↦ hg1.differentiable one_ne_zero x
  choose w hw hdw using fun n ↦ exists_prev_ae_eq_and_weakFDeriv_ae_eq_of_differentiableOn
    (fun x _ ↦ (hh1 n).differentiable one_ne_zero x) (hhp n) (hdhp n)
  exact mem_closure_of_tendsto (tendsto_of_tendsto_eLpNorm hw hdw hvg hdv hconv hdconv)
    (.of_forall fun n ↦ ⟨h n, (hh n).1, (hh n).2, hw n⟩)

open ContinuousLinearMap in
/-- **Mollifying a field.** Every element of the weak-derivative graph over `Lᵖ(ℝⁿ, F)` is a limit
of elements represented by smooth fields whose derivatives lie in `Lᵖ`: its convolutions with
normalized smooth bumps of shrinking radii. -/
private theorem exists_tendsto_of_contDiff (hp : p ≠ ∞)
    (u : WeakDerivStep mu ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict (⊤ : Opens E))))) :
    ∃ v : ℕ → WeakDerivStep mu ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict (⊤ : Opens E)))),
      Tendsto v atTop (𝓝 u) ∧ ∀ k, ∃ g : E → F, ContDiff ℝ (⊤ : ℕ∞) g ∧
        ⇑(prev _ (v k)) =ᵐ[mu.restrict (⊤ : Opens E)] g ∧
        MemLp (fderiv ℝ g) p (mu.restrict (⊤ : Opens E)) := by
  have hν : mu.restrict ((⊤ : Opens E) : Set E) = mu := by simp
  set f : E → F := ⇑(prev _ u)
  set D : E → E →L[ℝ] F := ⇑(weakFDeriv _ u)
  have hf : MemLp f p mu := by rw [← hν]; exact Lp.memLp _
  have hD : MemLp D p mu := by rw [← hν]; exact Lp.memLp _
  let phi : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hphi : Tendsto (fun k ↦ (phi k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- The mollified field `g k` is smooth, and its classical derivative is the mollified weak
  -- derivative.
  let g : ℕ → E → F := fun k ↦ (phi k).normed mu ⋆[lsmul ℝ ℝ, mu] f
  have hg (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (g k) :=
    (phi k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (phi k).contDiff_normed (hf.locallyIntegrable Fact.out)
  have hg1 (k : ℕ) : ContDiff ℝ 1 (g k) := (hg k).of_le (by exact_mod_cast le_top)
  have hfd (k : ℕ) : fderiv ℝ (g k) = (phi k).normed mu ⋆[lsmul ℝ ℝ, mu] D := funext fun x ↦ by
    have h := (hasWeakFDerivOn_base_prev _ u).hasFDerivAt_convolution_right
      (hf.locallyIntegrable Fact.out) (hD.locallyIntegrable Fact.out) ((phi k).normed mu)
      (phi k).contDiff_normed (phi k).hasCompactSupport_normed x (fun _ _ ↦ trivial)
    rw [convolution_flip, convolution_flip] at h
    exact h.fderiv
  have hgp (k : ℕ) : MemLp (g k) p (mu.restrict (⊤ : Opens E)) := by
    rw [hν]; exact (Lp.memLp _).ae_eq (normedBumpLp_ae_eq_convolution hp (phi k) hf)
  have hdgp (k : ℕ) : MemLp (fderiv ℝ (g k)) p (mu.restrict (⊤ : Opens E)) := by
    rw [hν, hfd]; exact (Lp.memLp _).ae_eq (normedBumpLp_ae_eq_convolution hp (phi k) hD)
  choose v hv hdv using fun k ↦ exists_prev_ae_eq_and_weakFDeriv_ae_eq_of_differentiableOn
    (fun x _ ↦ (hg1 k).differentiable one_ne_zero x) (hgp k) (hdgp k)
  refine ⟨v, tendsto_of_tendsto_eLpNorm (g₀ := f) (D₀ := D) hv hdv .rfl .rfl ?_ ?_,
    fun k ↦ ⟨g k, hg k, hv k, hdgp k⟩⟩
  · rw [hν]; exact tendsto_eLpNorm_normed_convolution_sub hp hphi hf
  · rw [hν]; simpa only [hfd] using tendsto_eLpNorm_normed_convolution_sub hp hphi hD

/-- **Density of smooth compactly supported fields.** For a real Banach space `F` and
`1 ≤ p < ∞`, the elements of the weak-derivative graph over `Lᵖ(ℝⁿ, F)` represented by a smooth
compactly supported field are dense. -/
theorem dense_setOf_exists_contDiff_hasCompactSupport (hp : p ≠ ∞) :
    Dense {u : WeakDerivStep mu ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict (⊤ : Opens E)))) |
      ∃ φ : E → F, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
        ⇑(prev _ u) =ᵐ[mu.restrict (⊤ : Opens E)] φ} := fun u ↦ by
  obtain ⟨v, hv, hsmooth⟩ := exists_tendsto_of_contDiff hp u
  refine closure_closure.subset (mem_closure_of_tendsto hv (Eventually.of_forall fun k ↦ ?_))
  obtain ⟨g, hg, hvg, hdg⟩ := hsmooth k
  exact mem_closure_setOf_exists_contDiff_hasCompactSupport hp hg hvg hdg

/-- **Induction on smooth compactly supported fields.** For a real Banach space `F` and
`1 ≤ p < ∞`, a closed property of the weak-derivative graph over `Lᵖ(ℝⁿ, F)` that holds for every
element represented by a smooth compactly supported field holds for every element. -/
theorem induction_on_contDiff_hasCompactSupport (hp : p ≠ ∞)
    {P : WeakDerivStep mu ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict (⊤ : Opens E)))) →
      Prop}
    (u : WeakDerivStep mu ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict (⊤ : Opens E)))))
    (hP : IsClosed {u | P u})
    (ih : ∀ (v : WeakDerivStep mu ⊤ p
        (ContinuousLinearMap.id ℝ (Lp F p (mu.restrict (⊤ : Opens E))))) (φ : E → F),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ⇑(prev _ v) =ᵐ[mu.restrict (⊤ : Opens E)] φ → P v) :
    P u :=
  (dense_setOf_exists_contDiff_hasCompactSupport hp).induction
    (by rintro v ⟨φ, hφ, hφc, hv⟩; exact ih v φ hφ hφc hv) hP u

end Density

section RangeDensity

variable {E F D : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- **The fields `T ∘ u` are dense in `L²(Ω, F)`.** Let `ι T : D →L[ℝ] F`, with `T` of dense range,
such as `ι` itself when `D` is a dense domain in `F`. The graph space over `ι.compLpL 2` consists
of the `D`-valued fields `u ∈ L²(Ω, D)` for which `ι ∘ u` lies in `W^{1,2}(Ω, F)`. The images
`T ∘ u` of these fields are dense in `L²(Ω, F)`. -/
theorem denseRange_compLpL_comp_prevL_two {ι T : D →L[ℝ] F} (hT : DenseRange T) :
    DenseRange
      ((T.compLpL 2 (mu.restrict Omega)).comp (prevL (ι.compLpL 2 (mu.restrict Omega)))) := by
  set A := (T.compLpL 2 (mu.restrict Omega)).comp (prevL (ι.compLpL 2 (mu.restrict Omega)))
  suffices Dense ((LinearMap.range A.toLinearMap : Submodule ℝ _) :
      Set (Lp F 2 (mu.restrict Omega))) by
    rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe] at this
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro h hh
  -- Pair `h` with the fields `x ↦ φ x • T a` for test functions `φ` on `Ω` and vectors `a`.
  have hφ (φ : 𝓓(Omega, ℝ)) : ∫ x, φ x • h x ∂mu.restrict Omega = 0 := by
    refine hT.eq_zero_of_inner_right ℝ fun a ↦ ?_
    let u := smulRightBaseW1pL ι a (W1p.ofTestFunctionₗ mu Omega 2 φ)
    have hu : ⟪T.compLpL 2 (mu.restrict Omega) (prev _ u), h⟫_ℝ = 0 := by
      rw [real_inner_comm, ← prevL_apply, ← ContinuousLinearMap.comp_apply]
      exact (Submodule.mem_orthogonal' _ _).1 hh (A u) ⟨u, rfl⟩
    rw [← integral_inner (φ.integrable_smul_of_memLp (Lp.memLp h)), ← hu, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [prev_smulRightBaseW1pL_ofTestFunctionₗ_ae_eq (p := 2) ι a φ,
      T.coeFn_compLpL (prev _ u)] with x hx hTx
    rw [hTx, hx, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
  -- A locally integrable function on `Ω` orthogonal to every test function on `Ω` vanishes there.
  have h0 := Omega.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := mu)
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp h).locallyIntegrable one_le_two))
    fun g hg hgc hgΩ ↦ by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hxg ↦ hx (hgΩ hxg), zero_smul]]
      exact hφ ⟨g, hg, hgc, hgΩ⟩
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  rw [EventuallyEq, ae_restrict_iff' Omega.isOpen.measurableSet]
  filter_upwards [h0] with x hx hxΩ
  simp [hx hxΩ]

/-- **The fields of `W^{1,2}(Ω, F)` are dense in `L²(Ω, F)`.** -/
theorem denseRange_prevL_two :
    DenseRange (prevL (ContinuousLinearMap.id ℝ (Lp F 2 (mu.restrict Omega)))) := by
  have h := denseRange_compLpL_comp_prevL_two (mu := mu) (Omega := Omega)
    (ι := ContinuousLinearMap.id ℝ F) (T := ContinuousLinearMap.id ℝ F)
    (by rw [ContinuousLinearMap.coe_id']; exact denseRange_id)
  rwa [ContinuousLinearMap.id_compLpL, ContinuousLinearMap.id_comp] at h

end RangeDensity

end TauCeti.WeakDerivStep
