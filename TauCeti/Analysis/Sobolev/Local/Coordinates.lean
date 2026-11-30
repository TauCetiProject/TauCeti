/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates

/-!
# Coordinates of local Sobolev maps

A map into a finite-dimensional real normed space is locally Sobolev of order `k` if and
only if all its coordinates in a finite basis are (the local `Lᵖ` criterion
`Module.Basis.memLpLoc_iff` lives in `TauCeti.MeasureTheory.Function.MemLpLoc`). These
criteria allow scalar local estimates to be applied to vector-valued maps without choosing
compatible representatives of their iterated weak derivatives.

The criteria include the zero-dimensional codomain, order zero, and the exponent infinity.
They also show that testing one basis is equivalent to testing every basis.
Conversely, real functions in a local Sobolev class, one for each vector of a finite basis,
are the coordinates of a single map in that class (`Module.Basis.exists_memWkpLoc_repr_eq`).

For maps on a finite-dimensional real normed space `E`, a weak derivative `D` is likewise tested
through its partial derivatives `x ↦ D x (b i)` along any finite basis `b` of `E`
(`Module.Basis.memWkpLoc_succ_of_hasWeakFDerivOn`, `Module.Basis.memWkpLoc_succ_iff_apply`), or
through independent weak directional derivatives along `b`
(`Module.Basis.memWkpLoc_succ_iff_hasWeakLineDerivOn`), for an arbitrary codomain `V`.

For an arbitrary Banach codomain and `1 ≤ p`, testing against `StrongDual ℝ F` characterizes
order-one membership once `u` and its candidate weak derivative already lie in `MemLpLoc p U`
(`TauCeti.MemLpLoc.memWkpLoc_one_of_forall_strongDual`,
`TauCeti.memWkpLoc_one_iff_forall_strongDual`).

On an open set, the precise representative of a locally `Lᵖ` map is reconstructed from the
precise representatives of its coordinates wherever these are continuous
(`Module.Basis.eqOn_preciseRepresentative_sum_repr`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (vector-valued Sobolev spaces).
-/

public noncomputable section

open TauCeti MeasureTheory
open scoped ENNReal

namespace Module.Basis

section MemWkpLoc

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Finite ι]
  {μ : Measure E} {p : ℝ≥0∞} {U : Set E} {k : ℕ} {f : E → F}

/-- Local Sobolev membership of every order can be tested in any finite basis of the codomain.
Scalar coordinate witnesses may be chosen independently; finite sums reconstruct the map
in the same Sobolev class. -/
theorem memWkpLoc_iff (b : Module.Basis ι ℝ F) :
    MemWkpLoc p U k f μ ↔ ∀ i, MemWkpLoc p U k (fun z => b.repr (f z) i) μ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  constructor
  · intro h i
    exact h.clm_comp ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap)
  · intro h
    have hs : MemWkpLoc p U k (fun z => ∑ i, b.repr (f z) i • b i) μ := by
      apply MemWkpLoc.sum
      intro i _
      exact (h i).smul_const (b i)
    simpa only [b.sum_repr] using hs

/-- Real functions `v i` in `MemWkpLoc p U k`, one for each vector of a finite basis `b` of `F`,
are the coordinates in `b` of a single function `E → F` in `MemWkpLoc p U k`. -/
theorem exists_memWkpLoc_repr_eq (b : Module.Basis ι ℝ F) {v : ι → E → ℝ}
    (hv : ∀ i, MemWkpLoc p U k (v i) μ) :
    ∃ V : E → F, MemWkpLoc p U k V μ ∧ ∀ i, (fun z => b.repr (V z) i) = v i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hrepr : ∀ i, (fun z => b.repr (b.equivFun.symm fun j => v j z) i) = v i := fun i =>
    funext fun z => by rw [← b.equivFun_apply, b.equivFun.apply_symm_apply]
  exact ⟨_, b.memWkpLoc_iff.2 fun i => (hrepr i).symm ▸ hv i, hrepr⟩

open TopologicalSpace in
/-- **Assembling a weak derivative from its partial derivatives along a basis.** A locally `Lᵖ`
map on `U ⊆ E` with a weak derivative `D` on `interior U` whose partial derivatives
`x ↦ D x (b i)` along a finite basis `b` of `E` lie in `W^{k,p}_loc(U)` lies in
`W^{k+1,p}_loc(U)`. -/
theorem memWkpLoc_succ_of_hasWeakFDerivOn (b : Module.Basis ι ℝ E) {D : E → E →L[ℝ] F}
    (hf : MemLpLoc p U f μ) (hD : HasWeakFDerivOn μ (Opens.interior U) f D)
    (hb : ∀ i, MemWkpLoc p U k (fun x => D x (b i)) μ) :
    MemWkpLoc p U (k + 1) f μ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have : CompleteSpace F := hD.completeSpace
  refine memWkpLoc_succ_iff.2 ⟨hf, D, hD, ?_⟩
  have hDeq : D = fun x => ∑ i,
      StrongDual.smulRightL ℝ E F (LinearMap.toContinuousLinearMap (b.coord i))
        (D x (b i)) := by
    funext x
    ext v
    calc D x v = D x (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
      _ = _ := by rw [map_sum]; simp
  rw [hDeq]
  exact MemWkpLoc.sum Finset.univ fun i _ =>
    (hb i).clm_comp (StrongDual.smulRightL ℝ E F _)

open TopologicalSpace in
/-- **Local Sobolev classes through partial derivatives along a basis.** A map lies in
`W^{k+1,p}_loc(U)` exactly when it is locally `Lᵖ` on `U` and has a weak derivative on `interior U`
whose partial derivatives along a finite basis `b` of `E` lie in `W^{k,p}_loc(U)`. -/
theorem memWkpLoc_succ_iff_apply (b : Module.Basis ι ℝ E) :
    MemWkpLoc p U (k + 1) f μ ↔ MemLpLoc p U f μ ∧ ∃ D : E → E →L[ℝ] F,
      HasWeakFDerivOn μ (Opens.interior U) f D ∧
        ∀ i, MemWkpLoc p U k (fun x => D x (b i)) μ := by
  refine ⟨fun h => ?_, fun ⟨hf, D, hD, hb⟩ => b.memWkpLoc_succ_of_hasWeakFDerivOn hf hD hb⟩
  obtain ⟨hf, D, hD, hDk⟩ := memWkpLoc_succ_iff.1 h
  have : CompleteSpace F := hD.completeSpace
  exact ⟨hf, D, hD, fun i => hDk.clm_comp (ContinuousLinearMap.apply ℝ F (b i))⟩

open TopologicalSpace in
/-- **Local Sobolev classes through independent weak directional derivatives.** Given a finite
basis `b` of `E` and a complete codomain `F`, `f ∈ W^{k+1,p}_loc(U; F)` if and only if
`f ∈ MemLpLoc p U` and, in each basis direction `b i`, `f` has a weak directional derivative `u'`
on `interior U` lying in `W^{k,p}_loc(U; F)` (at `k = 0`, `MemWkpLoc p U 0 u' μ` is
`MemLpLoc p U u' μ`). Completeness of `F` and finite measure on compacts handle the
zero-dimensional domain (`IsEmpty ι`). -/
theorem memWkpLoc_succ_iff_hasWeakLineDerivOn [IsFiniteMeasureOnCompacts μ] [CompleteSpace F]
    (b : Module.Basis ι ℝ E) :
    MemWkpLoc p U (k + 1) f μ ↔ MemLpLoc p U f μ ∧
      ∀ i, ∃ u' : E → F, HasWeakLineDerivOn μ (Opens.interior U) f u' (b i) ∧
        MemWkpLoc p U k u' μ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  constructor
  · intro h
    obtain ⟨hf, D, hD, hDk⟩ := memWkpLoc_succ_iff.1 h
    exact ⟨hf, fun i => ⟨fun x => D x (b i), hD.hasWeakLineDerivOn (b i),
      hDk.clm_comp (ContinuousLinearMap.apply ℝ F (b i))⟩⟩
  · rintro ⟨hf, h⟩
    choose u' hu' hu'k using h
    have hfLoc : LocallyIntegrableOn f (Opens.interior U) μ := by
      rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
      · have : Subsingleton E := b.repr.toEquiv.subsingleton
        have hfc : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
        rw [hfc]
        exact (integrableOn_const (hs := (Set.toFinite
          ((Opens.interior U : Opens E) : Set E)).isCompact.measure_lt_top.ne)).locallyIntegrableOn
      · exact (hu' i₀).locallyIntegrableOn
    let coordCLM : ι → E →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
    let Du : E → E →L[ℝ] F := fun x => ∑ i, (coordCLM i).smulRight (u' i x)
    have hDu_apply : ∀ i x, Du x (b i) = u' i x := fun i x => by
      simp [Du, coordCLM, b.coord_apply, b.repr_self, Finsupp.single_apply]
    have hDu : HasWeakFDerivOn μ (Opens.interior U) f Du :=
      b.hasWeakFDerivOn_of_forall hfLoc fun i => by simpa only [hDu_apply] using hu' i
    have hDu_wkp : MemWkpLoc p U k Du μ :=
      MemWkpLoc.sum Finset.univ fun i _ =>
        (hu'k i).clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (coordCLM i))
    exact memWkpLoc_succ_iff.2 ⟨hf, Du, hDu, hDu_wkp⟩

end MemWkpLoc

section PreciseRepresentative

open TopologicalSpace TauCeti.MeasureTheory

variable {α F : Type*} [PseudoMetricSpace α] [LocallyCompactSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsUnifLocDoublingMeasure μ]
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {Ω : Opens α} {f : α → F}

/-- On an open set `Ω`, the precise representative of a locally `Lᵖ` map, `1 ≤ p`, whose
coordinates in a finite basis `b` have precise representatives continuous on `Ω`, is the
combination of those precise representatives with the vectors of `b`. -/
theorem eqOn_preciseRepresentative_sum_repr (b : Module.Basis ι ℝ F) (hp : 1 ≤ p)
    (hf : MemLpLoc p Ω f μ)
    (hc : ∀ i, ContinuousOn (preciseRepresentative μ fun z => b.repr (f z) i) Ω) :
    Set.EqOn (preciseRepresentative μ f)
      (fun z => ∑ i, preciseRepresentative μ (fun w => b.repr (f w) i) z • b i) Ω := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  refine eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    (hf.locallyIntegrableOn hp Ω.isOpen.isLocallyClosed) ?_
    (continuousOn_finsetSum _ fun i _ => (hc i).smul continuousOn_const)
  have hcoord : ∀ i, (fun z => b.repr (f z) i) =ᵐ[μ.restrict Ω]
      preciseRepresentative μ fun z => b.repr (f z) i := fun i =>
    (b.memLpLoc_iff.1 hf i).ae_eq_preciseRepresentative hp
  filter_upwards [ae_all_iff.2 hcoord] with z hz
  conv_lhs => rw [← b.sum_repr (f z)]
  exact Finset.sum_congr rfl fun i _ => by rw [← hz i]

end PreciseRepresentative

end Module.Basis

/-! ### Continuous-dual testing for order-one local Sobolev maps -/

namespace TauCeti

open TopologicalSpace

/-- **Testing `MemWkpLoc _ _ 1` against the continuous dual.** For `1 ≤ p` and a complete codomain
`F`, once `u : E → F` and a candidate `Du : E → E →L[ℝ] F` already belong to `MemLpLoc p U`, testing
`ℓ ∘ Du` as weak derivative of `ℓ ∘ u` on `interior U` for every `ℓ : StrongDual ℝ F` certifies
`MemWkpLoc p U 1 u`. Prior `MemLpLoc` membership cannot be omitted in infinite dimensions
(see `TauCeti.forall_strongDual_memWkpLoc_one_and_not_memLpLoc_lpSingle` in
`TauCeti.Analysis.Sobolev.Local.Examples`). -/
theorem MemLpLoc.memWkpLoc_one_of_forall_strongDual {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} {U : Set E} {u : E → F} {Du : E → E →L[ℝ] F}
    (hu : MemLpLoc p U u μ) (hDu : MemLpLoc p U Du μ) (hp : 1 ≤ p)
    (h : ∀ ℓ : StrongDual ℝ F,
      HasWeakFDerivOn μ (Opens.interior U) (fun x => ℓ (u x)) (fun x => ℓ.comp (Du x))) :
    MemWkpLoc p U 1 u μ :=
  memWkpLoc_succ_iff.2 ⟨hu, Du, hasWeakFDerivOn_of_forall_strongDual
    ((hu.mono_set interior_subset).locallyIntegrableOn hp isOpen_interior.isLocallyClosed)
    (fun v => ((hDu.mono_set interior_subset).clm_comp
      (ContinuousLinearMap.apply ℝ F v)).locallyIntegrableOn hp isOpen_interior.isLocallyClosed) h,
    memWkpLoc_zero_iff.2 hDu⟩

/-- **Characterization of `MemWkpLoc _ _ 1` through the continuous dual.** For `1 ≤ p` and a
complete codomain `F`, `u ∈ MemWkpLoc p U 1` if and only if `u ∈ MemLpLoc p U` and there exists
`Du ∈ MemLpLoc p U` such that `ℓ ∘ Du` is a weak derivative of `ℓ ∘ u` on `interior U` for every
`ℓ : StrongDual ℝ F`. -/
theorem memWkpLoc_one_iff_forall_strongDual {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} {U : Set E} {u : E → F} (hp : 1 ≤ p) :
    MemWkpLoc p U 1 u μ ↔
      MemLpLoc p U u μ ∧ ∃ Du : E → E →L[ℝ] F, MemLpLoc p U Du μ ∧
        ∀ ℓ : StrongDual ℝ F,
          HasWeakFDerivOn μ (Opens.interior U) (fun x => ℓ (u x)) (fun x => ℓ.comp (Du x)) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨hu, Du, hDu, hDuLp⟩ := memWkpLoc_succ_iff.1 h
    exact ⟨hu, Du, memWkpLoc_zero_iff.1 hDuLp, fun ℓ => hDu.clm_comp (ℓ : F →L[ℝ] ℝ)⟩
  · rintro ⟨hu, Du, hDuLp, h⟩
    exact hu.memWkpLoc_one_of_forall_strongDual hDuLp hp h

end TauCeti
