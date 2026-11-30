/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates

/-!
# Coordinates and dual testing for local Sobolev maps

A map into a finite-dimensional real normed space is locally Sobolev of order `k` if and
only if all its coordinates in a finite basis are (the local `Lᵖ` criterion
`Module.Basis.memLpLoc_iff` lives in `TauCeti.MeasureTheory.Function.MemLpLoc.Basic`). These
criteria allow scalar local estimates to be applied to vector-valued maps without choosing
compatible representatives of their iterated weak derivatives.

The criteria include the zero-dimensional codomain, order zero, and the exponent infinity.
They also show that testing one basis is equivalent to testing every basis.
Conversely, real functions in a local Sobolev class, one for each vector of a finite basis,
are the coordinates of a single map in that class (`Module.Basis.exists_memWkpLoc_repr_eq`).

At order one on an open domain `Ω`, `Module.Basis.memWkpLoc_one_iff_apply` detects
`MemWkpLoc p Ω 1` via directional weak derivatives along any finite basis of the domain. For an
arbitrary complete codomain and `1 ≤ p`, testing against `StrongDual ℝ F` characterizes
`MemWkpLoc p Ω 1` once the map and candidate derivative already lie in `MemLpLoc p Ω`
(`TauCeti.MemLpLoc.memWkpLoc_one_of_forall_strongDual`,
`TauCeti.memWkpLoc_one_iff_forall_strongDual`); prior `MemLpLoc` membership cannot be dropped in
infinite dimensions (`TauCeti.forall_strongDual_memWkpLoc_and_not_memLpLoc_lpSingle` in
`TauCeti.Analysis.Sobolev.Local.EuclideanExamples`).

For maps on `ℂ`, the partial-derivative criteria and norm bounds live in
`TauCeti.Analysis.Sobolev.Local.Coordinates.Complex`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (vector-valued Sobolev spaces).
* W. Arendt and M. Kreuter, *Mapping theorems for Sobolev spaces of vector-valued functions*,
  Studia Math. 240 (2018), 275–299 (Bochner strong measurability vs. scalar weak differentiability).
-/

public noncomputable section

open TauCeti MeasureTheory TopologicalSpace
open scoped ENNReal

namespace Module.Basis

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Finite ι]
  {p : ENNReal}

/-- Local Sobolev membership of every order can be tested in any finite basis.
Scalar coordinate witnesses may be chosen independently; finite sums reconstruct the map
in the same Sobolev class. -/
theorem memWkpLoc_iff [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [OpensMeasurableSpace E] {U : Set E} {k : ℕ} {f : E → F} (b : Module.Basis ι ℝ F) :
    MemWkpLoc p U k f ↔ ∀ i, MemWkpLoc p U k (fun z => b.repr (f z) i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  constructor
  · intro h i
    exact h.clm_comp ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap)
  · intro h
    have hs : MemWkpLoc p U k (fun z => ∑ i, b.repr (f z) i • b i) := by
      apply MemWkpLoc.sum
      intro i _
      exact (h i).smul_const (b i)
    simpa only [b.sum_repr] using hs

/-- Real functions `v i` in `MemWkpLoc p U k`, one for each vector of a finite basis `b` of `F`,
are the coordinates in `b` of a single function `E → F` in `MemWkpLoc p U k`. -/
theorem exists_memWkpLoc_repr_eq [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [OpensMeasurableSpace E] {U : Set E} {k : ℕ} (b : Module.Basis ι ℝ F) {v : ι → E → ℝ}
    (hv : ∀ i, MemWkpLoc p U k (v i)) :
    ∃ V : E → F, MemWkpLoc p U k V ∧ ∀ i, (fun z => b.repr (V z) i) = v i := by
  have := Fintype.ofFinite ι
  have hrepr : ∀ i, (fun z => b.repr (b.equivFun.symm fun j => v j z) i) = v i := fun i =>
    funext fun z => by rw [← b.equivFun_apply, b.equivFun.apply_symm_apply]
  exact ⟨_, b.memWkpLoc_iff.2 fun i => (hrepr i).symm ▸ hv i, hrepr⟩

/-- **Domain basis characterization (partial derivatives).** Given a finite basis `b` of `E`,
`u ∈ MemWkpLoc p Ω 1` if and only if `u ∈ MemLpLoc p Ω` and, in each basis direction `b i`, `u`
has a weak directional derivative `u_i` on `Ω` belonging to `MemLpLoc p Ω`. Completeness of `F`
and finite measure on compacts handle the zero-dimensional domain (`IsEmpty ι`). -/
theorem memWkpLoc_one_iff_apply [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    [CompleteSpace F] {Ω : Opens E} {u : E → F} (b : Module.Basis ι ℝ E) :
    MemWkpLoc p Ω 1 u ↔
      MemLpLoc p Ω u ∧
        ∀ i, ∃ u' : E → F, HasWeakLineDerivOn volume Ω u u' (b i) ∧ MemLpLoc p Ω u' := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  simp only [memWkpLoc_succ_iff_of_isOpen, memWkpLoc_zero_iff]
  constructor
  · rintro ⟨huLp, Du, hDu, hDuLp⟩
    exact ⟨huLp, fun i => ⟨fun x => Du x (b i), hDu.hasWeakLineDerivOn (b i),
      hDuLp.clm_comp (ContinuousLinearMap.apply ℝ F (b i))⟩⟩
  · rintro ⟨huLp, h⟩
    choose u' hu' hu'Lp using h
    have huLoc : LocallyIntegrableOn u Ω volume := by
      rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
      · have : Subsingleton E := b.repr.toEquiv.subsingleton
        have huc : u = fun _ => u 0 := funext fun x => congrArg u (Subsingleton.elim x 0)
        rw [huc]
        exact (integrableOn_const
          (hs := (Set.toFinite (Ω : Set E)).isCompact.measure_lt_top.ne)).locallyIntegrableOn
      · exact (hu' i₀).locallyIntegrableOn
    let coordCLM : ι → E →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
    let Du : E → E →L[ℝ] F := fun x => ∑ i, (coordCLM i).smulRight (u' i x)
    have hDu_apply : ∀ i x, Du x (b i) = u' i x := fun i x => by
      simp [Du, coordCLM, b.coord_apply, b.repr_self, Finsupp.single_apply]
    have hDu : HasWeakFDerivOn volume Ω u Du :=
      b.hasWeakFDerivOn_of_forall huLoc fun i => by simpa only [hDu_apply] using hu' i
    have hDuLp : MemLpLoc p Ω Du :=
      MemLpLoc.sum Finset.univ fun i _ =>
        (hu'Lp i).clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (coordCLM i))
    exact ⟨huLp, Du, hDu, hDuLp⟩

end Module.Basis

namespace TauCeti

/-- **Testing `MemWkpLoc` against the continuous dual.** For `1 ≤ p` and a complete codomain `F`,
once `u : E → F` and a candidate `Du : E → E →L[ℝ] F` already belong to `MemLpLoc p Ω`, testing
`ℓ ∘ Du` as weak derivative of `ℓ ∘ u` for every `ℓ : StrongDual ℝ F` certifies `MemWkpLoc p Ω 1 u`.
Prior `MemLpLoc` membership cannot be dropped in infinite dimensions
(see `TauCeti.forall_strongDual_memWkpLoc_and_not_memLpLoc_lpSingle` in
`TauCeti.Analysis.Sobolev.Local.EuclideanExamples`). -/
theorem MemLpLoc.memWkpLoc_one_of_forall_strongDual {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] [MeasureSpace E] [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}
    (hu : MemLpLoc p Ω u) (hDu : MemLpLoc p Ω Du) (hp : 1 ≤ p)
    (h : ∀ ℓ : StrongDual ℝ F,
      HasWeakFDerivOn volume Ω (fun x => ℓ (u x)) (fun x => ℓ.comp (Du x))) :
    MemWkpLoc p Ω 1 u :=
  memWkpLoc_succ_iff_of_isOpen.2 ⟨hu, Du, hasWeakFDerivOn_of_forall_strongDual
    (hu.locallyIntegrableOn hp Ω.isOpen.isLocallyClosed)
    (fun v => (hDu.clm_comp (ContinuousLinearMap.apply ℝ F v)).locallyIntegrableOn hp
      Ω.isOpen.isLocallyClosed) h, memWkpLoc_zero_iff.2 hDu⟩

/-- **Characterization of `MemWkpLoc` through the continuous dual.** For `1 ≤ p` and a complete
codomain `F`, `u ∈ MemWkpLoc p Ω 1` if and only if `u ∈ MemLpLoc p Ω` and there exists
`Du ∈ MemLpLoc p Ω` such that `ℓ ∘ Du` is a weak derivative of `ℓ ∘ u` on `Ω` for every
`ℓ : StrongDual ℝ F`. -/
theorem memWkpLoc_one_iff_forall_strongDual {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] [MeasureSpace E] [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} {Ω : Opens E} {u : E → F} (hp : 1 ≤ p) :
    MemWkpLoc p Ω 1 u ↔
      MemLpLoc p Ω u ∧ ∃ Du : E → E →L[ℝ] F, MemLpLoc p Ω Du ∧
        ∀ ℓ : StrongDual ℝ F,
          HasWeakFDerivOn volume Ω (fun x => ℓ (u x)) (fun x => ℓ.comp (Du x)) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨hu, Du, hDu, hDuLp⟩ := by
      simpa only [memWkpLoc_succ_iff_of_isOpen, memWkpLoc_zero_iff] using h
    exact ⟨hu, Du, hDuLp, fun ℓ => hDu.clm_comp (ℓ : F →L[ℝ] ℝ)⟩
  · rintro ⟨hu, Du, hDuLp, h⟩
    exact hu.memWkpLoc_one_of_forall_strongDual hDuLp hp h

end TauCeti
