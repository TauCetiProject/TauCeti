/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Algebra.Jordan.Frame.Basic
import TauCeti.Algebra.Group.Action.Basic

/-!
# Spectral expansions in a Jordan frame

* `IsCompleteSystem.exists_isJordanFrame_span_le` gives a single Jordan frame refining a
  complete system and spanning every element in the span of that system.
* `exists_isJordanFrame_eq_sum_smul` expresses each element of a finite-dimensional formally
  real Jordan algebra over a real closed field as a linear combination of a Jordan frame.
  The coefficients may repeat, whereas `spectralResolution` gives distinct coefficients for
  a complete system. This is the existence part of the spectral theorem. The common size
  of Jordan frames is outside its scope.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Theorem III.1.2.
-/

public section

namespace TauCeti.Jordan

/-- In a Jordan algebra that is finitely generated and torsion-free as a module over an
integral domain of characteristic different from two, a complete system `e` refines to
one Jordan frame whose span contains the span of `e`. The map `f` records which frame
members sum to each `e i`. -/
theorem IsCompleteSystem.exists_isJordanFrame_span_le (K : Type*) [CommRing K] [IsDomain K]
    [NeZero (2 : K)] {ι : Type*} [Fintype ι] [DecidableEq ι] {J : Type*} [NonAssocCommSemiring J]
    [Module K J] [SMulCommClass K J J] [Module.IsTorsionFree K J] [Module.Finite K J]
    [IsCommJordan J] {e : ι → J} (he : IsCompleteSystem e) :
    ∃ (m : ℕ) (q : Fin m → J) (f : Fin m → ι), IsJordanFrame q ∧
      (∀ i, ∑ j with f j = i, q j = e i) ∧
      Submodule.span K (Set.range e) ≤ Submodule.span K (Set.range q) := by
  obtain ⟨m, q, f, hq, hf⟩ := he.exists_frame_refinement K
  have span_le_of_fiber_eq (h : ∀ i, e i = ∑ j with f j = i, q j) :
      Submodule.span K (Set.range e) ≤ Submodule.span K (Set.range q) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [h i]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩
  exact ⟨m, q, f, hq, fun i ↦ (hf i).symm, span_le_of_fiber_eq hf⟩

/-- Every element of a finite-dimensional formally real Jordan algebra over a real closed
field is a linear combination of a Jordan frame. -/
theorem exists_isJordanFrame_eq_sum_smul (K : Type*) [Field K] [IsRealClosed K]
    {J : Type*} [NonAssocCommSemiring J] [Module K J] [SMulCommClass K J J]
    [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J] (x : J) :
    ∃ (r : ℕ) (c : Fin r → J) (a : Fin r → K), IsJordanFrame c ∧ x = ∑ i, a i • c i := by
  let : NonAssocCommRing J :=
    { ‹NonAssocCommSemiring J›, Module.addCommMonoidToAddCommGroup K (M := J) with }
  let : IsScalarTower K J J := IsScalarTower.of_commMagma K J
  obtain ⟨n, p, a, hp, -, hx⟩ := spectralResolution K x
  obtain ⟨r, c, -, hc, -, hspan⟩ := hp.exists_isJordanFrame_span_le K
  have hxp : x ∈ Submodule.span K (Set.range p) :=
    (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨a, hx.symm⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hspan hxp)
  exact ⟨r, c, b, hc, hb.symm⟩

end TauCeti.Jordan
