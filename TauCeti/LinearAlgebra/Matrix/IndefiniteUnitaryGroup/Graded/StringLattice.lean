/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic
import TauCeti.LinearAlgebra.Matrix.DegreeComponent

/-!
# The string map on graded lattices

A lattice map that agrees with a scaled string map in degree `-1` induces that string map
from the projection of the source lattice onto the string to the intersection of the target
lattice with the target string. One only needs the lattices to be stable under their grade
projections, not under projection onto the string: the string projection can separate two
coordinates of the same grade, and need not preserve an odd glued lattice.

This is the homogeneous-component step of `New.Grading.smul_map_stringMapFin_latticePlus_le`
in `New/UpperBound/Seesaw/Frequency.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/Frequency.lean
-/

public section

open Matrix Set

namespace TauCeti

variable {X X' A : Type*} [Ring A] [Fintype X] {s : ℕ}

/-- The string map ignores the definite summand, vanishes there in the target, and takes its
coordinate at `b` from `b.castSucc` in the source string. -/
theorem stringMap_mulVec (N c : A) (v : X ⊕ Fin (s + 1) → A) :
    stringMap X X' s N c *ᵥ v =
      Sum.elim (0 : X' → A) (fun b : Fin s ↦ stringMapCoeff s N c b * v (.inr b.castSucc)) := by
  ext (x | b)
  · simp [mulVec_apply_eq_sum]
  · simp [mulVec_apply_eq_sum, Fintype.sum_sum_type, Finset.sum_ite_eq', ite_mul]

/-- Suppose `M` sends `L` into `L'`, both submodules are stable under projection to each
grade, and `M` agrees in degree `-1` with `a` times the string map. Then the scaled string
map sends the string projection of `L` into the string intersection of `L'`. -/
theorem mapsTo_smul_stringMap_of_degree_congruence {R : Type*} [Semiring R] [Module R A]
    {N c a : A} {L : Submodule R (X ⊕ Fin (s + 1) → A)}
    {L' : Submodule R (X' ⊕ Fin s → A)} {M : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) A}
    (hM : MapsTo (M *ᵥ ·) L L')
    (hL : ∀ p : ℤ, MapsTo (fun v : X ⊕ Fin (s + 1) → A ↦
      (gradedGrade X (s + 1) ⁻¹' {p}).indicator v) L L)
    (hL' : ∀ p : ℤ, MapsTo (fun v : X' ⊕ Fin s → A ↦
      (gradedGrade X' s ⁻¹' {p}).indicator v) L' L')
    (hagree : ∀ i j, gradedGrade X' s i = gradedGrade X (s + 1) j - 1 →
      M i j = (a • stringMap X X' s N c) i j) :
    MapsTo (fun v : Fin (s + 1) → A ↦ (a • stringMap X X' s N c) *ᵥ Sum.elim 0 v)
      ((fun v : X ⊕ Fin (s + 1) → A ↦ v ∘ Sum.inr) '' (L : Set _))
      ((L' : Set _) ∩ {v | ∀ i, v (.inl i) = 0}) := by
  have hcomp : M.degreeComponent (gradedGrade X (s + 1)) (gradedGrade X' s) (-1) =
      a • stringMap X X' s N c := by
    apply Matrix.degreeComponent_eq_iff.mpr
    simp only [← sub_eq_add_neg]
    exact ⟨hagree, fun i j h ↦ by
      simp [stringMap_apply_eq_zero_of_ne N c h]⟩
  have hmap := M.mapsTo_degreeComponent_mulVec hM hL hL' (-1)
  rw [hcomp] at hmap
  rintro _ ⟨v, hv, rfl⟩
  have hsame : (a • stringMap X X' s N c) *ᵥ Sum.elim 0 (v ∘ Sum.inr) =
      (a • stringMap X X' s N c) *ᵥ v := by
    simp only [smul_mulVec, stringMap_mulVec, Sum.elim_inr, Function.comp_apply]
  have htarget : (a • stringMap X X' s N c) *ᵥ v ∈
      (L' : Set _) ∩ {w | ∀ i, w (.inl i) = 0} := by
    refine ⟨hmap hv, fun i ↦ ?_⟩
    simp [smul_mulVec, stringMap_mulVec]
  simpa only [hsame] using htarget

end TauCeti
