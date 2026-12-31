/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.Algebra.Ring.Parity

/-!
# The determinant of an isometry

The isometries of determinant one form a normal subgroup `B.specialIsometryWithin` of the isometry
group of a bilinear form `B`. An isometry of a left-separating form over an integral domain has
determinant `1` or `-1`, and an isometry of a nondegenerate alternating form over a field has
determinant `1`. The comparison of the two groups for a symmetric form is in
`TauCeti.LinearAlgebra.BilinearForm.Isometry.SpecialIsometry`.

## Main results

* `LinearMap.SeparatingLeft.isometryDet_eq_one_or_eq_neg_one`: an isometry of a left-separating
  form has determinant `1` or `-1`.
* `LinearMap.BilinForm.notMem_specialIsometryWithin_iff`: for a left-separating form over
  an integral domain in which `2 ≠ 0`, the isometries outside the determinant-one subgroup are those
  of determinant `-1`.
* `LinearMap.BilinForm.IsAlt.specialIsometryWithin_eq_top`: an isometry of a nondegenerate
  alternating form has determinant `1`.
-/

public section

open Module TauCeti.BilinForm

namespace LinearMap.BilinForm

/-- The determinant-one isometries form a normal subgroup of the isometry group. -/
instance specialIsometryWithin_normal {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) : B.specialIsometryWithin.Normal :=
  specialIsometryWithin_eq_subgroupOf (B := B) ▸ inferInstance

section IsDomain

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M}

/-- An isometry of a left-separating form has determinant `1` or `-1`. -/
theorem _root_.LinearMap.SeparatingLeft.isometryDet_eq_one_or_eq_neg_one
    (hB : B.SeparatingLeft) (g : B.isometryGroup) :
    B.isometryDet g = 1 ∨ B.isometryDet g = -1 := by
  classical
  by_cases H : ∃ t : Finset M, Nonempty (Basis t R M)
  · obtain ⟨t, ⟨b⟩⟩ := H
    have h := (mem_isometryGroup.mp g.property).det_sq_eq_one b
      (mem_nonZeroDivisors_of_ne_zero ((LinearMap.separatingLeft_iff_det_ne_zero b).mp hB))
    rw [sq, mul_self_eq_one_iff] at h
    simpa [Units.ext_iff] using h
  · -- Without a finite basis the determinant is `1` by convention.
    exact .inl (Units.ext (by simp [LinearMap.coe_det, H]))

/-- An isometry of a left-separating form lies outside the determinant-one subgroup if and only if
its determinant is `-1`, away from characteristic two. -/
theorem notMem_specialIsometryWithin_iff (h2 : (2 : R) ≠ 0) (hB : B.SeparatingLeft)
    {g : B.isometryGroup} : g ∉ B.specialIsometryWithin ↔ B.isometryDet g = -1 := by
  have h : (-1 : Rˣ) ≠ 1 := fun h ↦
    TauCeti.neg_one_ne_one_of_two_ne_zero h2 (by simpa using congrArg Units.val h)
  rcases hB.isometryDet_eq_one_or_eq_neg_one g with hg | hg <;>
    simp [mem_specialIsometryWithin_iff, ← isometryDet_apply, hg, h, h.symm]

end IsDomain

/-- Every isometry of a nondegenerate alternating form has determinant one. -/
theorem IsAlt.specialIsometryWithin_eq_top {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    B.specialIsometryWithin = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun g ↦ mem_specialIsometryWithin_iff.mpr (Units.ext ?_)
  simpa using (mem_isometryGroup.mp g.property).det_eq_one_of_isAlt hB hnd

end LinearMap.BilinForm
