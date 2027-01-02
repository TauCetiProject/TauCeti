/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.Algebra.Ring.Parity
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.SelfAdjoint

/-!
# The determinant of an isometry

The isometries of determinant one form a normal subgroup `B.specialIsometryWithin` of the isometry
group of a bilinear form `B`. An isometry of a left-separating form over an integral domain has
determinant `1` or `-1`, and an isometry of a nondegenerate alternating form over a field has
determinant `1`. Over a linearly ordered ring the first statement says that the determinant has
absolute value `1`. The comparison of the two groups for a symmetric form is in
`TauCeti.LinearAlgebra.BilinearForm.Isometry.SpecialIsometry`.

## Main results

* `TauCeti.BilinForm.IsIsometry.det_eq_one_or_eq_neg_one`,
  `LinearMap.SeparatingLeft.isometryDet_eq_one_or_eq_neg_one`: an isometry of a left-separating
  form has determinant `1` or `-1`, for endomorphisms and for elements of the isometry group.
* `TauCeti.BilinForm.IsIsometry.abs_det_eq_one`: over a linearly ordered ring, an endomorphism that
  is an isometry of a left-separating form has determinant of absolute value `1`.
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

/-- An endomorphism which is an isometry of a left-separating form has determinant `1` or `-1`. -/
theorem _root_.TauCeti.BilinForm.IsIsometry.det_eq_one_or_eq_neg_one (hB : B.SeparatingLeft)
    {f : M →ₗ[R] M} (hf : IsIsometry B f) : LinearMap.det f = 1 ∨ LinearMap.det f = -1 := by
  classical
  by_cases H : ∃ t : Finset M, Nonempty (Basis t R M)
  · obtain ⟨t, ⟨b⟩⟩ := H
    exact mul_self_eq_one_iff.1 <| (sq _).symm.trans <| hf.det_sq_eq_one b
      (mem_nonZeroDivisors_of_ne_zero ((LinearMap.separatingLeft_iff_det_ne_zero b).mp hB))
  · -- Without a finite basis the determinant is `1` by convention.
    exact .inl (by simp [LinearMap.coe_det, H])

/-- An isometry of a left-separating form has determinant `1` or `-1`. -/
theorem _root_.LinearMap.SeparatingLeft.isometryDet_eq_one_or_eq_neg_one
    (hB : B.SeparatingLeft) (g : B.isometryGroup) :
    B.isometryDet g = 1 ∨ B.isometryDet g = -1 := by
  simpa [Units.ext_iff] using (mem_isometryGroup.mp g.property).det_eq_one_or_eq_neg_one hB

/-- An isometry of a left-separating form lies outside the determinant-one subgroup if and only if
its determinant is `-1`, away from characteristic two. -/
theorem notMem_specialIsometryWithin_iff (h2 : (2 : R) ≠ 0) (hB : B.SeparatingLeft)
    {g : B.isometryGroup} : g ∉ B.specialIsometryWithin ↔ B.isometryDet g = -1 := by
  have h : (-1 : Rˣ) ≠ 1 := fun h ↦
    TauCeti.neg_one_ne_one_of_two_ne_zero h2 (by simpa using congrArg Units.val h)
  rcases hB.isometryDet_eq_one_or_eq_neg_one g with hg | hg <;>
    simp [mem_specialIsometryWithin_iff, ← isometryDet_apply, hg, h, h.symm]

end IsDomain

/-- Over a linearly ordered commutative ring, an isometry of a left-separating form has determinant
of absolute value `1`. -/
theorem _root_.TauCeti.BilinForm.IsIsometry.abs_det_eq_one {R M : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M] [Module R M]
    {B : LinearMap.BilinForm R M} {f : M →ₗ[R] M} (hB : B.SeparatingLeft) (hf : IsIsometry B f) :
    |LinearMap.det f| = 1 :=
  (abs_eq zero_le_one).2 (hf.det_eq_one_or_eq_neg_one hB)

/-- Every isometry of a nondegenerate alternating form has determinant one. -/
theorem IsAlt.specialIsometryWithin_eq_top {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    B.specialIsometryWithin = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun g ↦ mem_specialIsometryWithin_iff.mpr (Units.ext ?_)
  simpa using (mem_isometryGroup.mp g.property).det_eq_one_of_isAlt hB hnd

/-- An isometry of a nondegenerate symmetric form has determinant one if it centralizes an
injective skew-adjoint endomorphism. -/
theorem IsSymm.isometryDet_eq_one_of_ker_eq_bot {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {B : LinearMap.BilinForm K V} (hs : B.IsSymm)
    (hB : B.Nondegenerate) {A : End K V} (hA : B.IsSkewAdjoint A)
    (hk : ker A = ⊥) (g : B.isometryGroup) (hg : (g : V ≃ₗ[K] V).conj A = A) :
    B.isometryDet g = 1 := by
  by_cases h2 : (2 : K) = 0
  · rcases hB.1.isometryDet_eq_one_or_eq_neg_one g with hg | hg
    · exact hg
    · exact hg.trans (Units.ext (by simp [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2]))
  let A' := B.compLeft A
  have ha : A'.IsAlt := hs.isAlt_compLeft_of_skewAdjoint (IsRegular.of_ne_zero h2).left hA
  have hnd : A'.Nondegenerate := by
    apply ha.isRefl.nondegenerate_iff_separatingLeft.mpr
    rw [LinearMap.separatingLeft_iff_ker_eq_bot]
    unfold A'
    rw [compLeft_eq_comp, LinearMap.ker_comp_of_ker_eq_bot _ hB.ker_eq_bot, hk]
  have hc (x : V) : (g : V ≃ₗ[K] V) (A x) = A ((g : V ≃ₗ[K] V) x) := by
    simpa [LinearEquiv.conj_apply] using DFunLike.congr_fun hg ((g : V ≃ₗ[K] V) x)
  let u : A'.isometryGroup := ⟨g, mem_isometryGroup_iff.mpr fun x y ↦ by
    simp only [A', compLeft_apply, ← hc]
    exact mem_isometryGroup_iff.mp g.property _ _⟩
  simpa only [isometryDet_apply] using mem_specialIsometryWithin_iff.mp
    (show u ∈ A'.specialIsometryWithin by rw [ha.specialIsometryWithin_eq_top hnd]; trivial)

end LinearMap.BilinForm
