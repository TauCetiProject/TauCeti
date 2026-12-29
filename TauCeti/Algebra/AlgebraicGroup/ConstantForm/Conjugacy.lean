/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.PointsSubgroup
public import TauCeti.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Conjugacy
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# Conjugacy of homomorphisms to the group preserving a constant form

Let `C` be an invertible symmetric or alternating matrix over an algebraically closed field of
characteristic different from two, and let `{g | g C gᵀ = C}` be the group
`TauCeti.ConstantForm.pointsSubgroup C` of matrices which preserve it. Two homomorphisms from a
monoid to this group which are conjugate in the general linear group are conjugate in the group. A
homomorphism to the general linear group is conjugate to one with values in this group exactly when
it preserves some invertible matrix of the same symmetry.

The condition `g C gᵀ = C` says that `g` is an isometry of the bilinear form with matrix `C⁻¹`, so
these are the results of `TauCeti.LinearAlgebra.BilinearForm.Isometry.Conjugacy` for isometry
groups, in matrix form.

## Main results

* `TauCeti.ConstantForm.postcomp_subtype_pointsSubgroup_injective`: the inclusion in the general
  linear group is injective on conjugacy classes of homomorphisms.
* `TauCeti.ConstantForm.mem_range_postcomp_subtype_pointsSubgroup_iff`: the image of this map.
-/

public section

open Matrix MonoidHom

namespace TauCeti.ConstantForm

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Monoid L] {C : Matrix ι ι K} {ε : K}

/-- The action of invertible matrices on column vectors by linear automorphisms. -/
private noncomputable def glEquiv : GL ι K ≃* ((ι → K) ≃ₗ[K] (ι → K)) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K))

private theorem glEquiv_apply (g : GL ι K) (v : ι → K) : glEquiv g v = (g : Matrix ι ι K) *ᵥ v :=
  rfl

/- The condition `g C gᵀ = C` says that `g` is an isometry of the form with matrix `C⁻¹`. -/
private theorem glEquiv_mem_isometryGroup_iff (hC : IsUnit C) (g : GL ι K) :
    glEquiv g ∈ (Matrix.toBilin' C⁻¹).isometryGroup ↔ g ∈ pointsSubgroup C := by
  have h := mul_mul_transpose_eq_smul_iff ((Matrix.isUnit_iff_isUnit_det C).mp hC)
    (g : Matrix ι ι K) 1
  rw [Units.val_one, one_smul, one_smul] at h
  rw [mem_pointsSubgroup_iff, h, LinearMap.mem_isometryGroup_iff,
    ← (Matrix.toBilin' (R₁ := K)).injective.eq_iff, LinearMap.ext_iff₂]
  simp [glEquiv_apply, Matrix.toBilin'_apply', Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]

/- Restriction of `glEquiv` to the group preserving `C`. -/
private noncomputable def isometryEquiv (hC : IsUnit C) :
    pointsSubgroup C ≃* (Matrix.toBilin' C⁻¹).isometryGroup :=
  (glEquiv.subgroupMap _).trans <| MulEquiv.subgroupCongr <| by
    ext e
    obtain ⟨g, rfl⟩ := glEquiv.surjective e
    simp [glEquiv_mem_isometryGroup_iff hC, -mem_pointsSubgroup_iff]

private theorem subtype_comp_isometryEquiv (hC : IsUnit C) :
    (Subgroup.subtype _).comp (isometryEquiv hC).toMonoidHom =
      glEquiv.toMonoidHom.comp (pointsSubgroup C).subtype :=
  rfl

/- A class of homomorphisms to `GL` comes from the group preserving `C` exactly when it comes from
the isometry group of the form with matrix `C⁻¹`. -/
private theorem postcomp_glEquiv_mem_range_iff (hC : IsUnit C) {c : ConjugacyClass L (GL ι K)} :
    ConjugacyClass.postcomp glEquiv.toMonoidHom c ∈ Set.range
        (ConjugacyClass.postcomp (Matrix.toBilin' C⁻¹).isometryGroup.subtype) ↔
      c ∈ Set.range (ConjugacyClass.postcomp (pointsSubgroup C).subtype) := by
  constructor
  · rintro ⟨d, hd⟩
    have h : (pointsSubgroup C).subtype.comp (isometryEquiv hC).symm.toMonoidHom =
        glEquiv.symm.toMonoidHom.comp (Subgroup.subtype _) := by
      ext1 x
      obtain ⟨y, rfl⟩ := (isometryEquiv hC).surjective x
      simpa using (glEquiv.symm_apply_eq.mpr
        (DFunLike.congr_fun (subtype_comp_isometryEquiv hC) y)).symm
    refine ⟨ConjugacyClass.postcomp (isometryEquiv hC).symm.toMonoidHom d, ?_⟩
    rw [← ConjugacyClass.postcomp_comp, h, ConjugacyClass.postcomp_comp, hd,
      ← ConjugacyClass.postcomp_comp]
    simp
  · rintro ⟨d, rfl⟩
    refine ⟨ConjugacyClass.postcomp (isometryEquiv hC).toMonoidHom d, ?_⟩
    simp only [← ConjugacyClass.postcomp_comp, subtype_comp_isometryEquiv]

private theorem nondegenerate_toBilin'_inv (hC : IsUnit C) :
    (Matrix.toBilin' C⁻¹).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
    (Matrix.isUnit_nonsing_inv_det C ((Matrix.isUnit_iff_isUnit_det C).mp hC)).ne_zero

private theorem transpose_inv_of_transpose_eq_smul (hC : IsUnit C) (hε : Cᵀ = ε • C) :
    C⁻¹ᵀ = ε • C⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have h : ε • C⁻¹ᵀ * C = 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hε, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one]
  simpa using congrArg Matrix.transpose (Matrix.inv_eq_left_inv h)

private theorem toBilin'_apply_swap {D : Matrix ι ι K} (hD : Dᵀ = ε • D) (x y : ι → K) :
    Matrix.toBilin' D y x = ε * Matrix.toBilin' D x y := by
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', ← smul_eq_mul, ← dotProduct_smul,
    ← Matrix.smul_mulVec, ← hD, Matrix.mulVec_transpose, dotProduct_comm x,
    ← Matrix.dotProduct_mulVec]

/-- **The inclusion of the group preserving a constant form is injective on conjugacy classes of
homomorphisms.** Let `C` be invertible with `Cᵀ = ε C`, so symmetric for `ε = 1` and alternating for
`ε = -1`. If two homomorphisms to the group of matrices `g` with `g C gᵀ = C` are conjugate in the
general linear group, then they are conjugate in this group. -/
theorem postcomp_subtype_pointsSubgroup_injective [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (hC : IsUnit C) (hε : Cᵀ = ε • C) :
    Function.Injective (ConjugacyClass.postcomp (pointsSubgroup C).subtype :
      ConjugacyClass L (pointsSubgroup C) → ConjugacyClass L (GL ι K)) := by
  intro c d h
  have hcd : ConjugacyClass.postcomp (isometryEquiv hC).toMonoidHom c =
      ConjugacyClass.postcomp (isometryEquiv hC).toMonoidHom d := by
    apply LinearMap.BilinForm.postcomp_subtype_isometryGroup_injective h2
      (nondegenerate_toBilin'_inv hC)
      (toBilin'_apply_swap (transpose_inv_of_transpose_eq_smul hC hε))
    simp only [← ConjugacyClass.postcomp_comp, subtype_comp_isometryEquiv]
    simp only [ConjugacyClass.postcomp_comp, h]
  simpa [← ConjugacyClass.postcomp_comp] using
    congrArg (ConjugacyClass.postcomp (isometryEquiv hC).symm.toMonoidHom) hcd

/-- **Homomorphisms preserving a form.** Let `C` be invertible with `Cᵀ = ε C`. A homomorphism to
the general linear group is conjugate to one with values in the group of matrices `g` with
`g C gᵀ = C` if and only if it preserves some invertible matrix `D` with `Dᵀ = ε D`. This holds over
every field of characteristic different from two in which every element is a square. -/
theorem mem_range_postcomp_subtype_pointsSubgroup_iff (h2 : (2 : K) ≠ 0)
    (hsq : ∀ a : K, IsSquare a) (hC : IsUnit C) (hε : Cᵀ = ε • C) {φ : L →* GL ι K} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp (pointsSubgroup C).subtype) ↔
      ∃ D : Matrix ι ι K, IsUnit D ∧ Dᵀ = ε • D ∧ ∀ g, φ g ∈ pointsSubgroup D := by
  rw [← postcomp_glEquiv_mem_range_iff hC, ConjugacyClass.postcomp_conjugacyClass,
    LinearMap.BilinForm.mem_range_postcomp_subtype_isometryGroup_iff h2 hsq
      (nondegenerate_toBilin'_inv hC)
      (toBilin'_apply_swap (transpose_inv_of_transpose_eq_smul hC hε))]
  constructor
  · rintro ⟨B, hB, hBε, h⟩
    have hu : IsUnit (LinearMap.BilinForm.toMatrix' B) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
        ← LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero, Matrix.toBilin'_toMatrix']
      exact hB
    refine ⟨(LinearMap.BilinForm.toMatrix' B)⁻¹, by simpa using hu,
      transpose_inv_of_transpose_eq_smul hu ?_, fun g ↦ ?_⟩
    · ext i j
      simp [LinearMap.BilinForm.toMatrix'_apply, hBε (Pi.single i 1)]
    · rw [← glEquiv_mem_isometryGroup_iff (by simpa using hu), Matrix.nonsing_inv_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.toBilin'_toMatrix']
      exact h g
  · rintro ⟨D, hD, hDε, h⟩
    exact ⟨_, nondegenerate_toBilin'_inv hD,
      toBilin'_apply_swap (transpose_inv_of_transpose_eq_smul hD hDε),
      fun g ↦ (glEquiv_mem_isometryGroup_iff hD _).mpr (h g)⟩

end TauCeti.ConstantForm
