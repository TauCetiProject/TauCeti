/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.PointsSubgroup
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Basic
public import TauCeti.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.ClassicalGroups
import TauCeti.GroupTheory.GroupAction.ConjAct.Subgroup
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Conjugacy
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Inverse
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Conjugacy of homomorphisms to the group preserving a constant form

Let `C` be an invertible symmetric or alternating matrix over an algebraically closed field of
characteristic different from two, and let `{g | g C gᵀ = C}` be the group
`TauCeti.ConstantForm.pointsSubgroup C` of matrices which preserve it. Two homomorphisms from a
monoid to this group which are conjugate in the general linear group are conjugate in the group. A
homomorphism to the general linear group is conjugate to one with values in this group exactly when
it preserves some invertible matrix of the same symmetry. For alternating matrices this second
statement holds over every field.

The condition `g C gᵀ = C` says that `g` is an isometry of the bilinear form with matrix `C⁻¹`, so
these are the results of `TauCeti.LinearAlgebra.BilinearForm.Isometry.Conjugacy` for isometry
groups, in matrix form.

## Main results

* `TauCeti.ConstantForm.matrixLinearEquiv_mem_isometryGroup_iff`: the matrices preserving `C` are
  the isometries of the form with matrix `C⁻¹`.
* `TauCeti.ConstantForm.postcomp_subtype_pointsSubgroup_injective`: the inclusion in the general
  linear group is injective on conjugacy classes of homomorphisms.
* `TauCeti.ConstantForm.postcomp_subtype_GLOrthogonal_injective` and
  `TauCeti.ConstantForm.postcomp_subtype_GLSpecialOrthogonal_injective_of_odd`: the same for the
  orthogonal group, and for the special orthogonal group in odd dimension.
* `TauCeti.ConstantForm.mem_range_postcomp_subtype_pointsSubgroup_iff` and
  `TauCeti.ConstantForm.mem_range_postcomp_subtype_pointsSubgroup_iff_of_isAlt`: the image of this
  map.
* `TauCeti.ConstantForm.mem_range_postcomp_subtype_GLSpecialOrthogonal_iff`: the same for the
  special orthogonal group.
-/

public section

open Matrix MonoidHom

namespace TauCeti.ConstantForm

variable {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Monoid L] {C : Matrix ι ι K} {ε : K}

/-- **The group preserving a constant form as an isometry group.** For an invertible matrix `C`, the
condition `g C gᵀ = C` says that `g`, acting on column vectors, is an isometry of the bilinear form
with matrix `C⁻¹`. -/
theorem matrixLinearEquiv_mem_isometryGroup_iff {R : Type*} [CommRing R] {C : Matrix ι ι R}
    (hC : IsUnit C) (g : GL ι R) :
    matrixLinearEquiv g ∈ (Matrix.toBilin' C⁻¹).isometryGroup ↔ g ∈ pointsSubgroup C := by
  rw [mem_pointsSubgroup_iff,
    Matrix.GeneralLinearGroup.mul_mul_transpose_eq_iff_transpose_mul_mul_eq
      (Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC)) g,
    LinearMap.mem_isometryGroup_iff]
  simpa [Matrix.toBilin'_apply'] using (Matrix.transpose_map_mul_mul_eq_self_iff
    (σ := RingHom.id R) (Q := C⁻¹) (g := (g : Matrix ι ι R))).symm

/-- **The inclusion of the group preserving a constant form is injective on conjugacy classes of
homomorphisms.** Let `C` be invertible with `Cᵀ = ε C`, so symmetric for `ε = 1` and alternating for
`ε = -1`. If two homomorphisms to the group of matrices `g` with `g C gᵀ = C` are conjugate in the
general linear group, then they are conjugate in this group. -/
theorem postcomp_subtype_pointsSubgroup_injective [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (hC : IsUnit C) (hε : Cᵀ = ε • C) :
    Function.Injective (ConjugacyClass.postcomp (pointsSubgroup C).subtype :
      ConjugacyClass L (pointsSubgroup C) → ConjugacyClass L (GL ι K)) := by
  have hinj := ConjugacyClass.postcomp_subtype_injective_iff.mp
    (LinearMap.BilinForm.postcomp_subtype_isometryGroup_injective (L := L) h2
      (nondegenerate_toBilin'_inv hC)
      (forall_toBilin'_apply_eq_mul_iff.mpr ((transpose_inv_eq_smul_iff hC).mpr hε)))
  refine ConjugacyClass.postcomp_subtype_injective_iff.mpr fun ρ σ hρ hσ hρσ ↦ ?_
  obtain ⟨e, he, h⟩ := hinj (matrixLinearEquiv.toMonoidHom.comp ρ)
    (matrixLinearEquiv.toMonoidHom.comp σ)
    (fun x ↦ (matrixLinearEquiv_mem_isometryGroup_iff hC _).mpr (hρ x))
    (fun x ↦ (matrixLinearEquiv_mem_isometryGroup_iff hC _).mpr (hσ x)) <| by
      rw [← ConjugacyClass.postcomp_conjugacyClass, hρσ, ConjugacyClass.postcomp_conjugacyClass]
  obtain ⟨g, rfl⟩ := matrixLinearEquiv.surjective e
  refine ⟨g, (matrixLinearEquiv_mem_isometryGroup_iff hC g).mp he, MonoidHom.ext fun x ↦
    matrixLinearEquiv.injective ?_⟩
  have hx := DFunLike.congr_fun h x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx ⊢
  rw [map_mul, map_mul, map_inv, hx]

/- A homomorphism is conjugate to one that preserves `C` exactly when, as an action on column
vectors, it is conjugate to one that preserves the form with matrix `C⁻¹`. -/
private theorem mem_range_postcomp_subtype_isometryGroup_iff (hC : IsUnit C) {φ : L →* GL ι K} :
    (matrixLinearEquiv.toMonoidHom.comp φ).conjugacyClass ∈ Set.range
        (ConjugacyClass.postcomp (Matrix.toBilin' C⁻¹).isometryGroup.subtype) ↔
      φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp (pointsSubgroup C).subtype) := by
  rw [ConjugacyClass.mem_range_postcomp_subtype_iff, ConjugacyClass.mem_range_postcomp_subtype_iff,
    matrixLinearEquiv.surjective.exists]
  refine exists_congr fun g ↦ forall_congr' fun x ↦ ?_
  rw [← matrixLinearEquiv_mem_isometryGroup_iff hC, map_mul, map_mul, map_inv,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/- Every nondegenerate form on column vectors has a matrix `D⁻¹` with `D` invertible, so preserving
a nondegenerate form is the same as preserving an invertible matrix. -/
private theorem exists_nondegenerate_mem_isometryGroup_iff
    {P : LinearMap.BilinForm K (ι → K) → Prop} {φ : L →* GL ι K} :
    (∃ B : LinearMap.BilinForm K (ι → K), B.Nondegenerate ∧ P B ∧
        ∀ g, matrixLinearEquiv.toMonoidHom.comp φ g ∈ B.isometryGroup) ↔
      ∃ D : Matrix ι ι K, IsUnit D ∧ P (Matrix.toBilin' D⁻¹) ∧ ∀ g, φ g ∈ pointsSubgroup D := by
  constructor
  · rintro ⟨B, hB, hP, h⟩
    have hu : IsUnit (LinearMap.BilinForm.toMatrix' B).det :=
      (LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mp hB).isUnit
    have hB' : Matrix.toBilin' ((LinearMap.BilinForm.toMatrix' B)⁻¹)⁻¹ = B := by
      rw [Matrix.nonsing_inv_nonsing_inv _ hu, Matrix.toBilin'_toMatrix']
    have hD : IsUnit (LinearMap.BilinForm.toMatrix' B)⁻¹ :=
      Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
    exact ⟨_, hD, hB'.symm ▸ hP, fun g ↦
      (matrixLinearEquiv_mem_isometryGroup_iff hD _).mp (hB'.symm ▸ h g)⟩
  · rintro ⟨D, hD, hP, h⟩
    exact ⟨_, nondegenerate_toBilin'_inv hD, hP, fun g ↦
      (matrixLinearEquiv_mem_isometryGroup_iff hD _).mpr (h g)⟩

/-- **Homomorphisms preserving a form.** Let `C` be invertible with `Cᵀ = ε C`. A homomorphism to
the general linear group is conjugate to one with values in the group of matrices `g` with
`g C gᵀ = C` if and only if it preserves some invertible matrix `D` with `Dᵀ = ε D`. This holds over
every field of characteristic different from two in which every element is a square. -/
theorem mem_range_postcomp_subtype_pointsSubgroup_iff (h2 : (2 : K) ≠ 0)
    (hsq : ∀ a : K, IsSquare a) (hC : IsUnit C) (hε : Cᵀ = ε • C) {φ : L →* GL ι K} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp (pointsSubgroup C).subtype) ↔
      ∃ D : Matrix ι ι K, IsUnit D ∧ Dᵀ = ε • D ∧ ∀ g, φ g ∈ pointsSubgroup D := by
  rw [← mem_range_postcomp_subtype_isometryGroup_iff hC,
    LinearMap.BilinForm.mem_range_postcomp_subtype_isometryGroup_iff h2 hsq
      (nondegenerate_toBilin'_inv hC)
      (forall_toBilin'_apply_eq_mul_iff.mpr ((transpose_inv_eq_smul_iff hC).mpr hε)),
    exists_nondegenerate_mem_isometryGroup_iff (P := fun B ↦ ∀ x y, B y x = ε * B x y)]
  refine exists_congr fun D ↦ and_congr_right fun hD ↦ ?_
  rw [forall_toBilin'_apply_eq_mul_iff, transpose_inv_eq_smul_iff hD]

/-- **The inclusion of the orthogonal group is injective on conjugacy classes of homomorphisms.** If
two homomorphisms to the orthogonal group are conjugate in the general linear group, then they are
conjugate in the orthogonal group. -/
theorem postcomp_subtype_GLOrthogonal_injective [IsAlgClosed K] (h2 : (2 : K) ≠ 0) :
    Function.Injective (ConjugacyClass.postcomp (GLOrthogonal ι K).subtype :
      ConjugacyClass L (GLOrthogonal ι K) → ConjugacyClass L (GL ι K)) := by
  rw [← pointsSubgroup_one]
  exact postcomp_subtype_pointsSubgroup_injective (ε := 1) h2 isUnit_one (by simp)

/-- **The inclusion of an odd special orthogonal group is injective on conjugacy classes of
homomorphisms.** If two homomorphisms to the special orthogonal group in odd dimension are conjugate
in the general linear group, then they are conjugate in the special orthogonal group. -/
theorem postcomp_subtype_GLSpecialOrthogonal_injective_of_odd [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (hι : Odd (Fintype.card ι)) :
    Function.Injective (ConjugacyClass.postcomp (GLSpecialOrthogonal ι K).subtype :
      ConjugacyClass L (GLSpecialOrthogonal ι K) → ConjugacyClass L (GL ι K)) := by
  refine ConjugacyClass.postcomp_subtype_injective_iff.mpr fun ρ σ hρ hσ hρσ ↦ ?_
  obtain ⟨g, hgO, hg⟩ := ConjugacyClass.postcomp_subtype_injective_iff.mp
    (postcomp_subtype_GLOrthogonal_injective h2) ρ σ
      (fun x ↦ GLSpecialOrthogonal.le_GLOrthogonal (hρ x))
      (fun x ↦ GLSpecialOrthogonal.le_GLOrthogonal (hσ x)) hρσ
  -- One of `g` and `-g` has determinant one.
  obtain hdet | hdet :=
    det_eq_one_or_neg_one_of_mem_orthogonalGroup (GLOrthogonal.mem_iff_mem_orthogonalGroup.mp hgO)
  · exact ⟨g, GLSpecialOrthogonal.mem_iff.mpr ⟨hgO, hdet⟩, hg⟩
  · refine ⟨-g, GLSpecialOrthogonal.mem_iff.mpr ⟨?_, ?_⟩, hg.trans (MonoidHom.ext fun x ↦ ?_)⟩
    · rw [GLOrthogonal.mem_iff] at hgO ⊢
      simpa using hgO
    · simp [Matrix.det_neg, hdet, hι.neg_one_pow]
    · simp

/-- **Homomorphisms preserving a symmetric form, with determinant one.** A homomorphism to the
general linear group is conjugate to one with values in the special orthogonal group if and only if
it preserves some invertible symmetric matrix `D` and has determinant one. This holds over every
field of characteristic different from two in which every element is a square. -/
theorem mem_range_postcomp_subtype_GLSpecialOrthogonal_iff (h2 : (2 : K) ≠ 0)
    (hsq : ∀ a : K, IsSquare a) {φ : L →* GL ι K} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp (GLSpecialOrthogonal ι K).subtype) ↔
      (∃ D : Matrix ι ι K, IsUnit D ∧ D.IsSymm ∧ ∀ g, φ g ∈ pointsSubgroup D) ∧
        ∀ g, (φ g).det = 1 := by
  have h : φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp (GLOrthogonal ι K).subtype) ↔
      ∃ D : Matrix ι ι K, IsUnit D ∧ D.IsSymm ∧ ∀ g, φ g ∈ pointsSubgroup D := by
    rw [← pointsSubgroup_one]
    simpa only [Matrix.IsSymm, one_smul] using
      mem_range_postcomp_subtype_pointsSubgroup_iff (ε := 1) (φ := φ) h2 hsq isUnit_one (by simp)
  rw [← h, ConjugacyClass.mem_range_postcomp_subtype_iff,
    ConjugacyClass.mem_range_postcomp_subtype_iff, ← exists_and_right]
  refine exists_congr fun g ↦ ?_
  have hdet (x : L) : (g * φ x * g⁻¹).det = (φ x).det := by simp
  simp only [GLSpecialOrthogonal.mem_iff, ← Matrix.GeneralLinearGroup.val_det_apply,
    Units.val_eq_one, hdet, forall_and]

/-- **Homomorphisms preserving an alternating form.** Let `C` be invertible and alternating. A
homomorphism to the general linear group is conjugate to one with values in the group of matrices
`g` with `g C gᵀ = C` if and only if it preserves some invertible alternating matrix `D`. This holds
over every field. -/
theorem mem_range_postcomp_subtype_pointsSubgroup_iff_of_isAlt (hC : IsUnit C)
    (hCa : (Matrix.toBilin' C).IsAlt) {φ : L →* GL ι K} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp (pointsSubgroup C).subtype) ↔
      ∃ D : Matrix ι ι K, IsUnit D ∧ (Matrix.toBilin' D).IsAlt ∧ ∀ g, φ g ∈ pointsSubgroup D := by
  rw [← mem_range_postcomp_subtype_isometryGroup_iff hC,
    LinearMap.BilinForm.IsAlt.mem_range_postcomp_subtype_isometryGroup_iff
      ((isAlt_toBilin'_inv_iff hC).mpr hCa)
      (nondegenerate_toBilin'_inv hC),
    exists_nondegenerate_mem_isometryGroup_iff (P := fun B ↦ B.IsAlt)]
  refine exists_congr fun D ↦ and_congr_right fun hD ↦ ?_
  rw [isAlt_toBilin'_inv_iff hD]

end TauCeti.ConstantForm
