/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.LinearAlgebra.Matrix.ConjTranspose.Submatrix
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# The unitary subgroup of the general linear group

Mathlib's `unitarySubgroup (GL n R)` is the subgroup of invertible matrices `g` with
`g * star g = 1`, read on units. This file identifies it with Mathlib's matrix-level
`Matrix.unitaryGroup n R`, and records that a unitary invertible matrix is inverted by its star.
When the star on `R` is trivial (as for `ℝ`), the star of a matrix is its transpose and the unitary
subgroup is the orthogonal group: these are the matrices whose transpose is a two-sided inverse.

## Main results

* `TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup`: membership in the unitary subgroup is
  membership of the underlying matrix in `Matrix.unitaryGroup`.
* `TauCeti.coe_inv_eq_star_of_mem_unitarySubgroup`: a unitary invertible matrix is inverted by its
  star.
* `Matrix.GeneralLinearGroup.map_mem_unitarySubgroup_iff`: change of scalars along an injective
  homomorphism of star rings preserves and reflects unitarity.
* `TauCeti.toGL_mem_unitarySubgroup_iff`: a determinant-one matrix is unitary exactly when it is
  special unitary, so the unitary subgroup cuts out `SO(n)` in `SL n ℝ`.
* `TauCeti.mem_unitarySubgroup_GL_iff`: over a ring with trivial star, `g` is unitary exactly when
  `g gᵀ = 1`.
* `TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup` and
  `TauCeti.transpose_mul_self_of_mem_unitarySubgroup`: over a ring with trivial star, a unitary
  invertible matrix is inverted by its transpose.
* `TauCeti.mem_unitarySubgroup_GL_iff_transpose_mul_self`: over a ring with trivial star, `g` is
  unitary exactly when `gᵀ g = 1`.
* `TauCeti.toConjAct_smul_eq_mul_mul_transpose_of_mem_unitarySubgroup` and
  `TauCeti.mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup`: over a ring with trivial star,
  conjugation by a unitary `g` is `A ↦ g * A * gᵀ`, which fixes `A` exactly when `g` commutes
  with `A`.
* `TauCeti.isSymm_toConjAct_smul_iff_of_mem_unitarySubgroup`: over a ring with trivial star,
  conjugation by a unitary `g` preserves and reflects symmetry.
* `Equiv.star_reindexGL`, `Equiv.map_reindexGL_unitarySubgroup`: reindexing rows and columns
  commutes with the star and maps the unitary subgroup onto the unitary subgroup.
* `Equiv.star_reindexGL_mul_reindex_mul_reindexGL`: congruence commutes with reindexing.
* `Equiv.reindexGL_mem_unitaryGroupOf_iff`, `Equiv.map_reindexGL_unitaryGroupOf`: more generally,
  reindexing maps the unitary group `Matrix.unitaryGroupOf A` of a sesquilinear form onto that of
  the reindexed Gram matrix.
-/

public section

open Matrix

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] [StarRing R]
  {g : GL n R}

/-- An invertible matrix lies in the unitary subgroup of `GL n R` exactly when its underlying
matrix lies in Mathlib's unitary group `Matrix.unitaryGroup n R`. -/
theorem mem_unitarySubgroup_GL_iff_mem_unitaryGroup :
    g ∈ unitarySubgroup (GL n R) ↔ (g : Matrix n n R) ∈ unitaryGroup n R := by
  rw [mem_unitarySubgroup_iff, Units.unitary_eq, Submonoid.mem_comap, Units.coeHom_apply]

/-- The inverse of an element of the unitary subgroup of `GL n R` is its star. -/
theorem coe_inv_eq_star_of_mem_unitarySubgroup (hg : g ∈ unitarySubgroup (GL n R)) :
    ((g⁻¹ : GL n R) : Matrix n n R) = star (g : Matrix n n R) :=
  (Units.eq_inv_of_mul_eq_one_left
    ((mem_unitaryGroup_iff.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hg)))).symm

/-- A determinant-one matrix lies in the unitary subgroup of `GL n R` exactly when it lies in
Mathlib's special unitary group; over `ℝ` this is the special orthogonal group
`Matrix.specialOrthogonalGroup n ℝ`. -/
theorem toGL_mem_unitarySubgroup_iff {g : SpecialLinearGroup n R} :
    SpecialLinearGroup.toGL g ∈ unitarySubgroup (GL n R) ↔
      (g : Matrix n n R) ∈ specialUnitaryGroup n R := by
  rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, SpecialLinearGroup.coe_GL_coe_matrix,
    mem_specialUnitaryGroup_iff, and_iff_left g.property]

variable [TrivialStar R]

/-- Over a ring with trivial star, an invertible matrix lies in the unitary subgroup of `GL n R`
exactly when its transpose is a right inverse. -/
theorem mem_unitarySubgroup_GL_iff :
    g ∈ unitarySubgroup (GL n R) ↔ (g : Matrix n n R) * (g : Matrix n n R)ᵀ = 1 := by
  rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, mem_unitaryGroup_iff, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

/-- Over a ring with trivial star, the inverse of an element of the unitary subgroup of `GL n R` is
its transpose. -/
theorem coe_inv_eq_transpose_of_mem_unitarySubgroup (hg : g ∈ unitarySubgroup (GL n R)) :
    ((g⁻¹ : GL n R) : Matrix n n R) = (g : Matrix n n R)ᵀ := by
  rw [coe_inv_eq_star_of_mem_unitarySubgroup hg, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

/-- Over a ring with trivial star, the transpose of an element of the unitary subgroup of `GL n R`
is a left inverse. -/
theorem transpose_mul_self_of_mem_unitarySubgroup (hg : g ∈ unitarySubgroup (GL n R)) :
    (g : Matrix n n R)ᵀ * (g : Matrix n n R) = 1 := by
  rw [← coe_inv_eq_transpose_of_mem_unitarySubgroup hg, Units.inv_mul]

/-- Over a ring with trivial star, an invertible matrix lies in the unitary subgroup of `GL n R`
exactly when its transpose is a left inverse. -/
theorem mem_unitarySubgroup_GL_iff_transpose_mul_self :
    g ∈ unitarySubgroup (GL n R) ↔ (g : Matrix n n R)ᵀ * (g : Matrix n n R) = 1 := by
  rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, mem_unitaryGroup_iff', star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

/-- Over a ring with trivial star, conjugation by an element `g` of the unitary subgroup of
`GL n R` is `A ↦ g * A * gᵀ`. -/
theorem toConjAct_smul_eq_mul_mul_transpose_of_mem_unitarySubgroup
    (hg : g ∈ unitarySubgroup (GL n R)) (A : Matrix n n R) :
    ConjAct.toConjAct g • A = (g : Matrix n n R) * A * (g : Matrix n n R)ᵀ := by
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct,
    coe_inv_eq_transpose_of_mem_unitarySubgroup hg]

/-- Over a ring with trivial star, an element `g` of the unitary subgroup of `GL n R` satisfies
`g * A * gᵀ = A` exactly when it commutes with `A`. -/
theorem mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup
    (hg : g ∈ unitarySubgroup (GL n R)) (A : Matrix n n R) :
    (g : Matrix n n R) * A * (g : Matrix n n R)ᵀ = A ↔ Commute (g : Matrix n n R) A := by
  rw [← coe_inv_eq_transpose_of_mem_unitarySubgroup hg, Units.mul_inv_eq_iff_eq_mul,
    commute_iff_eq]

/-- Over a ring with trivial star, conjugation by an element of the unitary subgroup of `GL n R`
preserves and reflects symmetry. -/
theorem isSymm_toConjAct_smul_iff_of_mem_unitarySubgroup (hg : g ∈ unitarySubgroup (GL n R))
    {A : Matrix n n R} : (ConjAct.toConjAct g • A).IsSymm ↔ A.IsSymm := by
  have key {h : GL n R} (hh : h ∈ unitarySubgroup (GL n R)) {B : Matrix n n R} (hB : B.IsSymm) :
      (ConjAct.toConjAct h • B).IsSymm :=
    toConjAct_smul_eq_mul_mul_transpose_of_mem_unitarySubgroup hh B ▸ hB.mul_mul_transpose _
  exact ⟨fun h ↦ by simpa [ConjAct.toConjAct_inv] using key (inv_mem hg) h, key hg⟩

end TauCeti

/-- An injective map `f` commuting with the involutions sends an invertible matrix to a unitary one
exactly when the matrix is unitary. -/
theorem Matrix.GeneralLinearGroup.map_mem_unitarySubgroup_iff {n R S : Type*} [Fintype n]
    [DecidableEq n] [CommRing R] [StarRing R] [CommRing S] [StarRing S] {f : R →+* S}
    (hf_inj : Function.Injective f) (hf : ∀ x, f (star x) = star (f x)) {g : GL n R} :
    map f g ∈ unitarySubgroup (GL n S) ↔ g ∈ unitarySubgroup (GL n R) := by
  rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup,
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, val_map_apply]
  exact Matrix.map_mem_unitary_iff hf_inj hf

namespace Equiv

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  (e : n ≃ p) (R : Type*) [Semiring R] [StarRing R]

/-- Reindexing commutes with the star operation of the general linear group, the conjugate
transpose. -/
@[simp]
theorem star_reindexGL (M : GL n R) : star (e.reindexGL R M) = e.reindexGL R (star M) :=
  Units.ext <| by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]

omit [StarRing R] in
/-- **Congruence commutes with reindexing**: `M ↦ star M * A * M` computed after reindexing `M`
and `A` along `e` is the reindexing of `star M * A * M`. -/
theorem star_reindexGL_mul_reindex_mul_reindexGL [Star R] (M : GL n R) (A : Matrix n n R) :
    star (e.reindexGL R M : Matrix p p R) * Matrix.reindex e e A *
        (e.reindexGL R M : Matrix p p R) =
      Matrix.reindex e e (star (M : Matrix n n R) * A * (M : Matrix n n R)) := by
  simp only [coe_reindexGL, Matrix.reindex_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

omit [StarRing R] in
/-- **Restricting a congruence along a bijection**: restricting `M * A * Mᴴ` along `f` conjugates
the restriction of `A` by the relabelled matrix `f.symm.reindexGL R M`. -/
theorem submatrix_mul_mul_conjTranspose [Star R] (f : p ≃ n) (M : GL n R) (A : Matrix n n R) :
    ((M : Matrix n n R) * A * (M : Matrix n n R)ᴴ).submatrix f f =
      (f.symm.reindexGL R M : Matrix p p R) * A.submatrix f f *
        (f.symm.reindexGL R M : Matrix p p R)ᴴ := by
  rw [coe_reindexGL, Equiv.symm_symm]
  exact (Matrix.submatrix_mul_submatrix_mul_conjTranspose _ A f f).symm

variable {e R} in
/-- **Reindexing preserves the unitary group of a form**: reindexing an invertible matrix `M` along
`e` gives an element of the unitary group of the reindexed Gram matrix exactly when `M` preserves
the form of `A`. -/
theorem reindexGL_mem_unitaryGroupOf_iff {A : Matrix n n R} {M : GL n R} :
    e.reindexGL R M ∈ Matrix.unitaryGroupOf (Matrix.reindex e e A) ↔
      M ∈ Matrix.unitaryGroupOf A := by
  rw [Matrix.mem_unitaryGroupOf_iff, Matrix.mem_unitaryGroupOf_iff,
    star_reindexGL_mul_reindex_mul_reindexGL]
  exact (Matrix.reindex e e).injective.eq_iff

/-- **Reindexing maps the unitary group of a form onto the unitary group of the reindexed form.**
-/
@[simp]
theorem map_reindexGL_unitaryGroupOf (A : Matrix n n R) :
    (Matrix.unitaryGroupOf A).map (e.reindexGL R) =
      Matrix.unitaryGroupOf (Matrix.reindex e e A) := by
  ext M
  rw [mem_map_reindexGL_iff, ← reindexGL_mem_unitaryGroupOf_iff (e := e),
    reindexGL_apply_symm_reindexGL]

/-- **Reindexing preserves the unitary subgroup** of the general linear group. For a trivial star
operation this is the orthogonal subgroup. -/
@[simp]
theorem map_reindexGL_unitarySubgroup :
    (unitarySubgroup (GL n R)).map (e.reindexGL R) = unitarySubgroup (GL p R) := by
  rw [← Matrix.unitaryGroupOf_one, ← Matrix.unitaryGroupOf_one, map_reindexGL_unitaryGroupOf,
    Matrix.reindex_apply, Matrix.submatrix_one_equiv]

end Equiv
