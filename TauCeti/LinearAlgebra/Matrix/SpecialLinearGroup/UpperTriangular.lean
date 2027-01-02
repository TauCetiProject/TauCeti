/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic

/-!
# Diagonal Levi projection for upper-triangular special linear matrices

Taking the diagonal of an upper-triangular determinant-one matrix preserves its determinant.
It therefore defines an idempotent group endomorphism of the special-linear Borel over any
commutative ring. Its fixed points are the diagonal matrices and its kernel consists of
upper-unitriangular matrices. Every element factors uniquely as a kernel element followed by
a fixed point. Naturality in the coefficient ring lets this projection be represented by a
morphism of affine group schemes.

Upper-unitriangular matrices have determinant one, so they all come from the special linear group.
In terms of subgroups of `SL_n(A)`, the upper-triangular subgroup is the product of the
upper-unitriangular subgroup and the diagonal torus, which meet trivially.

The construction restricts `UpperTriangularGroup.diag` and
`UpperTriangularGroup.diagonalHom` to determinant one.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 17.
* T. A. Springer, *Linear Algebraic Groups*, §6.3.
-/

public section

namespace TauCeti.SpecialLinear.UpperTriangular

open Matrix

variable {m : Type*} [Fintype m] [LinearOrder m] {A : Type*} [CommRing A]

/-- Upper-unitriangular matrices have determinant one, so they lie in the image of the special
linear group. -/
theorem upperUnitriangularGroup_le_range_toGL :
    upperUnitriangularGroup m A ≤ (SpecialLinearGroup.toGL : SpecialLinearGroup m A →* _).range :=
  fun u hu ↦ by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker]
    exact UpperUnitriangularGroup.det_coe ⟨u, hu⟩

/-- The diagonal Levi projection of the upper-triangular special linear group. -/
def diagonalProjection :
    (upperTriangularGroup m A).comap SpecialLinearGroup.toGL →*
      (upperTriangularGroup m A).comap SpecialLinearGroup.toGL where
  toFun g :=
    ⟨⟨Matrix.diagonal fun i ↦ (g.val : Matrix m m A) i i, by
      rw [Matrix.det_diagonal, ← Matrix.det_of_isUpperTriangular
        (UpperTriangularGroup.mem_comap_toGL_iff.mp g.property)]
      exact g.val.property⟩,
      UpperTriangularGroup.mem_comap_toGL_iff.mpr (Matrix.blockTriangular_diagonal _)⟩
  map_one' := by ext i j; simp
  map_mul' g h := by
    ext i j
    -- Unpack the determinant-one and subgroup carriers before computing matrix multiplication.
    change Matrix.diagonal (fun k ↦ ((g.val : Matrix m m A) * h.val) k k) i j =
      (Matrix.diagonal (fun k ↦ (g.val : Matrix m m A) k k) *
        Matrix.diagonal (fun k ↦ (h.val : Matrix m m A) k k)) i j
    rw [Matrix.diagonal_mul_diagonal]
    congr 2
    funext k
    simpa only [Pi.mul_apply, Matrix.diag_apply] using congrFun (Matrix.IsUpperTriangular.diag_mul
      (UpperTriangularGroup.mem_comap_toGL_iff.mp g.property)
      (UpperTriangularGroup.mem_comap_toGL_iff.mp h.property)) k

/-- The projection retains precisely the diagonal entries of the original matrix. -/
@[simp]
theorem diagonalProjection_coe
    (g : (upperTriangularGroup m A).comap SpecialLinearGroup.toGL) :
    ((diagonalProjection g).val : Matrix m m A) =
      Matrix.diagonal (fun i ↦ (g.val : Matrix m m A) i i) := (rfl)

/-- Diagonal projection is idempotent. -/
@[simp]
theorem diagonalProjection_idempotent
    (g : (upperTriangularGroup m A).comap SpecialLinearGroup.toGL) :
    diagonalProjection (diagonalProjection g) = diagonalProjection g := by
  ext i j
  simp

/-- The fixed points of diagonal projection are exactly the diagonal matrices. -/
@[simp]
theorem diagonalProjection_eq_self_iff
    (g : (upperTriangularGroup m A).comap SpecialLinearGroup.toGL) :
    diagonalProjection g = g ↔ (g.val : Matrix m m A).IsDiag := by
  constructor
  · intro h
    have hmat := congrArg (fun x : (upperTriangularGroup m A).comap SpecialLinearGroup.toGL ↦
      (x.val : Matrix m m A)) h
    rw [diagonalProjection_coe] at hmat
    exact hmat ▸ Matrix.isDiag_diagonal _
  · intro h
    apply Subtype.ext
    apply SpecialLinearGroup.ext
    intro i j
    exact congrFun (congrFun h.diagonal_diag i) j

/-- The kernel of diagonal projection consists exactly of upper-unitriangular matrices. -/
@[simp]
theorem diagonalProjection_eq_one_iff
    (g : (upperTriangularGroup m A).comap SpecialLinearGroup.toGL) :
    diagonalProjection g = 1 ↔
      SpecialLinearGroup.toGL g.val ∈ upperUnitriangularGroup m A := by
  rw [UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  constructor
  · intro h
    refine ⟨UpperTriangularGroup.mem_comap_toGL_iff.mp g.property, fun i ↦ ?_⟩
    have hi := congrArg (fun x : (upperTriangularGroup m A).comap SpecialLinearGroup.toGL ↦
      (x.val : Matrix m m A) i i) h
    simpa using hi
  · rintro ⟨_, h⟩
    ext i j
    simpa using congrFun (congrFun
      (congrArg Matrix.diagonal (funext h)) i) j

/-- The kernel of diagonal projection is the upper-unitriangular subgroup, viewed inside the
upper-triangular special linear group. -/
theorem ker_diagonalProjection :
    (diagonalProjection (m := m) (A := A)).ker =
      ((upperUnitriangularGroup m A).comap SpecialLinearGroup.toGL).subgroupOf
        ((upperTriangularGroup m A).comap SpecialLinearGroup.toGL) := by
  ext g
  rw [MonoidHom.mem_ker, diagonalProjection_eq_one_iff, Subgroup.mem_subgroupOf,
    Subgroup.mem_comap]

/-- Diagonal projection commutes with every homomorphism of coefficient rings. -/
@[simp]
theorem map_diagonalProjection {B : Type*} [CommRing B] (f : A →+* B)
    (g : (upperTriangularGroup m A).comap SpecialLinearGroup.toGL) :
    SpecialLinearGroup.map f (diagonalProjection g).val =
      (diagonalProjection ⟨SpecialLinearGroup.map f g.val,
        UpperTriangularGroup.mem_comap_toGL_iff.mpr
          ((UpperTriangularGroup.mem_comap_toGL_iff.mp g.property).map f)⟩).val := by
  ext i j
  simp [diagonalProjection_coe, Matrix.diagonal_apply, apply_ite f]

/-- Every upper-triangular determinant-one matrix factors uniquely into an upper-unitriangular
matrix followed by a diagonal determinant-one matrix. -/
theorem existsUnique_unipotent_mul_diagonal
    (g : (upperTriangularGroup m A).comap SpecialLinearGroup.toGL) :
    ∃! p : (upperTriangularGroup m A).comap SpecialLinearGroup.toGL ×
        (upperTriangularGroup m A).comap SpecialLinearGroup.toGL,
      SpecialLinearGroup.toGL p.1.val ∈ upperUnitriangularGroup m A ∧
        (p.2.val : Matrix m m A).IsDiag ∧ p.1 * p.2 = g := by
  refine ⟨(g * (diagonalProjection g)⁻¹, diagonalProjection g), ?_, ?_⟩
  · refine ⟨(diagonalProjection_eq_one_iff _).mp ?_,
      (diagonalProjection_eq_self_iff _).mp (diagonalProjection_idempotent g), ?_⟩
    · simp
    · simp
  · rintro ⟨v, d⟩ ⟨hv, hd, hprod⟩
    have hdiag : diagonalProjection g = d := by
      rw [← hprod, map_mul, (diagonalProjection_eq_one_iff v).mpr hv,
        (diagonalProjection_eq_self_iff d).mpr hd, one_mul]
    apply Prod.ext
    · exact (eq_mul_inv_iff_mul_eq.mpr hprod).trans (congrArg (g * ·⁻¹) hdiag.symm)
    · exact hdiag.symm

/-- The upper-triangular subgroup of `SL_n(A)` is generated by the upper-unitriangular subgroup
and the diagonal torus: every upper-triangular matrix is its unipotent part times its diagonal
part. -/
theorem comap_upperUnitriangularGroup_sup_diagonalTorus {n : ℕ} :
    (upperUnitriangularGroup (Fin n) A).comap SpecialLinearGroup.toGL ⊔
        SpecialLinearGroup.diagonalTorus A n =
      (upperTriangularGroup (Fin n) A).comap SpecialLinearGroup.toGL := by
  refine le_antisymm (sup_le (Subgroup.comap_mono
    UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup) fun g hg ↦ ?_)
    fun g hg ↦ ?_
  · rw [UpperTriangularGroup.mem_comap_toGL_iff,
      ← (SpecialLinearGroup.mem_diagonalTorus_iff.mp hg).diagonal_diag]
    exact Matrix.blockTriangular_diagonal _
  · obtain ⟨⟨u, d⟩, hu, hd, hprod⟩ := (existsUnique_unipotent_mul_diagonal ⟨g, hg⟩).exists
    have hmul : u.val * d.val = g := congrArg Subtype.val hprod
    rw [← hmul]
    exact Subgroup.mul_mem_sup (Subgroup.mem_comap.mpr hu)
      (SpecialLinearGroup.mem_diagonalTorus_iff.mpr hd)

/-- The upper-unitriangular subgroup of `SL_n(A)` meets the diagonal torus trivially: diagonal
projection is trivial on the former and fixes the latter. -/
theorem comap_upperUnitriangularGroup_inf_diagonalTorus {n : ℕ} :
    (upperUnitriangularGroup (Fin n) A).comap SpecialLinearGroup.toGL ⊓
      SpecialLinearGroup.diagonalTorus A n = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr ?_
  obtain ⟨hU, hD⟩ := Subgroup.mem_inf.mp hg
  let b : (upperTriangularGroup (Fin n) A).comap SpecialLinearGroup.toGL :=
    ⟨g, Subgroup.comap_mono
      UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hU⟩
  have hself : diagonalProjection b = b :=
    (diagonalProjection_eq_self_iff b).mpr (SpecialLinearGroup.mem_diagonalTorus_iff.mp hD)
  exact congrArg Subtype.val (hself.symm.trans ((diagonalProjection_eq_one_iff b).mpr hU))

end TauCeti.SpecialLinear.UpperTriangular
