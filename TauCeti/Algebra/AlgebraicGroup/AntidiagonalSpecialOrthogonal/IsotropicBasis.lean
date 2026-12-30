/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basis
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Symmetric
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent

/-!
# Antidiagonal bases extending a basis of a maximal isotropic subspace

Let `B` be a nondegenerate symmetric bilinear form on a vector space `V` of dimension `l` over a
field in which `2` is invertible and every element is a square (for instance an algebraically closed
field of characteristic not two). Every basis `e` of a totally isotropic subspace of dimension
`l / 2` extends to a basis `b` of `V` whose Gram matrix is the antidiagonal matrix `J_l`
(`TauCeti.AntidiagonalSpecialOrthogonal.formMatrix`), with `e` in the first `l / 2` positions, in
its given order. So an ordered basis adapted to a flag in the isotropic subspace gives coordinates
in which `B` is the form of `SO_l^J` and the flag is the standard one. This is the orthogonal
counterpart of `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_inl_eq`.

The dual partners `f'` of `e` are chosen isotropic
(`LinearMap.BilinForm.IsSymm.exists_dual_isotropic_family`) and placed in the mirror positions
`l - 1 - i`. For odd `l` the middle vector is an anisotropic vector orthogonal to `e` and `f'`
(`LinearMap.BilinForm.IsSymm.exists_orthogonal_apply_self_ne_zero`), rescaled by a square root to
have square length `1`.

## Main declarations

* `TauCeti.AntidiagonalSpecialOrthogonal.exists_basis_toMatrix_eq_formMatrix_castLE_eq`: the
  extension.
* `TauCeti.AntidiagonalSpecialOrthogonal.nondegenerate_toBilin'_formMatrix` and
  `TauCeti.AntidiagonalSpecialOrthogonal.toBilin'_formMatrix_mulVec`: the form `x ↦ y ↦ xᵀ J_l y`
  on `k^l` is nondegenerate, and matrices of `O_l^J` act on it by isometries.
* `TauCeti.AntidiagonalSpecialOrthogonal.toMatrix_mem_constantForm_pointsSubgroup`: the
  change-of-basis matrix of a basis of `k^l` with Gram matrix `J_l` lies in `O_l^J`.
-/

public section

namespace TauCeti.AntidiagonalSpecialOrthogonal

open LinearMap (BilinForm)
open LinearMap.BilinForm Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : BilinForm K V}

/-- **Antidiagonal bases.** For a nondegenerate symmetric form on a space of dimension `l`, over a
field in which `2` is invertible and every element is a square, every basis `e` of a totally
isotropic subspace of dimension `l / 2` extends to a basis whose Gram matrix is `J_l`, with `e` in
the first `l / 2` positions. -/
theorem exists_basis_toMatrix_eq_formMatrix_castLE_eq [Invertible (2 : K)]
    (hsq : ∀ a : K, IsSquare a) (hB : B.IsSymm) (hnd : B.Nondegenerate) {l : ℕ}
    (hl : finrank K V = l)
    {U : Submodule K V} (hU : U ≤ B.orthogonal U) (e : Basis (Fin (l / 2)) K U) :
    ∃ b : Basis (Fin l) K V, toMatrix b B = formMatrix K l ∧
      ∀ i : Fin (l / 2), b (Fin.castLE (Nat.div_le_self l 2) i) = e i := by
  classical
  let f (i : Fin (l / 2)) : V := (B.toDual hnd).symm (Subspace.dualLift U (e.coord i))
  have hfe (i j : Fin (l / 2)) : B (f i) (e j) = if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simp [f, hij]
  have he (i j : Fin (l / 2)) : B (e i) (e j) = 0 :=
    (mem_orthogonal_iff.mp (hU (e j).property)) (e i) (e i).property
  obtain ⟨f', hf'e, hf'f', -⟩ := hB.exists_dual_isotropic_family (fun i ↦ (e i : V)) f he hfe
  -- The middle vector, needed only for odd `l`.
  obtain ⟨u, heu, hfu, huu⟩ : ∃ u : V, (∀ i, B (e i) u = 0) ∧ (∀ i, B (f' i) u = 0) ∧
      (l % 2 = 1 → B u u = 1) := by
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · exact ⟨0, by simp, by simp, by omega⟩
    · obtain ⟨u, h1, h2, h3⟩ := hB.exists_orthogonal_apply_self_ne_zero hnd
        (fun i ↦ (e i : V)) f' he hf'e hf'f' (by rw [Fintype.card_fin]; omega)
      obtain ⟨r, hr⟩ := hsq (B u u)
      have hr0 : r ≠ 0 := by rintro rfl; exact h3 (by rw [hr, mul_zero])
      refine ⟨r⁻¹ • u, fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ ?_⟩
      · rw [map_smul, h1 i, smul_zero]
      · rw [map_smul, h2 i, smul_zero]
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hr]
        field_simp
  let d (i : Fin l) : V :=
    if h : (i : ℕ) < l / 2 then e ⟨i, h⟩
    else if h' : l - 1 - i < l / 2 then f' ⟨l - 1 - i, h'⟩ else u
  have hef' (i j : Fin (l / 2)) : B (e i) (f' j) = if j = i then 1 else 0 := by rw [hB.eq, hf'e]
  have hue (i : Fin (l / 2)) : B u (e i) = 0 := by rw [hB.eq]; exact heu i
  have huf (i : Fin (l / 2)) : B u (f' i) = 0 := by rw [hB.eq]; exact hfu i
  have hd (i j : Fin l) : B (d i) (d j) = formMatrix K l i j := by
    have := i.isLt
    have := j.isLt
    rw [formMatrix_apply]
    simp only [d]
    -- The cases are the pairings `e`/`e`, `e`/`f'`, `f'`/`f'` and those involving the middle
    -- vector `u`; each reduces to an index comparison against the antidiagonal `j = rev i`.
    split_ifs <;>
      simp_all only [Fin.ext_iff, Fin.is_lt, Fin.val_rev, tsub_lt_self_iff, Order.lt_add_one_iff,
        zero_le, and_true, zero_ne_one, one_ne_zero, not_lt, ite_eq_left_iff, ite_eq_right_iff,
        imp_false, Decidable.not_not, ne_eq] <;>
      first | omega | exact huu (by omega)
  have hli : LinearIndependent K d :=
    linearIndependent_of_isUnit_det (B := B) (a := 1) (one_mem _)
      (fun i j ↦ by rw [hd, one_mul]) isUnit_det_formMatrix
  have hcard : Fintype.card (Fin l) = finrank K V := by rw [Fintype.card_fin, hl]
  let b := basisOfLinearIndependentOfCardEqFinrank' d hli hcard
  have hb : ⇑b = d := coe_basisOfLinearIndependentOfCardEqFinrank' d hli hcard
  refine ⟨b, Matrix.ext fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [toMatrix_apply, hb, hd]
  · rw [hb]
    simp [d]

/-! ### The form `x ↦ y ↦ xᵀ J_l y` on `k^l` -/

section StandardForm

open scoped Matrix

variable {k : Type*} [Field k] {l : ℕ}

/-- The form `x ↦ y ↦ xᵀ J_l y` is nondegenerate. -/
theorem nondegenerate_toBilin'_formMatrix :
    (Matrix.toBilin' (formMatrix k l)).Nondegenerate :=
  (Matrix.Nondegenerate.of_det_ne_zero isUnit_det_formMatrix.ne_zero).toBilin'

/-- A matrix with `g J_l gᵀ = J_l` also satisfies `gᵀ J_l g = J_l`, so it is an isometry of the
form `x ↦ y ↦ xᵀ J_l y` acting on column vectors. -/
theorem toBilin'_formMatrix_mulVec {T : Type*} [CommRing T] {g : Matrix (Fin l) (Fin l) T}
    (hg : g * formMatrix T l * gᵀ = formMatrix T l) (x y : Fin l → T) :
    Matrix.toBilin' (formMatrix T l) (g *ᵥ x) (g *ᵥ y) =
      Matrix.toBilin' (formMatrix T l) x y := by
  rw [mul_formMatrix_mul_transpose_eq_iff, ← transpose_mul_formMatrix_mul_eq_iff] at hg
  conv_rhs => rw [← hg, ← Matrix.toBilin'_comp]
  simp

/-- The matrix whose columns form a basis of `k^l` in which the form `x ↦ y ↦ xᵀ J_l y` has Gram
matrix `J_l` lies in `O_l^J`. -/
theorem toMatrix_mem_constantForm_pointsSubgroup (b : Basis (Fin l) k (Fin l → k))
    (hb : toMatrix b (Matrix.toBilin' (formMatrix k l)) = formMatrix k l)
    [Invertible ((Pi.basisFun k (Fin l)).toMatrix b)] :
    unitOfInvertible ((Pi.basisFun k (Fin l)).toMatrix b) ∈
      ConstantForm.pointsSubgroup (formMatrix k l) := by
  have h := toMatrix_mul_basis_toMatrix (Pi.basisFun k (Fin l)) b
    (Matrix.toBilin' (formMatrix k l))
  rw [toMatrix_basisFun, toMatrix'_toBilin', hb,
    transpose_mul_formMatrix_mul_eq_iff, ← mul_formMatrix_mul_transpose_eq_iff] at h
  rwa [ConstantForm.mem_pointsSubgroup_iff, val_unitOfInvertible]

end StandardForm

end TauCeti.AntidiagonalSpecialOrthogonal
