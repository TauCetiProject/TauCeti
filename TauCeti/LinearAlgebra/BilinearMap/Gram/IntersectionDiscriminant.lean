/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
import TauCeti.LinearAlgebra.FreeModule.Int.Relation
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Discriminants of lattice intersections

Let `y` be a finite family in a module, `B` a bilinear form and `L` a `ℤ`-submodule.
If `B` takes values in the image of `ℤ` on `L ∩ ℤ·y`, the Gram determinant of `y`
times the relative index squared lies in the image of `ℤ`. Over a partially ordered
ring, a positive Gram determinant and finite index make the product at least one.
This applies to independent columns in a positive definite matrix pairing.

## Main results

* `LinearMap.BilinForm.exists_int_eq_gramDet_mul_relIndex_sq`: integrality of the product.
* `LinearMap.BilinForm.one_le_gramDet_mul_relIndex_sq_of_gramDet_pos`: the lower bound
  for a positive Gram determinant and finite index.
* `Submodule.one_le_det_transpose_mul_mul_mul_relIndex_sq`: the bound for independent columns in a
  positive definite pairing.
-/

public section

open Matrix Module Submodule
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {R M n : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype n] [DecidableEq n]

/-- If `B` takes values in the image of `ℤ` on `L ∩ ℤ·y`, the Gram determinant of `y`
times the relative index squared lies in the image of `ℤ`. For infinite index the relative
index is zero. -/
theorem exists_int_eq_gramDet_mul_relIndex_sq (B : BilinForm R M) (L : Submodule ℤ M)
    (y : n → M) (hL : ∀ v ∈ L ⊓ span ℤ (Set.range y), ∀ w ∈ L ⊓ span ℤ (Set.range y),
      ∃ d : ℤ, B v w = d) :
    ∃ d : ℤ, (d : R) = B.gramDet y *
      (L.toAddSubgroup.relIndex (span ℤ (Set.range y)).toAddSubgroup : R) ^ 2 := by
  by_cases hfin : L.toAddSubgroup.relIndex (span ℤ (Set.range y)).toAddSubgroup = 0
  · exact ⟨0, by simp [hfin]⟩
  obtain ⟨b, hb⟩ := L.exists_basis_comap_natAbs_det_eq_relIndex y hfin
  let U := (Pi.basisFun ℤ n).toMatrix ((↑) ∘ b)
  have hU : U.det.natAbs = L.toAddSubgroup.relIndex (span ℤ (Set.range y)).toAddSubgroup := by
    simpa only [U, Basis.det_apply] using hb
  let w (j : n) := Fintype.linearCombination ℤ y (b j : n → ℤ)
  have hw (j : n) : w j ∈ L ⊓ span ℤ (Set.range y) := by
    rw [← Fintype.range_linearCombination]
    exact ⟨Submodule.mem_comap.mp (b j).property, LinearMap.mem_range_self _ _⟩
  choose a ha using fun i j ↦ hL (w i) (hw i) (w j) (hw j)
  let D : Matrix n n ℤ := of a
  have hw_eq : w = fun j ↦ ∑ i, U i j • y i := by
    funext j
    simp only [w, U, Fintype.linearCombination_apply, Basis.toMatrix_apply, Function.comp_apply,
      Pi.basisFun_repr]
  refine ⟨D.det, ?_⟩
  calc
    (D.det : R) = (D.map (Int.castRingHom R)).det := (Int.castRingHom R).map_det D
    _ = B.gramDet w := by
      rw [gramDet_def]
      congr 1
      ext i j
      simpa only [D, Matrix.map_apply, of_apply, Int.coe_castRingHom] using (ha i j).symm
    _ = _ := by
      rw [hw_eq, gramDet_sum_smul, eq_intCast, ← Int.cast_pow,
        ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast, hU, mul_comm]

/-- With positive Gram determinant, integral pairing on `L ∩ ℤ·y` and finite index, the
Gram determinant times the relative index squared is at least one. -/
theorem one_le_gramDet_mul_relIndex_sq_of_gramDet_pos [PartialOrder R] [IsStrictOrderedRing R]
    (B : BilinForm R M) (L : Submodule ℤ M) {y : n → M} (hdet : 0 < B.gramDet y)
    (hL : ∀ v ∈ L ⊓ span ℤ (Set.range y), ∀ w ∈ L ⊓ span ℤ (Set.range y), ∃ d : ℤ, B v w = d)
    (hfin : L.toAddSubgroup.relIndex (span ℤ (Set.range y)).toAddSubgroup ≠ 0) :
    1 ≤ B.gramDet y * (L.toAddSubgroup.relIndex (span ℤ (Set.range y)).toAddSubgroup : R) ^ 2 := by
  obtain ⟨d, hd⟩ := B.exists_int_eq_gramDet_mul_relIndex_sq L y hL
  have hindex : 0 < (L.toAddSubgroup.relIndex (span ℤ (Set.range y)).toAddSubgroup : R) := by
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfin)
  have hpos : (0 : R) < d := hd.symm ▸ mul_pos hdet (pow_pos hindex _)
  have hdpos : 0 < d := Int.cast_pos.mp hpos
  rw [← hd]
  exact_mod_cast Int.add_one_le_iff.mpr hdpos

end LinearMap.BilinForm

namespace Submodule

variable {C n : Type*} [Fintype C] [Fintype n] [DecidableEq n]

/-- The discriminant of `L ∩ ℤ·Y` is at least one for independent columns in a positive
definite matrix pairing that is integral on the intersection, when the intersection has
finite index in `ℤ·Y`. -/
theorem one_le_det_transpose_mul_mul_mul_relIndex_sq {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] (L : Submodule ℤ (C → R)) {G : Matrix C C R}
    (hG : G.PosDef) {Y : Matrix C n R} (hY : LinearIndependent R Y.col)
    (hL : ∀ v ∈ L ⊓ span ℤ (Set.range Y.col), ∀ w ∈ L ⊓ span ℤ (Set.range Y.col),
      ∃ d : ℤ, v ⬝ᵥ (G *ᵥ w) = d)
    (hfin : L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup ≠ 0) :
    1 ≤ (Yᵀ * G * Y).det *
      (L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup : R) ^ 2 := by
  classical
  have hgram : (Matrix.toBilin' G).gramDet Y.col = (Yᵀ * G * Y).det := by
    rw [LinearMap.BilinForm.gramDet_def]
    congr 1
    ext i j
    rw [Matrix.of_apply, Matrix.toBilin'_apply', ← Matrix.col_mul_eq_mulVec_col,
      Matrix.mul_assoc, Matrix.mul_apply]
    simp only [dotProduct, Matrix.col_apply, Matrix.transpose_apply]
  have htranspose : Yᴴ = Yᵀ := by
    ext i j
    have : Nonempty C := ⟨j⟩
    have : TrivialStar R := hG.trivialStar
    simp only [conjTranspose_eq_transpose_of_trivial]
  have hdet : 0 < (Yᵀ * G * Y).det := by
    rw [← htranspose]
    exact (hG.conjTranspose_mul_mul_same (mulVec_injective_iff.mpr hY)).det_pos
  rw [← hgram] at hdet ⊢
  exact (Matrix.toBilin' G).one_le_gramDet_mul_relIndex_sq_of_gramDet_pos L hdet
    (by simpa only [Matrix.toBilin'_apply'] using hL) hfin

end Submodule
