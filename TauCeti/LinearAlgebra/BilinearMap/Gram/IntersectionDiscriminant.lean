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
times the square of the index of `L ∩ ℤ·y` in `ℤ·y` lies in the image of `ℤ`.
When `y` is `ℤ`-linearly independent and the index is finite, this product is the
discriminant of the intersection, the Gram determinant under `B` of a `ℤ`-basis of `L ∩ ℤ·y`.

With this integrality assumption, over a partially ordered ring satisfying
`IsStrictOrderedRing`, a positive Gram determinant and finite index give a lower bound
of one for the product. The matrix bound applies over a linearly ordered ring satisfying
`IsStrictOrderedRing` to independent columns in a positive definite matrix pairing.

## Main results

* `LinearMap.BilinForm.exists_int_eq_gramDet_mul_relIndex_sq`: integrality of the product.
* `LinearMap.BilinForm.one_le_gramDet_mul_relIndex_sq_of_gramDet_pos`: the lower bound over a
  partially ordered ring for a positive Gram determinant, integral pairing and finite index.
* `Submodule.one_le_det_transpose_mul_mul_mul_relIndex_sq`: the bound for independent columns in a
  positive definite matrix pairing over a linearly ordered ring.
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
  have hsq : (U.det : R) ^ 2 =
      (L.toAddSubgroup.relIndex (span ℤ (Set.range y)).toAddSubgroup : R) ^ 2 := by
    rw [← hU]
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → R) (Int.natAbs_sq U.det).symm
  let f := Fintype.linearCombination ℤ y
  let w : n → M := f ∘ ((↑) ∘ b)
  have hw (j : n) : w j ∈ L ⊓ span ℤ (Set.range y) := by
    simp only [w, f, Function.comp_apply, ← Fintype.range_linearCombination]
    exact ⟨Submodule.mem_comap.mp (b j).property, LinearMap.mem_range_self _ _⟩
  choose a ha using fun i j ↦ hL (w i) (hw i) (w j) (hw j)
  let D : Matrix n n ℤ := of a
  have hy : f ∘ (Pi.basisFun ℤ n) = y := by
    funext j
    simp only [f, Function.comp_apply, Pi.basisFun_apply, Fintype.linearCombination_apply_single,
      one_smul]
  refine ⟨D.det, ?_⟩
  calc
    (D.det : R) = (D.map fun x ↦ (x : R)).det := Int.cast_det D
    _ = B.gramDet w := by
      rw [gramDet_def]
      congr 1
      ext i j
      simpa only [D, Matrix.map_apply, of_apply] using (ha i j).symm
    _ = (U.det : R) ^ 2 * B.gramDet y := by
      simpa only [w, U, hy, eq_intCast] using
        B.gramDet_comp_eq_det_toMatrix_sq_mul f (Pi.basisFun ℤ n) ((↑) ∘ b)
    _ = _ := by rw [hsq, mul_comm]

/-- Over a partially ordered ring satisfying `IsStrictOrderedRing`, a positive Gram determinant,
an integral pairing on `L ∩ ℤ·y` and finite index imply that the Gram determinant times the
relative index squared is at least one. -/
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

/-- Over a linearly ordered ring satisfying `IsStrictOrderedRing`, let `Y` have independent
columns and let `G` be positive definite. If the pairing given by `G` is integral on
`L ∩ ℤ·Y` and the intersection has finite index in `ℤ·Y`, then
`det (Yᵀ G Y) * [ℤ·Y : L ∩ ℤ·Y]² ≥ 1`. The product is the discriminant of the
intersection, the Gram determinant of a `ℤ`-basis for the pairing given by `G`. -/
theorem one_le_det_transpose_mul_mul_mul_relIndex_sq {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] (L : Submodule ℤ (C → R)) {G : Matrix C C R}
    (hG : G.PosDef) {Y : Matrix C n R} (hY : LinearIndependent R Y.col)
    (hL : ∀ v ∈ L ⊓ span ℤ (Set.range Y.col), ∀ w ∈ L ⊓ span ℤ (Set.range Y.col),
      ∃ d : ℤ, v ⬝ᵥ (G *ᵥ w) = d)
    (hfin : L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup ≠ 0) :
    1 ≤ (Yᵀ * G * Y).det *
      (L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup : R) ^ 2 := by
  classical
  have htranspose : Yᴴ = Yᵀ := by
    ext i j
    have : Nonempty C := ⟨j⟩
    have : TrivialStar R := hG.trivialStar
    simp only [conjTranspose_eq_transpose_of_trivial]
  have hdet : 0 < (Yᵀ * G * Y).det := by
    rw [← htranspose]
    exact (hG.conjTranspose_mul_mul_same (mulVec_injective_iff.mpr hY)).det_pos
  rw [← Matrix.gramDet_toBilin'_col] at hdet ⊢
  exact (Matrix.toBilin' G).one_le_gramDet_mul_relIndex_sq_of_gramDet_pos L hdet
    (by simpa only [Matrix.toBilin'_apply'] using hL) hfin

end Submodule
