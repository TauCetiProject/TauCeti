/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.Data.Matrix.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair

/-!
# Block-triangular reduction over pre-valuation rings

Over a pre-valuation ring `A` (a commutative ring in which divisibility is total, including
valuation domains and their quotients such as `ℤ / p^n`), some `W : GL n A` clears a single entry
against a distinct pivot row while preserving rows outside that pair and columns where both rows
vanish. Iterating this clearing step along an embedding `ι : k ↪ n` in order of column weight
`wt : k → α` yields a decomposition `y = U_ι * D` with `U ∈ GL n A`, `D` block upper triangular
for `wt`, and `U⁻¹_ι * y = D`. The decomposition depends on the chosen weight and is noncanonical.
Transposing the row reduction gives a matrix `V ∈ GL n A` that clears all columns of `M * V`
outside `Set.range ι`. All of these specialize the reductions over the valuation pair
`⊤ ⊆ A` (`Subring.isValuationPair_top`) of
`TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair`.
The decomposition and column clearing also hold over products of pre-valuation rings,
by assembling the matrices and invertible operations from the factors.

## Main results

* `Matrix.exists_gl_mul_apply_eq_zero_of_preValuationRing`: some `W : GL n A` clears a single
  entry `(i, a)` using a distinct pivot row `i₀`.
* `Matrix.exists_gl_mul_eq_zero_on_of_preValuationRing`: clears an arbitrary finite set `t` of rows
  in column `a` against a pivot row `i₀ ∉ t`.
* `Matrix.exists_eq_submatrix_mul_blockTriangular_of_preValuationRing`: block-triangular
  decomposition `y = U.val.submatrix id ι * D` with `D.BlockTriangular wt` and
  `U⁻¹.val.submatrix ι id * y = D`.
* `Matrix.exists_mul_gl_apply_eq_zero_off_range_of_preValuationRing`: clears all columns of
  `M * V` outside `Set.range ι`.
* `Matrix.exists_eq_submatrix_mul_blockTriangular_of_ringEquiv_pi` and
  `Matrix.exists_mul_gl_apply_eq_zero_off_range_of_ringEquiv_pi`: the decomposition and
  column-clearing results for a ring presented as a product of pre-valuation rings.

## References

* N. Bourbaki, *Commutative Algebra*, Chapter VI, §1 (valuation rings and divisibility).
* Adapted from `grh-lean` (<https://github.com/lsernau/grh-lean>, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`,
  file `grh/src/Lib/General/LinearAlgebra/HermiteForm.lean`,
  `New.IsValuationPair.hermite` and `New.IsValuationPair.exists_mul_clear_cols`,
  Copyright 2026 Anthropic, PBC, Apache 2.0).
-/

public section

open Finset Matrix

namespace Matrix

section PreValuationRing

variable {A n k : Type*} [CommRing A] [PreValuationRing A] [Fintype n] [DecidableEq n]

/-- Over a pre-valuation ring, given distinct rows `i₀ ≠ i` of a matrix `y` and a column `a`, some
`W : GL n A` clears the entry `(i, a)` of `W * y`, leaves every row other than `i₀` and `i`
unchanged, and leaves every column where both rows `i₀` and `i` vanish unchanged. -/
theorem exists_gl_mul_apply_eq_zero_of_preValuationRing (y : Matrix n k A) {i₀ i : n}
    (hne : i₀ ≠ i) (a : k) :
    ∃ W : GL n A,
      (W.val * y) i a = 0 ∧
      (∀ (r : n) (j : k), r ≠ i₀ → r ≠ i → (W.val * y) r j = y r j) ∧
      ∀ (r : n) (j : k), y i₀ j = 0 → y i j = 0 → (W.val * y) r j = y r j := by
  obtain ⟨W, hW, hother, hfix⟩ :=
    Subring.isValuationPair_top.exists_mulVec_apply_eq_zero hne (y.col a)
  refine ⟨GeneralLinearGroup.map (⊤ : Subring A).subtype W, ?_, fun r j hr₀ hr ↦ ?_,
    fun r j hj₀ hj ↦ ?_⟩ <;> rw [← col_apply (_ * y), col_mul_eq_mulVec_col]
  · exact hW
  · exact hother (y.col j) r hr₀ hr
  · rw [hfix (y.col j) hj₀ hj, col_apply]

/-- Over a pre-valuation ring, for a matrix `y`, a column `a`, a pivot row `i₀`, and a finite set
`t` of rows with `i₀ ∉ t`, some `W : GL n A` clears column `a` in all rows of `t` and leaves every
column in which `i₀` and all rows of `t` vanish unchanged. -/
theorem exists_gl_mul_eq_zero_on_of_preValuationRing (y : Matrix n k A) (a : k) {i₀ : n}
    {t : Finset n} (hi₀ : i₀ ∉ t) :
    ∃ W : GL n A, (∀ i ∈ t, (W.val * y) i a = 0) ∧
      ∀ j : k, y i₀ j = 0 → (∀ i ∈ t, y i j = 0) → ∀ r : n, (W.val * y) r j = y r j := by
  obtain ⟨W, hW, hfix⟩ := Subring.isValuationPair_top.exists_mulVec_eq_zero_on (y.col a) hi₀
  refine ⟨GeneralLinearGroup.map (⊤ : Subring A).subtype W, fun i hi ↦ ?_, fun j hj₀ hjt r ↦ ?_⟩ <;>
    rw [← col_apply (_ * y), col_mul_eq_mulVec_col]
  · exact hW i hi
  · rw [hfix (y.col j) hj₀ hjt, col_apply]

/-- A single row reduction makes the rows indexed by `ι` block upper triangular and clears
all rows outside the range of `ι`. -/
private theorem exists_gl_mul_blockTriangular_and_eq_zero_off_range_of_preValuationRing
    {α : Type*} [Preorder α] (y : Matrix n k A) (ι : k ↪ n) (wt : k → α) :
    ∃ U : GL n A, ((U.val * y).submatrix ι id).BlockTriangular wt ∧
      ∀ (i : n), i ∉ Set.range ι → ∀ j : k, (U.val * y) i j = 0 := by
  obtain ⟨U, hU⟩ := Subring.isValuationPair_top.exists_blockTriangular_and_eq_zero_off_range y ι wt
  exact ⟨GeneralLinearGroup.map (⊤ : Subring A).subtype U, hU⟩

/-- Given an embedding `ι : k ↪ n`, an `n × k` matrix `y` over a pre-valuation ring `A`,
and a column weight `wt : k → α` into a preorder `α`, there exist `U : GL n A` and
`D : Matrix k k A` such that `D` is block upper triangular for `wt`,
`y = U.val.submatrix id ι * D`, and `U⁻¹.val.submatrix ι id * y = D`. -/
theorem exists_eq_submatrix_mul_blockTriangular_of_preValuationRing
    [Fintype k] {α : Type*} [Preorder α] (y : Matrix n k A) (ι : k ↪ n) (wt : k → α) :
    ∃ (U : GL n A) (D : Matrix k k A),
      D.BlockTriangular wt ∧
      y = U.val.submatrix id ι * D ∧
      U⁻¹.val.submatrix ι id * y = D := by
  obtain ⟨U, htri, hrows⟩ :=
    y.exists_gl_mul_blockTriangular_and_eq_zero_off_range_of_preValuationRing ι wt
  refine ⟨U⁻¹, (U.val * y).submatrix ι id, htri, ?_, ?_⟩
  · calc
      y = (U⁻¹.val * (U.val * y)).submatrix id id := by simp [← Matrix.mul_assoc]
      _ = U⁻¹.val.submatrix id ι * (U.val * y).submatrix ι id :=
        submatrix_mul_of_injective_right U⁻¹.val (U.val * y) id ι id ι.injective
          fun i j hij ↦ by_contra fun hi ↦ hij (hrows i hi j)
  · ext i j
    simp [Matrix.mul_apply]

/-- For a `k × n` matrix `M` over a pre-valuation ring `A` and an embedding `ι : k ↪ n`,
some `V : GL n A` clears all columns of `M * V` outside `Set.range ι`. -/
theorem exists_mul_gl_apply_eq_zero_off_range_of_preValuationRing (M : Matrix k n A) (ι : k ↪ n) :
    ∃ V : GL n A, ∀ (a : k) (j : n), j ∉ Set.range ι → (M * V.val) a j = 0 := by
  obtain ⟨U, -, hrows⟩ :=
    Mᵀ.exists_gl_mul_blockTriangular_and_eq_zero_off_range_of_preValuationRing ι (fun _ ↦ ())
  let V : GL n A := (GeneralLinearGroup.transposeMulEquiv n U).unop
  refine ⟨V, fun a j hj ↦ ?_⟩
  have hV : V.val = U.valᵀ := GeneralLinearGroup.coe_unop_transposeMulEquiv n U
  rw [← transpose_apply (M * V.val), Matrix.transpose_mul, hV, transpose_transpose]
  exact hrows j hj a

end PreValuationRing

section Product

variable {R I : Type*} [CommRing R] {S : I → Type*} [∀ i, CommRing (S i)]
variable {n k : Type*} [Fintype n] [DecidableEq n]

/-- The composite of `e` with evaluation at `i` reads off the coordinate `i` of `e x`. -/
private theorem comp_evalRingHom_apply (e : R ≃+* Π i, S i) (i : I) (x : R) :
    (Pi.evalRingHom S i).comp e.toRingHom x = e x i := by
  simp

/-- The block-triangular decomposition over pre-valuation rings also holds over any ring
presented as a product of such rings. -/
theorem exists_eq_submatrix_mul_blockTriangular_of_ringEquiv_pi [∀ i, PreValuationRing (S i)]
    [Fintype k] {α : Type*} [Preorder α] (e : R ≃+* Π i, S i)
    (y : Matrix n k R) (ι : k ↪ n) (wt : k → α) :
    ∃ (U : GL n R) (D : Matrix k k R),
      D.BlockTriangular wt ∧
      y = U.val.submatrix id ι * D ∧
      U⁻¹.val.submatrix ι id * y = D := by
  classical
  let f (i : I) := (Pi.evalRingHom S i).comp e.toRingHom
  choose U D htri hmul hinv using fun i : I ↦
    (y.map (f i)).exists_eq_submatrix_mul_blockTriangular_of_preValuationRing ι wt
  let E := GeneralLinearGroup.piEquivOfRingEquiv (n := n) e
  let B := (Matrix.piEquivOfEquiv e.toEquiv).symm D
  -- `f i` is evaluation of `e` at `i`, the form of the assembly lemmas
  have hf (i : I) : ⇑(f i) = fun x ↦ e x i := funext (comp_evalRingHom_apply e i)
  have hE (g : ∀ i, GL n (S i)) (i : I) : (E.symm g).val.map (f i) = (g i).val := by
    simpa only [hf, Function.comp_def, Pi.evalRingHom_apply] using
      Matrix.GeneralLinearGroup.map_piEquivOfRingEquiv_symm_val e g i
  have hB (i : I) : B.map (f i) = D i := by
    rw [hf]
    exact map_piEquivOfEquiv_symm e.toEquiv D i
  have hinj : Function.Injective fun x i ↦ f i x := by
    simpa only [hf] using e.injective
  refine ⟨E.symm U, B, ?_, ?_, ?_⟩
  · intro j l hjl
    refine hinj (funext fun i ↦ ?_)
    beta_reduce
    rw [map_zero, ← Matrix.map_apply (M := B) (f := f i), hB i]
    exact htri i hjl
  · refine ext_of_map_injective_family (fun i ↦ f i) hinj fun i ↦ ?_
    suffices h : y.map (f i) = ((E.symm U).val.submatrix id ι * B).map (f i) from h
    rw [Matrix.map_mul, ← submatrix_map, hE U i, hB i]
    exact hmul i
  · refine ext_of_map_injective_family (fun i ↦ f i) hinj fun i ↦ ?_
    suffices h : ((E.symm U)⁻¹.val.submatrix ι id * y).map (f i) = B.map (f i) from h
    rw [← map_inv, Matrix.map_mul, ← submatrix_map, hE U⁻¹ i, hB i]
    exact hinv i

/-- Over a ring presented as a product of pre-valuation rings, an invertible column operation
clears the columns of a matrix outside the range of the given embedding. -/
theorem exists_mul_gl_apply_eq_zero_off_range_of_ringEquiv_pi [∀ i, PreValuationRing (S i)]
    (e : R ≃+* Π i, S i) (M : Matrix k n R) (ι : k ↪ n) :
    ∃ V : GL n R, ∀ (a : k) (j : n), j ∉ Set.range ι → (M * V.val) a j = 0 := by
  classical
  let f (i : I) := (Pi.evalRingHom S i).comp e.toRingHom
  choose V hV using fun i : I ↦
    (M.map (f i)).exists_mul_gl_apply_eq_zero_off_range_of_preValuationRing ι
  let W := (GeneralLinearGroup.piEquivOfRingEquiv e).symm V
  -- `f i` is evaluation of `e` at `i`, the form of the assembly lemma
  have hf (i : I) : ⇑(f i) = fun x ↦ e x i := funext (comp_evalRingHom_apply e i)
  have hinj : Function.Injective fun x i ↦ f i x := by
    simpa only [hf] using e.injective
  refine ⟨W, fun a j hj ↦ hinj (funext fun i ↦ ?_)⟩
  have hW : W.val.map (f i) = (V i).val := by
    simpa only [hf, Function.comp_def, Pi.evalRingHom_apply] using
      Matrix.GeneralLinearGroup.map_piEquivOfRingEquiv_symm_val e V i
  have h : (M * W.val).map (f i) = M.map (f i) * (V i).val := by
    rw [Matrix.map_mul, hW]
  beta_reduce
  rw [map_zero, ← Matrix.map_apply (M := M * W.val) (f := f i), h]
  exact hV i a j hj

end Product

end Matrix
