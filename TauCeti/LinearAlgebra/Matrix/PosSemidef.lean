/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Positive-semidefinite matrix algebra

This file supplements Mathlib's `Matrix.PosSemidef` API for matrices indexed by arbitrary types.
It provides constant matrices, finite Schur products, Schur powers,
products of weights over unions and symmetric differences of finite sets, the quadratic-form
characterization, and conversion of quadratic forms to nonnegative reals.
It also gives block matrix-vector constraints over commutative star-ordered rings with a
proper star: a null vector of a diagonal block is a null vector of the block above or below it.
In particular, a zero lower-right diagonal block forces both off-diagonal blocks to vanish.
Over the same rings, `0 ≤ A ≤ B` forces every null vector of `B` to be a null vector of `A`.

The results apply in particular to positive-definite kernels, represented directly as matrices,
but do not depend on Tau Ceti's positive-definite-function theory.

The positive-weights inequality bounds the dot-product square of the weighted vector sum
by the sum of the weighted quadratic forms. Its real case is used in Friedrichs’
stability theorem (P. D. Lax,
*Hyperbolic Partial Differential Equations*, 2006, Theorem 8.1, p. 85), with the weights
`(2n)⁻¹ ± (μ/2) A`, which are positive semidefinite for symmetric `A` with
`n μ |⟪A ξ, ξ⟫| ≤ |ξ|²`.

## Main declarations

* `TauCeti.star_sum_mulVec_dotProduct_self_le`: the positive-weights inequality.
* `Matrix.IsSymm.posSemidef_smul_one_add`: `c + A` is positive semidefinite when the quadratic
  form of the real symmetric matrix `A` is bounded below by `-c |ξ|²`.
* `Matrix.IsSymm.posSemidef_inv_two_mul_smul_one_add_smul` and
  `Matrix.IsSymm.posSemidef_inv_two_mul_smul_one_sub_smul`: in particular, the CFL weights
  `(2n)⁻¹ ± (μ/2) A` are positive semidefinite.
* `Matrix.posSemidef_vecMulVec_self`: the outer product `vecMulVec a a` over a ring with trivial
  star.
* `TauCeti.posSemidef_const_one` and `TauCeti.posSemidef_const_of_nonneg`: constant matrices.
* `TauCeti.posSemidef_iff_finite_sum`: the quadratic-form characterization.
* `TauCeti.posSemidef_schur_finset_prod` and `Matrix.PosSemidef.hadamard_pow`: finite Schur
  products and Schur powers.
* `TauCeti.posSemidef_prod_union`: the matrix `(i, j) ↦ ∏_{a ∈ L i ∪ L j} w a` for weights in
  `[0, 1]`.
* `TauCeti.posSemidef_prod_symmDiff`: the matrix `(i, j) ↦ ∏_{a ∈ L i ∆ L j} w a` for weights in
  `[-1, 1]`.
* `Matrix.PosSemidef.toBlocks₁₁`, `Matrix.PosSemidef.toBlocks₂₂` and
  `Matrix.PosSemidef.overlapping_blocks`: positivity of principal blocks.
* `Matrix.PosSemidef.fromBlocks_zero_zero`: positivity of the block-diagonal matrix
  `fromBlocks A 0 0 D`.
* `Matrix.PosSemidef.toBlocks₁₂_mulVec_eq_zero` and
  `Matrix.PosSemidef.toBlocks₂₁_mulVec_eq_zero`: block null-vector constraints.
* `Matrix.PosSemidef.toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero` and
  `Matrix.PosSemidef.toBlocks₂₁_eq_zero_of_toBlocks₂₂_eq_zero`: zero off-diagonal blocks
  when the lower-right diagonal block is zero.
* `Matrix.PosSemidef.mulVec_eq_zero_of_posSemidef_sub`: null vectors of `B` are null vectors of
  `A` when `A` and `B - A` are positive semidefinite.

## References

* C. Berg, J. P. R. Christensen, P. Ressel, *Harmonic Analysis on Semigroups* (GTM 100, 1984),
  Chapter 3.
* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., 2003,
  Chapter 2 (partitioned covariance matrices and conditional Gaussian distributions).
-/

public section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace TauCeti

universe u v w

variable {α : Type v}

/-- The constant matrix with value `1` is positive semidefinite. -/
theorem posSemidef_const_one {R : Type u}
    [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R] :
    Matrix.PosSemidef (fun _ _ : α => (1 : R)) := by
  refine (congrArg PosSemidef ?_).mp (posSemidef_vecMulVec_star_self fun _ : α => (1 : R))
  ext
  simp [vecMulVec_apply]

/-- A nonnegative constant gives a positive-semidefinite constant matrix. -/
theorem posSemidef_const_of_nonneg {R : Type u}
    [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    {c : R} (hc : 0 ≤ c) : Matrix.PosSemidef (fun _ _ : α => c) := by
  have heq : (Matrix.diagonal (fun _ : Unit => c)).submatrix (fun _ : α => ())
      (fun _ : α => ()) = fun _ _ : α => c := by ext; simp
  rw [← heq]
  exact (Matrix.PosSemidef.diagonal (fun _ => hc)).submatrix _

/-- The quadratic-form characterization of an arbitrary-index positive-semidefinite matrix:
conjugate symmetry and nonnegativity on every finite family, allowing repeated indices. -/
theorem posSemidef_iff_finite_sum {R : Type u} [Ring R] [PartialOrder R] [StarRing R]
    {K : α → α → R} :
    Matrix.PosSemidef K ↔
      (∀ a b, star (K a b) = K b a) ∧
        ∀ {ι : Type*} [Fintype ι] (v : ι → α) (x : ι → R),
          0 ≤ ∑ i, ∑ j, star (x i) * K (v i) (v j) * x j := by
  refine ⟨fun hK => ⟨fun a b => ?_, ?_⟩, fun ⟨hsymm, hpos⟩ => ?_⟩
  · exact hK.isHermitian.apply b a
  · intro ι _ v x
    simpa only [dotProduct, Matrix.mulVec, Matrix.submatrix, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, mul_assoc] using (hK.submatrix v).dotProduct_mulVec_nonneg x
  refine (Matrix.posSemidef_iff_submatrix_finset (M := Matrix.of K)).mpr fun s => ?_
  -- Realize the finset in the universe quantified over by `hpos`.
  let e : ULift (Fin (Fintype.card s)) ≃ s :=
    Equiv.ulift.trans (Fintype.equivFin s).symm
  refine (Matrix.posSemidef_submatrix_equiv e).mp ?_
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y => ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply]
    exact hsymm (e j : α) (e i : α)
  · refine (hpos (ι := ULift (Fin (Fintype.card s)))
      (fun i => (e i : α)) y).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact mul_assoc _ _ _

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Finite pointwise Schur products of positive-semidefinite matrices are positive semidefinite. -/
theorem posSemidef_schur_finset_prod {ι : Type w} {s : Finset ι}
    {K : ι → α → α → 𝕜} (hK : ∀ i ∈ s, Matrix.PosSemidef (K i)) :
    Matrix.PosSemidef (fun a b => ∏ i ∈ s, K i a b) := by
  have heq : (∏ i ∈ s, K i) = fun a b => ∏ i ∈ s, K i a b := by ext; simp
  rw [← heq]
  exact Finset.prod_induction K Matrix.PosSemidef
    (fun _ _ hA hB => hA.hadamard hB) posSemidef_const_one hK

/-- For weights `w` in `[0, 1]` and finite sets `L i`, the matrix
`(i, j) ↦ ∏_{a ∈ L i ∪ L j} w a` is positive semidefinite. -/
theorem posSemidef_prod_union {ι : Type w} [DecidableEq α] (L : ι → Finset α)
    {w : α → ℝ} (hw₀ : ∀ a, 0 ≤ w a) (hw₁ : ∀ a, w a ≤ 1) :
    Matrix.PosSemidef (fun i j => ∏ a ∈ L i ∪ L j, w a) := by
  -- The indicator of `a ∉ L i`.
  let χ : α → ι → ℝ := fun a i => if a ∈ L i then 0 else 1
  have hfactor (a : α) :
      Matrix.PosSemidef (fun i j => w a + star (√(1 - w a) * χ a i) * (√(1 - w a) * χ a j)) := by
    have heq : (Matrix.of fun _ _ : ι => w a) +
        vecMulVec (star fun i => √(1 - w a) * χ a i) (fun i => √(1 - w a) * χ a i) =
        Matrix.of fun i j => w a + star (√(1 - w a) * χ a i) * (√(1 - w a) * χ a j) := by
      ext i j
      simp [vecMulVec_apply]
    exact (congrArg PosSemidef heq).mp ((posSemidef_const_of_nonneg (hw₀ a)).add
      (posSemidef_vecMulVec_star_self fun i => √(1 - w a) * χ a i))
  have hterm (i j : ι) (a : α) :
      (w a + star (√(1 - w a) * χ a i) * (√(1 - w a) * χ a j)) =
        if a ∈ L i ∪ L j then w a else 1 := by
    have hsq : √(1 - w a) * √(1 - w a) = 1 - w a := Real.mul_self_sqrt (sub_nonneg.2 (hw₁ a))
    by_cases hi : a ∈ L i <;> by_cases hj : a ∈ L j <;> simp [χ, hi, hj, hsq]
  refine (Matrix.posSemidef_iff_submatrix_finset
    (M := Matrix.of fun i j => ∏ a ∈ L i ∪ L j, w a)).mpr fun t => ?_
  let s : Finset α := t.biUnion L
  have hs (i : t) : L i ⊆ s := fun a ha => Finset.mem_biUnion.mpr ⟨i, i.property, ha⟩
  have heq : ((Matrix.of fun i j => ∏ a ∈ L i ∪ L j, w a).submatrix (↑) (↑) : Matrix t t ℝ) =
      (fun i j : t => ∏ a ∈ s,
        (w a + star (√(1 - w a) * χ a i) * (√(1 - w a) * χ a j))) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    simp_rw [hterm]
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr (Finset.union_subset (hs i) (hs j))]
  rw [heq]
  exact posSemidef_schur_finset_prod fun a _ => (hfactor a).submatrix Subtype.val

/-- For real weights `w` in `[-1, 1]` and finite sets `L i`, the matrix
`(i, j) ↦ ∏_{a ∈ L i ∆ L j} w a` is positive semidefinite. For constant weight `w ≡ r` this is
the kernel `r ^ #(L i ∆ L j)` of the symmetric-difference metric. -/
theorem posSemidef_prod_symmDiff {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq α] (L : ι → Finset α)
    {w : α → ℝ} (hw : ∀ a, |w a| ≤ 1) :
    Matrix.PosSemidef (fun i j => ((∏ a ∈ symmDiff (L i) (L j), w a : ℝ) : 𝕜)) := by
  -- The sign of `i` at `a`, recording whether `a ∈ L i`.
  let σ : α → ι → ℝ := fun a i => if a ∈ L i then 1 else -1
  -- The factor at `a` is `1` when `a` lies in both or neither of `L i`, `L j`, and `w a` otherwise.
  have hfactor (a : α) : Matrix.PosSemidef (fun i j =>
      (((1 + w a) / 2 : ℝ) : 𝕜) + star ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜) *
        ((√((1 - w a) / 2) * σ a j : ℝ) : 𝕜)) := by
    have hc : (0 : 𝕜) ≤ ((1 + w a) / 2 : ℝ) :=
      RCLike.ofReal_nonneg.2 (by linarith [(abs_le.1 (hw a)).1])
    have heq : (Matrix.of fun _ _ : ι => (((1 + w a) / 2 : ℝ) : 𝕜)) +
        vecMulVec (star fun i => ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜))
          (fun i => ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜)) =
        Matrix.of fun i j => (((1 + w a) / 2 : ℝ) : 𝕜) +
          star ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜) *
            ((√((1 - w a) / 2) * σ a j : ℝ) : 𝕜) := by
      ext i j
      simp [vecMulVec_apply]
    exact (congrArg PosSemidef heq).mp ((posSemidef_const_of_nonneg hc).add
      (posSemidef_vecMulVec_star_self fun i => ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜)))
  have hterm (i j : ι) (a : α) :
      (((1 + w a) / 2 : ℝ) : 𝕜) + star ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜) *
        ((√((1 - w a) / 2) * σ a j : ℝ) : 𝕜) =
        ((if a ∈ symmDiff (L i) (L j) then w a else 1 : ℝ) : 𝕜) := by
    have hsq : √((1 - w a) / 2) * √((1 - w a) / 2) = (1 - w a) / 2 :=
      Real.mul_self_sqrt (by linarith [(abs_le.1 (hw a)).2])
    rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
    congr 1
    generalize √((1 - w a) / 2) = s at hsq
    by_cases hi : a ∈ L i <;> by_cases hj : a ∈ L j <;>
      simp only [σ, hi, hj, Finset.mem_symmDiff, ↓reduceIte] <;> grind
  refine (Matrix.posSemidef_iff_submatrix_finset
    (M := Matrix.of fun i j => ((∏ a ∈ symmDiff (L i) (L j), w a : ℝ) : 𝕜))).mpr fun t => ?_
  let s : Finset α := t.biUnion L
  have hs (i : t) : L i ⊆ s := fun a ha => Finset.mem_biUnion.mpr ⟨i, i.property, ha⟩
  have heq : ((Matrix.of fun i j => ((∏ a ∈ symmDiff (L i) (L j), w a : ℝ) : 𝕜)).submatrix
      (↑) (↑) : Matrix t t 𝕜) =
      (fun i j : t => ∏ a ∈ s, ((((1 + w a) / 2 : ℝ) : 𝕜) +
        star ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜) * ((√((1 - w a) / 2) * σ a j : ℝ) : 𝕜))) := by
    ext i j
    simp_rw [Matrix.submatrix_apply, Matrix.of_apply, hterm, ← RCLike.ofReal_prod]
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr
      ((symmDiff_le_sup (a := L i) (b := L j)).trans (Finset.union_subset (hs i) (hs j)))]
  rw [heq]
  exact posSemidef_schur_finset_prod fun a _ => (hfactor a).submatrix Subtype.val

end TauCeti

/-- Over a ring with trivial star, such as `ℝ`, the outer product `vecMulVec a a` is positive
semidefinite. This is `Matrix.posSemidef_vecMulVec_self_star` without the `star`. -/
theorem Matrix.posSemidef_vecMulVec_self {n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [TrivialStar R] (a : n → R) : (vecMulVec a a).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star a

/-- Schur powers of a positive-semidefinite matrix are positive semidefinite. -/
theorem Matrix.PosSemidef.hadamard_pow {α 𝕜 : Type*} [RCLike 𝕜] {K : α → α → 𝕜}
    (hK : Matrix.PosSemidef K) (n : ℕ) :
    Matrix.PosSemidef (fun a b => K a b ^ n) := by
  induction n with
  | zero =>
      simpa using TauCeti.posSemidef_const_one (R := 𝕜) (α := α)
  | succ n ih =>
      have heq : (Matrix.of fun a b => K a b ^ n) ⊙ Matrix.of K = (fun a b => K a b ^ (n + 1)) := by
        ext
        rw [Matrix.hadamard_apply, Matrix.of_apply, Matrix.of_apply, pow_succ]
      exact heq ▸ ih.hadamard hK

namespace Matrix.PosSemidef

section PrincipalBlocks

variable {R m n p : Type*} [Ring R] [PartialOrder R] [StarRing R]

/-- The upper-left principal block of a positive-semidefinite matrix is positive semidefinite. -/
theorem toBlocks₁₁ {M : Matrix (m ⊕ n) (m ⊕ n) R} (h : M.PosSemidef) :
    M.toBlocks₁₁.PosSemidef := by
  simpa only [toBlocks₁₁_eq_submatrix] using h.submatrix Sum.inl

/-- The lower-right principal block of a positive-semidefinite matrix is positive semidefinite. -/
theorem toBlocks₂₂ {M : Matrix (m ⊕ n) (m ⊕ n) R} (h : M.PosSemidef) :
    M.toBlocks₂₂.PosSemidef := by
  simpa only [toBlocks₂₂_eq_submatrix] using h.submatrix Sum.inr

/-- Restricting a positive-semidefinite three-block matrix to the first and second blocks,
or to the first and third blocks, gives two positive-semidefinite matrices. -/
theorem overlapping_blocks
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix m p R}
    {D : Matrix n n R} {E : Matrix n p R} {F : Matrix p p R}
    (h : (fromBlocks A (fromCols B C) (fromCols B C)ᴴ
      (fromBlocks D E Eᴴ F)).PosSemidef) :
    (fromBlocks A B Bᴴ D).PosSemidef ∧ (fromBlocks A C Cᴴ F).PosSemidef := by
  constructor
  · convert h.submatrix (Sum.map id Sum.inl) using 1
    ext i j
    cases i <;> cases j <;> simp [submatrix_apply, conjTranspose_apply]
  · convert h.submatrix (Sum.map id Sum.inr) using 1
    ext i j
    cases i <;> cases j <;> simp [submatrix_apply, conjTranspose_apply]

/-- The block-diagonal matrix `fromBlocks A 0 0 D` of two positive-semidefinite matrices is
positive semidefinite. -/
theorem fromBlocks_zero_zero [Finite m] [Finite n] [AddLeftMono R] {A : Matrix m m R}
    {D : Matrix n n R} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A 0 0 D).PosSemidef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine of_dotProduct_mulVec_nonneg
    (hA.isHermitian.fromBlocks (by simp) hD.isHermitian) fun x ↦ ?_
  rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, Function.star_sumElim,
    sumElim_dotProduct_sumElim]
  simpa only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr] using
    add_nonneg (hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

end PrincipalBlocks

variable {α 𝕜 : Type*} [RCLike 𝕜]

/-- Half the real quadratic form of a positive-semidefinite matrix is unchanged by conversion
to a nonnegative real and back. -/
theorem coe_toNNReal_re_dotProduct_div_two [Fintype α] {A : Matrix α α 𝕜}
    (hA : A.PosSemidef) (x : α → 𝕜) :
    ((RCLike.re (star x ⬝ᵥ A *ᵥ x) / 2).toNNReal : ℝ) =
      RCLike.re (star x ⬝ᵥ A *ᵥ x) / 2 :=
  Real.coe_toNNReal _ (div_nonneg (hA.re_dotProduct_nonneg x) (by norm_num))

/-- Half a positive-semidefinite quadratic form vanishes as a nonnegative real exactly when
its real part vanishes. -/
theorem toNNReal_re_dotProduct_div_two_eq_zero_iff [Fintype α] {A : Matrix α α 𝕜}
    (hA : A.PosSemidef) (x : α → 𝕜) :
    (RCLike.re (star x ⬝ᵥ A *ᵥ x) / 2).toNNReal = 0 ↔
      RCLike.re (star x ⬝ᵥ A *ᵥ x) = 0 := by
  rw [← NNReal.coe_eq_zero, hA.coe_toNNReal_re_dotProduct_div_two]
  simp

variable {R ι κ : Type*} [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [IsProperStar R] {S : Matrix (ι ⊕ κ) (ι ⊕ κ) R}

/-- A null vector of the lower-right block of a positive-semidefinite matrix is also
a null vector of its upper-right block, when the upper index type is finite. -/
private theorem toBlocks₁₂_mulVec_eq_zero_of_finite [Finite ι] [Fintype κ] (hS : S.PosSemidef)
    {x : κ → R} (hx : S.toBlocks₂₂ *ᵥ x = 0) : S.toBlocks₁₂ *ᵥ x = 0 := by
  let := Fintype.ofFinite ι
  -- Extend the null vector by zero in the other block. Its quadratic form vanishes.
  have hq : star (Sum.elim 0 x) ⬝ᵥ S *ᵥ Sum.elim 0 x = 0 := by
    rw [← fromBlocks_toBlocks S, fromBlocks_mulVec, dotProduct_block]
    simp [Function.star_sumElim, hx]
  have hz := hS.dotProduct_mulVec_zero_iff.mp hq
  rw [← fromBlocks_toBlocks S, fromBlocks_mulVec] at hz
  simpa using congrArg (fun v => v ∘ Sum.inl) hz

/-- A null vector of the lower-right block of a positive-semidefinite matrix is also
a null vector of its upper-right block. -/
theorem toBlocks₁₂_mulVec_eq_zero [Fintype κ] (hS : S.PosSemidef)
    {x : κ → R} (hx : S.toBlocks₂₂ *ᵥ x = 0) : S.toBlocks₁₂ *ᵥ x = 0 := by
  ext i
  -- Restrict to the single row `i` of the upper block.
  have h := (hS.submatrix (Sum.map (fun _ : Unit => i) id)).toBlocks₁₂_mulVec_eq_zero_of_finite
    (x := x) hx
  simpa [mulVec, dotProduct, toBlocks₁₂] using congrFun h ()

/-- A zero lower-right block of a positive-semidefinite matrix forces the upper-right
block to vanish. -/
theorem toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero
    (hS : S.PosSemidef) (h22 : S.toBlocks₂₂ = 0) : S.toBlocks₁₂ = 0 := by
  ext i k
  -- Restrict to the single row `i` and the single column `k`.
  have h22' : (S.submatrix (Sum.map (fun _ : Unit => i) fun _ : Unit => k)
      (Sum.map (fun _ : Unit => i) fun _ : Unit => k)).toBlocks₂₂ = 0 := by
    ext _ _
    exact congrFun₂ h22 k k
  have h := (hS.submatrix (Sum.map (fun _ : Unit => i) fun _ : Unit => k)).toBlocks₁₂_mulVec_eq_zero
    (x := fun _ => 1) (by rw [h22', zero_mulVec])
  simpa [mulVec, dotProduct, toBlocks₁₂] using congrFun h ()

/-- A zero lower-right block of a positive-semidefinite matrix also forces the lower-left
block to vanish, by Hermitian symmetry. -/
theorem toBlocks₂₁_eq_zero_of_toBlocks₂₂_eq_zero
    (hS : S.PosSemidef) (h22 : S.toBlocks₂₂ = 0) : S.toBlocks₂₁ = 0 := by
  have hB : S.toBlocks₁₂ᴴ = S.toBlocks₂₁ := by
    ext i j
    exact hS.isHermitian.apply _ _
  rw [← hB, hS.toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero h22, conjTranspose_zero]

/-- A null vector of the upper-left block of a positive-semidefinite matrix is also
a null vector of its lower-left block. -/
theorem toBlocks₂₁_mulVec_eq_zero [Fintype ι] (hS : S.PosSemidef)
    {x : ι → R} (hx : S.toBlocks₁₁ *ᵥ x = 0) : S.toBlocks₂₁ *ᵥ x = 0 := by
  have h := (hS.submatrix Sum.swap).toBlocks₁₂_mulVec_eq_zero (x := x)
  rw [← fromBlocks_toBlocks S, fromBlocks_submatrix_sum_swap_sum_swap,
    toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₁₂] at h
  exact h hx

/-- If `A` and `B - A` are positive semidefinite, that is `0 ≤ A ≤ B` in the Loewner order, then
every null vector of `B` is a null vector of `A`. -/
theorem mulVec_eq_zero_of_posSemidef_sub [Fintype ι] {A B : Matrix ι ι R} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) {x : ι → R} (hx : B *ᵥ x = 0) : A *ᵥ x = 0 := by
  have h := hBA.dotProduct_mulVec_nonneg x
  rw [sub_mulVec, dotProduct_sub, hx, dotProduct_zero, zero_sub, neg_nonneg] at h
  exact hA.dotProduct_mulVec_zero_iff.1 (le_antisymm h (hA.dotProduct_mulVec_nonneg x))

end Matrix.PosSemidef

namespace TauCeti

/-- The Hermitian square of a finite sum with positive semidefinite matrix weights
summing to the identity is at most the sum of the weighted quadratic forms. -/
theorem star_sum_mulVec_dotProduct_self_le {I d R : Type*} [Fintype d] [DecidableEq d]
    [Ring R] [PartialOrder R] [AddLeftMono R] [StarRing R]
    (s : Finset I) (W : I → Matrix d d R) (hW : ∀ i ∈ s, (W i).PosSemidef)
    (hsum : ∑ i ∈ s, W i = 1) (v : I → d → R) :
    star (∑ i ∈ s, W i *ᵥ v i) ⬝ᵥ (∑ i ∈ s, W i *ᵥ v i) ≤
      ∑ i ∈ s, star (v i) ⬝ᵥ (W i *ᵥ v i) := by
  let m := ∑ i ∈ s, W i *ᵥ v i
  have hmean : ∑ i ∈ s, star m ⬝ᵥ (W i *ᵥ v i) = star m ⬝ᵥ m :=
    (dotProduct_sum _ _ _).symm
  have hmean' : ∑ i ∈ s, star (v i) ⬝ᵥ (W i *ᵥ m) = star m ⬝ᵥ m := by
    calc
      _ = star (∑ i ∈ s, star m ⬝ᵥ (W i *ᵥ v i)) := by
        rw [star_sum]
        exact Finset.sum_congr rfl fun i hi ↦
          ((hW i hi).isHermitian.star_dotProduct_mulVec_comm m (v i)).symm
      _ = _ := by
        rw [hmean]
        simpa only [one_mulVec] using
          (isHermitian_one (n := d) (α := R)).star_dotProduct_mulVec_comm m m
  have hmass : ∑ i ∈ s, star m ⬝ᵥ (W i *ᵥ m) = star m ⬝ᵥ m := by
    rw [← dotProduct_sum, ← sum_mulVec, hsum, one_mulVec]
  have hnonneg : 0 ≤ ∑ i ∈ s, star (v i - m) ⬝ᵥ (W i *ᵥ (v i - m)) :=
    Finset.sum_nonneg fun i hi ↦ (hW i hi).dotProduct_mulVec_nonneg (v i - m)
  rw [show (∑ i ∈ s, star (v i - m) ⬝ᵥ (W i *ᵥ (v i - m))) =
      (∑ i ∈ s, star (v i) ⬝ᵥ (W i *ᵥ v i)) - star m ⬝ᵥ m by
    simp only [star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib,
      hmean, hmean', hmass, sub_self, sub_zero]] at hnonneg
  exact sub_nonneg.mp hnonneg

end TauCeti

namespace Matrix.IsSymm

/-- If the quadratic form of a real symmetric matrix `A` is bounded below by `-c |ξ|²`, then
`c + A` is positive semidefinite. -/
theorem posSemidef_smul_one_add {d : Type*} [Fintype d] [DecidableEq d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) {c : ℝ} (h : ∀ ξ : d → ℝ, -(ξ ⬝ᵥ (A *ᵥ ξ)) ≤ c * (ξ ⬝ᵥ ξ)) :
    (c • (1 : Matrix d d ℝ) + A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ((isSymm_one.smul _).add hA)) fun ξ ↦ ?_
  simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  linarith [h ξ]

/-- **The CFL weights are positive semidefinite.** If `A` is symmetric, `0 ≤ μ`, `n ≠ 0` and
`n μ |⟪A ξ, ξ⟫| ≤ |ξ|²` for all `ξ`, then `(2n)⁻¹ + (μ/2) A` is positive semidefinite. See
`Matrix.IsSymm.posSemidef_inv_two_mul_smul_one_sub_smul` for `(2n)⁻¹ − (μ/2) A`. -/
theorem posSemidef_inv_two_mul_smul_one_add_smul {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (hn : n ≠ 0)
    (hcfl : ∀ ξ : d → ℝ, n * μ * |ξ ⬝ᵥ (A *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ) :
    ((2 * n : ℝ)⁻¹ • (1 : Matrix d d ℝ) + (μ / 2) • A).PosSemidef := by
  refine (hA.smul (μ / 2)).posSemidef_smul_one_add fun ξ ↦ ?_
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← sub_nonneg]
  have hq := mul_le_mul_of_nonneg_left (neg_abs_le (ξ ⬝ᵥ (A *ᵥ ξ)))
    (mul_nonneg hnpos.le hμ)
  have hsum : 0 ≤ ξ ⬝ᵥ ξ + n * μ * (ξ ⬝ᵥ (A *ᵥ ξ)) := by nlinarith [hcfl ξ]
  have key : (2 * n : ℝ)⁻¹ * (ξ ⬝ᵥ ξ) - -(μ / 2 * (ξ ⬝ᵥ (A *ᵥ ξ))) =
      (2 * n : ℝ)⁻¹ * (ξ ⬝ᵥ ξ + n * μ * (ξ ⬝ᵥ (A *ᵥ ξ))) := by
    field_simp
    ring
  rw [key]
  exact mul_nonneg (by positivity) hsum

/-- **The CFL weights are positive semidefinite**, the `−` sign: if `A` is symmetric, `0 ≤ μ`,
`n ≠ 0` and `n μ |⟪A ξ, ξ⟫| ≤ |ξ|²` for all `ξ`, then `(2n)⁻¹ − (μ/2) A` is positive
semidefinite. -/
theorem posSemidef_inv_two_mul_smul_one_sub_smul {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.IsSymm) {n : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (hn : n ≠ 0)
    (hcfl : ∀ ξ : d → ℝ, n * μ * |ξ ⬝ᵥ (A *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ) :
    ((2 * n : ℝ)⁻¹ • (1 : Matrix d d ℝ) - (μ / 2) • A).PosSemidef := by
  simpa only [smul_neg, ← sub_eq_add_neg] using
    hA.neg.posSemidef_inv_two_mul_smul_one_add_smul hμ hn fun ξ ↦ by
      simpa only [neg_mulVec, dotProduct_neg, abs_neg] using hcfl ξ

end Matrix.IsSymm
