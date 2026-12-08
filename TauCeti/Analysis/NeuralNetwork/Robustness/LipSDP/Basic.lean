/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.NeuralNetwork.Robustness.SlopeRestricted
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# LipSDP for one hidden layer

Let `f x = W₂ *ᵥ σ (W₁ *ᵥ x + b₁) + b₂` be a network with one hidden layer, whose activation
`σ` acts coordinatewise and is slope-restricted in `[α, β]`. For `ρ : ℝ` and weights
`t : m → ℝ` on the hidden neurons, with `T = diagonal t`, the LipSDP matrix is the symmetric
block matrix

`M(ρ, t) = [[ρ • 1 + (2 * α * β) • W₁ᵀ T W₁, -(α + β) • W₁ᵀ T], [-(α + β) • T W₁, 2 • T - W₂ᵀ W₂]]`.

Below, `‖v‖₂` is the Euclidean norm `√(∑ i, v i ^ 2)` of a vector `v`, and `√ρ` is
`Real.sqrt ρ`, which is `0` for `ρ < 0`. For every block vector `(x, y)`, the quadratic form of
`M(ρ, t)` at `(x, y)` is `ρ ‖x‖₂² - ‖W₂ y‖₂²` minus the weighted incremental quadratic term
`∑ p, 2 * t p * (y p - α * u p) * (β * u p - y p)` at `u = W₁ x`
(`TauCeti.dotProduct_mulVec_lipSDPMatrix`). If `M(ρ, t)` is positive semidefinite, then its
hidden block `2 • T - W₂ᵀ W₂` forces `0 ≤ t`. Take `x` an input difference `x₁ - x₂` and `y`
the activation difference at the two inputs. Then `TauCeti.SlopeRestricted.sum_nonneg` makes the
weighted term nonnegative, and the quadratic form is nonnegative. Their sum gives
`‖f x₁ - f x₂‖₂² ≤ ρ ‖x₁ - x₂‖₂²`, so `f` is `√ρ`-Lipschitz in `ℓ²`.

For the matrix parameters `α = 0` and `ρ > 0`, the Schur complement of the positive definite
block `ρ • 1` reduces the positive semidefiniteness test from the `(n + m) × (n + m)` matrix
`M(ρ, t)` to an `m × m` matrix. The entries of this `m × m` matrix still depend on the input
weights, through `W₁ W₁ᵀ`. Each activation that is slope-restricted in `[0, β]`, such as the
ReLU for `β = 1`, can use these parameters.

## Main declarations

* `TauCeti.lipSDPMatrix`: the LipSDP matrix `M(ρ, t)`.
* `TauCeti.toBlocks₁₁_lipSDPMatrix` and the other block lemmas, `TauCeti.isSymm_lipSDPMatrix`:
  the blocks of `M(ρ, t)`, which is symmetric. The four block lemmas with
  `Matrix.fromBlocks_toBlocks` give the full block formula.
* `Matrix.PosSemidef.lipSDPMatrix_weights_nonneg`: the weights of a feasible point are
  nonnegative.
* `TauCeti.dotProduct_mulVec_lipSDPMatrix`: the quadratic form of `M(ρ, t)` at a block vector.
* `TauCeti.sum_sub_sq_le_of_posSemidef_lipSDPMatrix`: soundness,
  `‖f x - f x'‖₂² ≤ ρ ‖x - x'‖₂²` when `M(ρ, t)` is positive semidefinite.
* `TauCeti.lipschitzWith_of_posSemidef_lipSDPMatrix`: the network is then `√ρ`-Lipschitz
  between Euclidean spaces (with `√ρ = 0` for `ρ < 0`), by
  `TauCeti.lipschitzWith_of_sum_sub_sq_le`.
* `TauCeti.lipschitzWith_gap_of_posSemidef_lipSDPMatrix`: the per-pair form, a Lipschitz
  constant for the gap `x ↦ f x i - f x j` from the LipSDP matrix of the row `W₂ i - W₂ j`.
* `TauCeti.posSemidef_lipSDPMatrix_iff`: the Schur form for the matrix parameters `α = 0` and
  `ρ > 0`.
* `TauCeti.posSemidef_lipSDPMatrix_product_bound`: for the matrix parameters `α = 0` and
  `β`, the point `ρ = β ^ 2 * ‖W₁‖ ^ 2 * ‖W₂‖ ^ 2`, `t = fun _ ↦ ‖W₂‖ ^ 2` of the product of the
  `ℓ²` operator norms is feasible. Its per-layer inequality is
  `TauCeti.sum_two_mul_mul_mulVec_le`.

## References

* M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas, *Efficient and accurate
  estimation of Lipschitz constants for deep neural networks*, NeurIPS 2019, arXiv:1906.04893,
  Theorem 1, eq. (10), p. 5. The source assumes `0 ≤ α < β` and `ρ > 0`; the soundness here
  holds for all real `α`, `β` and `ρ`, by the same quadratic-form identity. The Schur form is a
  specialization of Mathlib's `Matrix.PosDef.fromBlocks₁₁`. The feasibility of the product point
  and the per-pair form are proved here.
-/

public section

open Matrix

namespace TauCeti

variable {m n o : Type*} [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n]

/-- The LipSDP matrix `M(ρ, t)` of the one-hidden-layer network
`x ↦ W₂ *ᵥ σ (W₁ *ᵥ x + b₁) + b₂` with an activation slope-restricted in `[α, β]`: with
`T = diagonal t`, it is the block matrix
`[[ρ • 1 + (2 * α * β) • W₁ᵀ T W₁, -(α + β) • W₁ᵀ T], [-(α + β) • T W₁, 2 • T - W₂ᵀ W₂]]`
on the input and hidden coordinates. -/
noncomputable def lipSDPMatrix (W₁ : Matrix m n ℝ) (W₂ : Matrix o m ℝ) (α β ρ : ℝ) (t : m → ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (ρ • 1 + (2 * α * β) • (W₁ᵀ * diagonal t * W₁)) (-(α + β) • (W₁ᵀ * diagonal t))
    (-(α + β) • (diagonal t * W₁)) ((2 : ℝ) • diagonal t - W₂ᵀ * W₂)

variable {W₁ : Matrix m n ℝ} {W₂ : Matrix o m ℝ} {α β ρ : ℝ} {t : m → ℝ}

omit [Fintype n] in
/-- The input block of the LipSDP matrix. -/
@[simp]
theorem toBlocks₁₁_lipSDPMatrix :
    (lipSDPMatrix W₁ W₂ α β ρ t).toBlocks₁₁ = ρ • 1 + (2 * α * β) • (W₁ᵀ * diagonal t * W₁) :=
  toBlocks_fromBlocks₁₁ ..

omit [Fintype n] in
/-- The upper off-diagonal block of the LipSDP matrix. -/
@[simp]
theorem toBlocks₁₂_lipSDPMatrix :
    (lipSDPMatrix W₁ W₂ α β ρ t).toBlocks₁₂ = -(α + β) • (W₁ᵀ * diagonal t) :=
  toBlocks_fromBlocks₁₂ ..

omit [Fintype n] in
/-- The lower off-diagonal block of the LipSDP matrix. -/
@[simp]
theorem toBlocks₂₁_lipSDPMatrix :
    (lipSDPMatrix W₁ W₂ α β ρ t).toBlocks₂₁ = -(α + β) • (diagonal t * W₁) :=
  toBlocks_fromBlocks₂₁ ..

omit [Fintype n] in
/-- The hidden block of the LipSDP matrix. -/
@[simp]
theorem toBlocks₂₂_lipSDPMatrix :
    (lipSDPMatrix W₁ W₂ α β ρ t).toBlocks₂₂ = (2 : ℝ) • diagonal t - W₂ᵀ * W₂ :=
  toBlocks_fromBlocks₂₂ ..

omit [Fintype n] in
/-- The LipSDP matrix is symmetric. -/
@[simp]
theorem isSymm_lipSDPMatrix : (lipSDPMatrix W₁ W₂ α β ρ t).IsSymm := by
  have h := isHermitian_iff_isSymm.1 (isHermitian_conjTranspose_mul_mul W₁ (isHermitian_diagonal t))
  rw [conjTranspose_eq_transpose_of_trivial] at h
  refine IsSymm.fromBlocks ((isSymm_one.smul ρ).add (h.smul _)) ?_
    (((isSymm_diagonal t).smul _).sub (isSymm_transpose_mul_self W₂))
  simp [transpose_smul]

omit [Fintype n] in
/-- The LipSDP matrix is its own transpose. -/
@[simp]
theorem transpose_lipSDPMatrix :
    (lipSDPMatrix W₁ W₂ α β ρ t)ᵀ = lipSDPMatrix W₁ W₂ α β ρ t :=
  isSymm_lipSDPMatrix.eq

omit [Fintype n] in
/-- For `W₂ = 0`, `ρ = 0` and `t = 0` the LipSDP matrix vanishes. -/
@[simp]
theorem lipSDPMatrix_zero_zero_zero (W₁ : Matrix m n ℝ) (α β : ℝ) :
    lipSDPMatrix W₁ (0 : Matrix o m ℝ) α β 0 0 = 0 := by
  simp [lipSDPMatrix]

omit [Fintype n] in
/-- The weights of a positive semidefinite LipSDP matrix are nonnegative: the diagonal entry
`2 * t p - ∑ k, W₂ k p ^ 2` of its hidden block is nonnegative. -/
theorem _root_.Matrix.PosSemidef.lipSDPMatrix_weights_nonneg
    (hM : (lipSDPMatrix W₁ W₂ α β ρ t).PosSemidef) : 0 ≤ t := fun p ↦ by
  have h := hM.diag_nonneg (i := Sum.inr p)
  simp only [lipSDPMatrix, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply,
    diagonal_apply_eq, smul_eq_mul] at h
  have : 0 ≤ (W₂ᵀ * W₂) p p := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W₂).diag_nonneg (i := p)
  simp only [Pi.zero_apply]
  linarith

/-- The quadratic form of the LipSDP matrix at the block vector `(x, y)` is
`ρ * (x ⬝ᵥ x) - (W₂ *ᵥ y) ⬝ᵥ (W₂ *ᵥ y)` minus the incremental quadratic term
`∑ p, 2 * t p * (y p - α * u p) * (β * u p - y p)` at `u = W₁ *ᵥ x`. -/
theorem dotProduct_mulVec_lipSDPMatrix (x : n → ℝ) (y : m → ℝ) :
    Sum.elim x y ⬝ᵥ (lipSDPMatrix W₁ W₂ α β ρ t *ᵥ Sum.elim x y) =
      ρ * (x ⬝ᵥ x) - (W₂ *ᵥ y) ⬝ᵥ (W₂ *ᵥ y) -
        ∑ p, 2 * t p * (y p - α * (W₁ *ᵥ x) p) * (β * (W₁ *ᵥ x) p - y p) := by
  have h₁ : x ⬝ᵥ ((W₁ᵀ * diagonal t * W₁) *ᵥ x) =
      (W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ (W₁ *ᵥ x)) :=
    dotProduct_transpose_mul_mul_mulVec (diagonal t) W₁ x
  have h₂ : x ⬝ᵥ ((W₁ᵀ * diagonal t) *ᵥ y) = (W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_transpose_mulVec W₁ x (diagonal t *ᵥ y), dotProduct_comm]
  have h₃ : y ⬝ᵥ ((diagonal t * W₁) *ᵥ x) = (W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ y) := by
    rw [← mulVec_mulVec, (isSymm_diagonal t).dotProduct_mulVec_comm]
  have h₄ : y ⬝ᵥ ((W₂ᵀ * W₂) *ᵥ y) = (W₂ *ᵥ y) ⬝ᵥ (W₂ *ᵥ y) := by
    simpa only [star_trivial, conjTranspose_eq_transpose_of_trivial] using
      star_dotProduct_conjTranspose_mul_mulVec W₂ y y
  have hT : ∑ p, 2 * t p * (y p - α * (W₁ *ᵥ x) p) * (β * (W₁ *ᵥ x) p - y p) =
      2 * (α + β) * ((W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ y)) - 2 * (y ⬝ᵥ (diagonal t *ᵥ y)) -
        2 * α * β * ((W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ (W₁ *ᵥ x))) := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp only [lipSDPMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, h₁, h₂, h₃, h₄, hT]
  ring

/-- **LipSDP soundness for one hidden layer.** If `σ` is slope-restricted in `[α, β]` and
the LipSDP matrix `M(ρ, t)` is positive semidefinite, then the
network `f x = W₂ *ᵥ σ (W₁ *ᵥ x + b₁) + b₂` satisfies `‖f x - f x'‖₂² ≤ ρ ‖x - x'‖₂²`, with
`‖·‖₂` the Euclidean norm. -/
theorem sum_sub_sq_le_of_posSemidef_lipSDPMatrix {σ : ℝ → ℝ} (hσ : SlopeRestricted α β σ)
    (hM : (lipSDPMatrix W₁ W₂ α β ρ t).PosSemidef) (b₁ : m → ℝ) (b₂ : o → ℝ) (x x' : n → ℝ) :
    ∑ p, ((W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) p -
        (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x' + b₁) q)) + b₂) p) ^ 2 ≤
      ρ * ∑ q, (x q - x' q) ^ 2 := by
  set u := W₁ *ᵥ x + b₁
  set u' := W₁ *ᵥ x' + b₁
  have hu : W₁ *ᵥ (x - x') = u - u' := by simp [u, u', mulVec_sub]
  have hq := hM.dotProduct_mulVec_nonneg
    (Sum.elim (x - x') ((fun q ↦ σ (u q)) - fun q ↦ σ (u' q)))
  rw [star_trivial, dotProduct_mulVec_lipSDPMatrix, hu] at hq
  have hc := hσ.sum_nonneg hM.lipSDPMatrix_weights_nonneg u u'
  have hv : (W₂ *ᵥ (fun q ↦ σ (u q)) + b₂) - (W₂ *ᵥ (fun q ↦ σ (u' q)) + b₂) =
      W₂ *ᵥ ((fun q ↦ σ (u q)) - fun q ↦ σ (u' q)) := by
    simp [mulVec_sub]
  have hf : ∀ p, (W₂ *ᵥ (fun q ↦ σ (u q)) + b₂) p - (W₂ *ᵥ (fun q ↦ σ (u' q)) + b₂) p =
      (W₂ *ᵥ ((fun q ↦ σ (u q)) - fun q ↦ σ (u' q))) p := fun p ↦ by
    simpa only [Pi.sub_apply] using congrFun hv p
  have e₁ : ∀ v : o → ℝ, ∑ p, v p ^ 2 = v ⬝ᵥ v := fun v ↦ by simp [dotProduct, sq]
  have e₂ : ∑ q, (x q - x' q) ^ 2 = (x - x') ⬝ᵥ (x - x') := by simp [dotProduct, sq]
  simp only [hf]
  rw [e₁, e₂]
  simp only [Pi.sub_apply] at hq hc ⊢
  linarith

omit [DecidableEq n] in
/-- A map `f` with `∑ p, (f x p - f x' p) ^ 2 ≤ ρ * ∑ q, (x q - x' q) ^ 2` for all `x` and `x'` is
`√ρ`-Lipschitz between the Euclidean spaces on `n` and `o`, with `√ρ = Real.sqrt ρ`, which is `0`
for `ρ < 0`. -/
theorem lipschitzWith_of_sum_sub_sq_le {f : (n → ℝ) → o → ℝ}
    (h : ∀ x x', ∑ p, (f x p - f x' p) ^ 2 ≤ ρ * ∑ q, (x q - x' q) ^ 2) :
    LipschitzWith (NNReal.sqrt ρ.toNNReal) fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (f x) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  have h' : ∑ p, (f x p - f x' p) ^ 2 ≤ max ρ 0 * ∑ q, (x q - x' q) ^ 2 :=
    (h x x').trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  simp only [EuclideanSpace.dist_eq]
  rw [Real.coe_sqrt, Real.coe_toNNReal', ← Real.sqrt_mul (le_max_right _ _)]
  refine Real.sqrt_le_sqrt ?_
  simpa only [PiLp.toLp_apply, Real.dist_eq, sq_abs] using h'

/-- **LipSDP Lipschitz bound.** If `σ` is slope-restricted in `[α, β]` and `M(ρ, t)` is
positive semidefinite, then the network `x ↦ W₂ *ᵥ σ (W₁ *ᵥ x + b₁) + b₂` is `√ρ`-Lipschitz
between the Euclidean spaces on `n` and `o`, with `√ρ = Real.sqrt ρ`, which is `0` for
`ρ < 0`. -/
theorem lipschitzWith_of_posSemidef_lipSDPMatrix {σ : ℝ → ℝ} (hσ : SlopeRestricted α β σ)
    (hM : (lipSDPMatrix W₁ W₂ α β ρ t).PosSemidef) (b₁ : m → ℝ) (b₂ : o → ℝ) :
    LipschitzWith (NNReal.sqrt ρ.toNNReal) fun x : EuclideanSpace ℝ n ↦
      WithLp.toLp 2 (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) :=
  lipschitzWith_of_sum_sub_sq_le (f := fun x ↦ W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂)
    (sum_sub_sq_le_of_posSemidef_lipSDPMatrix hσ hM b₁ b₂)

omit [Fintype o] in
/-- **Per-pair LipSDP.** If `σ` is slope-restricted in `[α, β]` and the LipSDP matrix
`M(ρ, t)` of the single output row `W₂ i - W₂ j` is positive semidefinite, then the gap
`x ↦ f x i - f x j` of the network `f x = W₂ *ᵥ σ (W₁ *ᵥ x + b₁) + b₂` is `√ρ`-Lipschitz on the
Euclidean space on `n`, with `√ρ = Real.sqrt ρ`, which is `0` for `ρ < 0`. -/
theorem lipschitzWith_gap_of_posSemidef_lipSDPMatrix {σ : ℝ → ℝ} (hσ : SlopeRestricted α β σ)
    {i j : o} (hM : (lipSDPMatrix W₁ (replicateRow Unit (W₂ i - W₂ j)) α β ρ t).PosSemidef)
    (b₁ : m → ℝ) (b₂ : o → ℝ) :
    LipschitzWith (NNReal.sqrt ρ.toNNReal) fun x : EuclideanSpace ℝ n ↦
      (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) i -
        (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) j := by
  have h := lipschitzWith_of_posSemidef_lipSDPMatrix hσ hM b₁ fun _ ↦ b₂ i - b₂ j
  have key : ∀ s : m → ℝ, (W₂ *ᵥ s + b₂) i - (W₂ *ᵥ s + b₂) j =
      ((replicateRow Unit (W₂ i - W₂ j)) *ᵥ s + fun _ ↦ b₂ i - b₂ j : Unit → ℝ) () := fun s ↦ by
    refine (congrFun (of_sub_mulVec_add_sub W₂ b₂ s i) j).symm.trans ?_
    simp only [Pi.add_apply, replicateRow_mulVec_eq_const, Function.const_apply, mulVec, of_apply]
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  simp only [key]
  simpa only [PiLp.toLp_apply] using
    (PiLp.dist_apply_le (WithLp.toLp 2 _) (WithLp.toLp 2 _) ()).trans (h.dist_le_mul x x')

/-- **Schur form of LipSDP.** For the matrix parameters `α = 0` and `ρ > 0`, the LipSDP matrix
`M(ρ, t)` is positive semidefinite if and only if the `m × m` matrix
`2 • T - W₂ᵀ W₂ - (β ^ 2 * ρ⁻¹) • T W₁ W₁ᵀ T` is, where `T = diagonal t`. This is Mathlib's
`Matrix.PosDef.fromBlocks₁₁` for the positive definite input block `ρ • 1`. -/
theorem posSemidef_lipSDPMatrix_iff (W₁ : Matrix m n ℝ) (W₂ : Matrix o m ℝ) (hρ : 0 < ρ)
    (t : m → ℝ) :
    (lipSDPMatrix W₁ W₂ 0 β ρ t).PosSemidef ↔
      ((2 : ℝ) • diagonal t - W₂ᵀ * W₂ -
        (β ^ 2 * ρ⁻¹) • (diagonal t * W₁ * W₁ᵀ * diagonal t)).PosSemidef := by
  have hA : (ρ • (1 : Matrix n n ℝ)).PosDef := PosDef.one.smul hρ
  have hinv : (ρ • (1 : Matrix n n ℝ))⁻¹ = ρ⁻¹ • 1 := by
    let _ := invertibleOfNonzero hρ.ne'
    rw [Matrix.inv_smul (A := (1 : Matrix n n ℝ)) ρ (by rw [det_one]; exact isUnit_one),
      invOf_eq_inv, inv_one]
  let _ := hA.isUnit.invertible
  have hM : lipSDPMatrix W₁ W₂ 0 β ρ t =
      fromBlocks (ρ • 1) (-β • (W₁ᵀ * diagonal t)) (-β • (W₁ᵀ * diagonal t))ᴴ
        ((2 : ℝ) • diagonal t - W₂ᵀ * W₂) := by
    simp [lipSDPMatrix, conjTranspose_eq_transpose_of_trivial, transpose_smul]
  rw [hM, PosDef.fromBlocks₁₁ _ _ hA, hinv]
  simp [conjTranspose_eq_transpose_of_trivial, transpose_smul, Matrix.mul_assoc, smul_smul, sq,
    mul_assoc, mul_comm ρ⁻¹ β]

section L2Operator

open scoped Matrix.Norms.L2Operator

omit [DecidableEq m] in
/-- One layer of the product point: for `c ≥ 0`, slopes in `[0, β]` and `u = W *ᵥ x`, the
incremental quadratic term `∑ a, 2 * c * (y a - 0 * u a) * (β * u a - y a)` is at most
`β ^ 2 * ‖W‖ ^ 2 * c * (x ⬝ᵥ x) - c * (y ⬝ᵥ y)`, where `‖W‖` is the `ℓ²` operator norm. -/
theorem sum_two_mul_mul_mulVec_le {c : ℝ} (hc : 0 ≤ c) (β : ℝ) (W : Matrix m n ℝ) (x : n → ℝ)
    (y : m → ℝ) :
    ∑ a, 2 * c * (y a - 0 * (W *ᵥ x) a) * (β * (W *ᵥ x) a - y a) ≤
      β ^ 2 * ‖W‖ ^ 2 * c * (x ⬝ᵥ x) - c * (y ⬝ᵥ y) := by
  have hu : ∑ a, (W *ᵥ x) a ^ 2 ≤ ‖W‖ ^ 2 * (x ⬝ᵥ x) := by
    simpa only [Real.norm_eq_abs, sq_abs, dotProduct, ← sq] using W.sum_norm_sq_mulVec_le x
  have h₁ := mul_le_mul_of_nonneg_left hu (mul_nonneg hc (sq_nonneg β))
  have h₂ := mul_nonneg hc
    (Finset.sum_nonneg (s := Finset.univ) fun a _ ↦ sq_nonneg (β * (W *ᵥ x) a - y a))
  have e : ∑ a, 2 * c * (y a - 0 * (W *ᵥ x) a) * (β * (W *ᵥ x) a - y a) =
      c * β ^ 2 * ∑ a, (W *ᵥ x) a ^ 2 - c * ∑ a, (β * (W *ᵥ x) a - y a) ^ 2 -
        c * (y ⬝ᵥ y) := by
    rw [dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [e]
  linarith [show c * β ^ 2 * (‖W‖ ^ 2 * (x ⬝ᵥ x)) = β ^ 2 * ‖W‖ ^ 2 * c * (x ⬝ᵥ x) by ring]

/-- **LipSDP is never worse than the product bound.** For the matrix parameters `α = 0` and
`β`, the point `ρ = β ^ 2 * ‖W₁‖ ^ 2 * ‖W₂‖ ^ 2`, `t = fun _ ↦ ‖W₂‖ ^ 2` is feasible, where `‖·‖`
is the `ℓ²` operator norm. -/
theorem posSemidef_lipSDPMatrix_product_bound (W₁ : Matrix m n ℝ) (W₂ : Matrix o m ℝ) (β : ℝ) :
    (lipSDPMatrix W₁ W₂ 0 β (β ^ 2 * ‖W₁‖ ^ 2 * ‖W₂‖ ^ 2) fun _ ↦ ‖W₂‖ ^ 2).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.2 isSymm_lipSDPMatrix) fun v ↦ ?_
  rw [star_trivial, ← Sum.elim_comp_inl_inr v, dotProduct_mulVec_lipSDPMatrix]
  have h₁ : (W₂ *ᵥ (v ∘ Sum.inr)) ⬝ᵥ (W₂ *ᵥ (v ∘ Sum.inr)) ≤
      ‖W₂‖ ^ 2 * ((v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr)) := by
    simpa only [Real.norm_eq_abs, sq_abs, dotProduct, ← sq] using
      W₂.sum_norm_sq_mulVec_le (v ∘ Sum.inr)
  have h₂ := sum_two_mul_mul_mulVec_le (sq_nonneg ‖W₂‖) β W₁ (v ∘ Sum.inl) (v ∘ Sum.inr)
  linarith

end L2Operator

/-! ### Examples -/

/-- For the scalar ReLU network, `n = m = o = 1` with `W₁ = W₂ = 1`, the point `ρ = 1`, `t = 1`
is feasible: `M(1, 1) = [[1, -1], [-1, 1]]`, whose Schur matrix is `0`. -/
example : (lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1
    1).PosSemidef := by
  rw [posSemidef_lipSDPMatrix_iff _ _ one_pos]
  simpa [two_smul] using PosSemidef.zero (n := Fin 1) (R := ℝ)

/-- For the scalar ReLU network, `n = m = o = 1` with `W₁ = W₂ = 1`, no `ρ < 1` is feasible:
the network is the ReLU itself, which is not `K`-Lipschitz for `K < 1`. -/
example {ρ : ℝ} {t : Fin 1 → ℝ}
    (hM : (lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ρ
      t).PosSemidef) : 1 ≤ ρ := by
  simpa using sum_sub_sq_le_of_posSemidef_lipSDPMatrix slopeRestricted_relu hM 0 0 1 0

/-- For the per-pair form of the network with `W₁ = [[1, 0], [1, 1]]` and the output row
`(1, -1)`, the point `ρ = 2`, `t = (2, 1)` is feasible: its Schur matrix is `diag(1, 0)`. -/
example : (lipSDPMatrix !![(1 : ℝ), 0; 1, 1] (replicateRow Unit ![(1 : ℝ), -1]) 0 1 2
    ![2, 1]).PosSemidef := by
  -- The output Gram term is the outer product of `(1, -1)` with itself, and the Schur
  -- correction is a product of explicit `2 × 2` matrices.
  rw [posSemidef_lipSDPMatrix_iff _ _ two_pos, transpose_replicateRow, ← vecMulVec_eq Unit,
    diagonal_vec2, eta_fin_two (!![(1 : ℝ), 0; 1, 1]ᵀ)]
  simp only [mul_fin_two]
  -- `convert` leaves the equality of two explicit `2 × 2` matrices, which `norm_num` checks.
  convert PosSemidef.diagonal (d := ![(1 : ℝ), 0]) (by simp [Pi.le_def, Fin.forall_fin_two])
    using 1
  rw [diagonal_vec2]
  norm_num [vecHead, vecTail, funext_iff, Fin.forall_fin_two]

end TauCeti
