/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.NeuralNetwork.Robustness.SlopeRestricted
import Mathlib.Data.Matrix.Block
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

/-!
# LipSDP for one hidden layer

Let `f x = W₂ *ᵥ σ (W₁ *ᵥ x + b₁) + b₂` be a network with one hidden layer, whose activation
`σ` acts coordinatewise and is slope-restricted in `[α, β]`. For `ρ : ℝ` and weights
`t : m → ℝ` on the hidden neurons, with `T = diagonal t`, the LipSDP matrix is the symmetric
block matrix

`M(ρ, t) = [[ρ • 1 + (2 * α * β) • W₁ᵀ T W₁, -(α + β) • W₁ᵀ T], [-(α + β) • T W₁, 2 • T - W₂ᵀ W₂]]`.

Its quadratic form at the block vector `(x, y)` is `ρ ‖x‖² - ‖W₂ y‖²` minus the left-hand side
of the incremental quadratic constraint of `TauCeti.SlopeRestricted.sum_nonneg` at the
pre-activation increment `W₁ x` and the activation increment `y`
(`TauCeti.lipSDPMatrix_dotProduct_mulVec`). If `M(ρ, t)` is positive semidefinite, then its hidden
block `2 • T - W₂ᵀ W₂` forces `t ≥ 0`, and the sum of the two nonnegative terms gives
`‖f x - f x'‖² ≤ ρ ‖x - x'‖²`, so `f` is `√ρ`-Lipschitz in `ℓ²`.

For `α = 0` and `β = 1`, as for the ReLU, and `ρ > 0`, the Schur complement of the positive
definite block `ρ • 1` turns the condition into one on an `m × m` matrix, independent of the
input dimension.

## Main declarations

* `TauCeti.lipSDPMatrix`: the LipSDP matrix `M(ρ, t)`.
* `TauCeti.lipSDPMatrix_def`, `TauCeti.toBlocks₁₁_lipSDPMatrix` and the other block lemmas,
  `TauCeti.lipSDPMatrix_isSymm`: the blocks of `M(ρ, t)`, which is symmetric.
* `TauCeti.nonneg_of_posSemidef_lipSDPMatrix`: the weights of a feasible point are nonnegative.
* `TauCeti.lipSDPMatrix_dotProduct_mulVec`: the quadratic form of `M(ρ, t)` at a block vector.
* `TauCeti.lipSDP_sound`: soundness, `‖f x - f x'‖² ≤ ρ ‖x - x'‖²` when `M(ρ, t)` is positive
  semidefinite.
* `TauCeti.lipSDP_lipschitzWith`: the network is then `√ρ`-Lipschitz between Euclidean spaces.
* `TauCeti.lipSDP_lipschitzWith_gap`: the per-pair form, a Lipschitz constant for the gap
  `x ↦ f x i - f x j` from the LipSDP matrix of the row `W₂ i - W₂ j`.
* `TauCeti.lipSDPMatrix_posSemidef_iff`: the Schur form for slopes in `[0, 1]` and `ρ > 0`.
* `TauCeti.lipSDPMatrix_prod_posSemidef`: for slopes in `[0, 1]`, the point
  `ρ = ‖W₁‖² ‖W₂‖²`, `t = fun _ ↦ ‖W₂‖²` of the product of the `ℓ²` operator norms is feasible.

## References

* M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas, *Efficient and accurate
  estimation of Lipschitz constants for deep neural networks*, NeurIPS 2019, arXiv:1906.04893,
  Theorem 1, eq. (10), p. 5. The source assumes `0 ≤ α < β` and `ρ > 0`; the soundness here
  holds for all real `α`, `β` and `ρ`, by the same quadratic-form identity. The Schur form, the
  feasibility of the product point and the per-pair form are proved here.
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
/-- The LipSDP matrix as a block matrix. -/
theorem lipSDPMatrix_def (W₁ : Matrix m n ℝ) (W₂ : Matrix o m ℝ) (α β ρ : ℝ) (t : m → ℝ) :
    lipSDPMatrix W₁ W₂ α β ρ t =
      fromBlocks (ρ • 1 + (2 * α * β) • (W₁ᵀ * diagonal t * W₁)) (-(α + β) • (W₁ᵀ * diagonal t))
        (-(α + β) • (diagonal t * W₁)) ((2 : ℝ) • diagonal t - W₂ᵀ * W₂) :=
  (rfl)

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
theorem lipSDPMatrix_isSymm : (lipSDPMatrix W₁ W₂ α β ρ t).IsSymm := by
  refine IsSymm.fromBlocks ?_ ?_ ?_
  · simp [IsSymm, transpose_add, transpose_smul, Matrix.mul_assoc]
  · simp [transpose_smul]
  · simp [IsSymm, transpose_sub, transpose_smul]

omit [Fintype n] in
/-- The weights of a positive semidefinite LipSDP matrix are nonnegative: the diagonal entry
`2 * t p - ∑ k, W₂ k p ^ 2` of its hidden block is nonnegative. -/
theorem nonneg_of_posSemidef_lipSDPMatrix (hM : (lipSDPMatrix W₁ W₂ α β ρ t).PosSemidef) :
    0 ≤ t := fun p ↦ by
  have h := hM.diag_nonneg (i := Sum.inr p)
  simp only [lipSDPMatrix, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply,
    diagonal_apply_eq, smul_eq_mul] at h
  have : 0 ≤ (W₂ᵀ * W₂) p p := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  simp only [Pi.zero_apply]
  linarith

/-- The quadratic form of the LipSDP matrix at the block vector `(x, y)` is
`ρ ‖x‖² - ‖W₂ y‖²` minus the incremental quadratic term
`∑ p, 2 * t p * (y p - α * u p) * (β * u p - y p)` at `u = W₁ *ᵥ x`. -/
theorem lipSDPMatrix_dotProduct_mulVec (x : n → ℝ) (y : m → ℝ) :
    Sum.elim x y ⬝ᵥ (lipSDPMatrix W₁ W₂ α β ρ t *ᵥ Sum.elim x y) =
      ρ * (x ⬝ᵥ x) - (W₂ *ᵥ y) ⬝ᵥ (W₂ *ᵥ y) -
        ∑ p, 2 * t p * (y p - α * (W₁ *ᵥ x) p) * (β * (W₁ *ᵥ x) p - y p) := by
  have h₁ : x ⬝ᵥ ((W₁ᵀ * diagonal t * W₁) *ᵥ x) =
      (W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ (W₁ *ᵥ x)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h₂ : x ⬝ᵥ ((W₁ᵀ * diagonal t) *ᵥ y) = (W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h₃ : y ⬝ᵥ ((diagonal t * W₁) *ᵥ x) = (W₁ *ᵥ x) ⬝ᵥ (diagonal t *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_comm]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have h₄ : y ⬝ᵥ ((W₂ᵀ * W₂) *ᵥ y) = (W₂ *ᵥ y) ⬝ᵥ (W₂ *ᵥ y) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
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
network `f x = W₂ *ᵥ σ (W₁ *ᵥ x + b₁) + b₂` satisfies `‖f x - f x'‖² ≤ ρ ‖x - x'‖²`. -/
theorem lipSDP_sound {σ : ℝ → ℝ} (hσ : SlopeRestricted α β σ)
    (hM : (lipSDPMatrix W₁ W₂ α β ρ t).PosSemidef) (b₁ : m → ℝ) (b₂ : o → ℝ) (x x' : n → ℝ) :
    ∑ p, ((W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) p -
        (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x' + b₁) q)) + b₂) p) ^ 2 ≤
      ρ * ∑ q, (x q - x' q) ^ 2 := by
  set u := W₁ *ᵥ x + b₁
  set u' := W₁ *ᵥ x' + b₁
  have hu : W₁ *ᵥ (x - x') = u - u' := by simp [u, u', mulVec_sub]
  have hq := hM.dotProduct_mulVec_nonneg (Sum.elim (x - x') fun q ↦ σ (u q) - σ (u' q))
  rw [star_trivial, lipSDPMatrix_dotProduct_mulVec, hu] at hq
  have hc := hσ.sum_nonneg (nonneg_of_posSemidef_lipSDPMatrix hM) u u'
  have hf : ∀ p, (W₂ *ᵥ (fun q ↦ σ (u q)) + b₂) p - (W₂ *ᵥ (fun q ↦ σ (u' q)) + b₂) p =
      (W₂ *ᵥ fun q ↦ σ (u q) - σ (u' q)) p := fun p ↦ by
    simp only [Pi.add_apply, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    ring
  have e₁ : ∀ v : o → ℝ, ∑ p, v p ^ 2 = v ⬝ᵥ v := fun v ↦ by simp [dotProduct, sq]
  have e₂ : ∑ q, (x q - x' q) ^ 2 = (x - x') ⬝ᵥ (x - x') := by simp [dotProduct, sq]
  simp only [hf]
  rw [e₁ (W₂ *ᵥ fun q ↦ σ (u q) - σ (u' q)), e₂]
  simp only [Pi.sub_apply] at hq
  linarith

/-- **LipSDP Lipschitz bound.** If `σ` is slope-restricted in `[α, β]` and `M(ρ, t)` is
positive semidefinite, then the network `x ↦ W₂ *ᵥ σ (W₁ *ᵥ x + b₁) + b₂` is `√ρ`-Lipschitz
between the Euclidean spaces on `n` and `o`. -/
theorem lipSDP_lipschitzWith {σ : ℝ → ℝ} (hσ : SlopeRestricted α β σ)
    (hM : (lipSDPMatrix W₁ W₂ α β ρ t).PosSemidef) (b₁ : m → ℝ) (b₂ : o → ℝ) :
    LipschitzWith (NNReal.sqrt ρ.toNNReal) fun x : EuclideanSpace ℝ n ↦
      WithLp.toLp 2 (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  have h := lipSDP_sound hσ hM b₁ b₂ x x'
  have h' : ∑ p, ((W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) p -
      (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x' + b₁) q)) + b₂) p) ^ 2 ≤
      max ρ 0 * ∑ q, (x q - x' q) ^ 2 :=
    h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Real.coe_sqrt, Real.coe_toNNReal',
    ← Real.sqrt_mul (le_max_right _ _)]
  refine Real.sqrt_le_sqrt ?_
  simpa [Real.dist_eq, sq_abs] using h'

omit [Fintype o] in
/-- **Per-pair LipSDP.** If `σ` is slope-restricted in `[α, β]` and the LipSDP matrix
`M(ρ, t)` of the single output row `W₂ i - W₂ j` is positive semidefinite, then the gap
`x ↦ f x i - f x j` of the network `f x = W₂ *ᵥ σ (W₁ *ᵥ x + b₁) + b₂` is `√ρ`-Lipschitz on the
Euclidean space on `n`. -/
theorem lipSDP_lipschitzWith_gap {σ : ℝ → ℝ} (hσ : SlopeRestricted α β σ)
    {i j : o} (hM : (lipSDPMatrix W₁ (replicateRow Unit (W₂ i - W₂ j)) α β ρ t).PosSemidef)
    (b₁ : m → ℝ) (b₂ : o → ℝ) :
    LipschitzWith (NNReal.sqrt ρ.toNNReal) fun x : EuclideanSpace ℝ n ↦
      (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) i -
        (W₂ *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) j := by
  have h := lipSDP_lipschitzWith hσ hM b₁ fun _ ↦ b₂ i - b₂ j
  have key : ∀ s : m → ℝ, (W₂ *ᵥ s + b₂) i - (W₂ *ᵥ s + b₂) j =
      ((replicateRow Unit (W₂ i - W₂ j)) *ᵥ s + fun _ ↦ b₂ i - b₂ j : Unit → ℝ) () := fun s ↦ by
    simp only [Pi.add_apply, mulVec, replicateRow_apply, dotProduct, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib]
    ring
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  rw [key, key]
  exact (PiLp.dist_apply_le _ _ ()).trans (h.dist_le_mul x x')

/-- **Schur form of LipSDP.** For slopes in `[0, 1]` and `ρ > 0`, the LipSDP matrix `M(ρ, t)` is
positive semidefinite if and only if the `m × m` matrix
`2 • T - W₂ᵀ W₂ - ρ⁻¹ • T W₁ W₁ᵀ T` is, where `T = diagonal t`. -/
theorem lipSDPMatrix_posSemidef_iff (W₁ : Matrix m n ℝ) (W₂ : Matrix o m ℝ) (hρ : 0 < ρ)
    (t : m → ℝ) :
    (lipSDPMatrix W₁ W₂ 0 1 ρ t).PosSemidef ↔
      ((2 : ℝ) • diagonal t - W₂ᵀ * W₂ -
        ρ⁻¹ • (diagonal t * W₁ * W₁ᵀ * diagonal t)).PosSemidef := by
  have hA : (ρ • (1 : Matrix n n ℝ)).PosDef := PosDef.one.smul hρ
  have hinv : ρ⁻¹ • (1 : Matrix n n ℝ) * ρ • 1 = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hρ.ne', Matrix.one_mul, one_smul]
  have hinv' : ρ • (1 : Matrix n n ℝ) * ρ⁻¹ • 1 = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hρ.ne', Matrix.one_mul, one_smul]
  let _ : Invertible (ρ • (1 : Matrix n n ℝ)) := ⟨ρ⁻¹ • 1, hinv, hinv'⟩
  have hM : lipSDPMatrix W₁ W₂ 0 1 ρ t =
      fromBlocks (ρ • 1) (-(W₁ᵀ * diagonal t)) (-(W₁ᵀ * diagonal t))ᴴ
        ((2 : ℝ) • diagonal t - W₂ᵀ * W₂) := by
    simp [lipSDPMatrix, conjTranspose_eq_transpose_of_trivial]
  rw [hM, PosDef.fromBlocks₁₁ _ _ hA, inv_eq_left_inv hinv]
  simp [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

section L2Operator

open scoped Matrix.Norms.L2Operator

/-- **LipSDP is never worse than the product bound.** For slopes in `[0, 1]`, the point
`ρ = ‖W₁‖² ‖W₂‖²`, `t = fun _ ↦ ‖W₂‖²` is feasible, where `‖·‖` is the `ℓ²` operator norm. -/
theorem lipSDPMatrix_prod_posSemidef (W₁ : Matrix m n ℝ) (W₂ : Matrix o m ℝ) :
    (lipSDPMatrix W₁ W₂ 0 1 (‖W₁‖ ^ 2 * ‖W₂‖ ^ 2) fun _ ↦ ‖W₂‖ ^ 2).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.2 lipSDPMatrix_isSymm) fun v ↦ ?_
  rw [star_trivial, ← Sum.elim_comp_inl_inr v, lipSDPMatrix_dotProduct_mulVec]
  set x := v ∘ Sum.inl
  set y := v ∘ Sum.inr
  set u := W₁ *ᵥ x
  have h₁ : ∑ p, (W₂ *ᵥ y) p ^ 2 ≤ ‖W₂‖ ^ 2 * ∑ p, y p ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using W₂.sum_norm_sq_mulVec_le y
  have h₂ : ∑ p, u p ^ 2 ≤ ‖W₁‖ ^ 2 * ∑ q, x q ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using W₁.sum_norm_sq_mulVec_le x
  have h₃ : 0 ≤ ∑ p, (u p - y p) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have e : ∑ p, 2 * ‖W₂‖ ^ 2 * (y p - 0 * u p) * (1 * u p - y p) =
      ‖W₂‖ ^ 2 * ∑ p, u p ^ 2 - ‖W₂‖ ^ 2 * ∑ p, (u p - y p) ^ 2 -
        ‖W₂‖ ^ 2 * ∑ p, y p ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [e]
  simp only [dotProduct, ← sq]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖W₂‖),
    mul_nonneg (sq_nonneg ‖W₂‖) h₃]

end L2Operator

/-! ### Examples -/

/-- For `W₂ = 0`, `ρ = 0` and `t = 0` the LipSDP matrix vanishes, so it is positive
semidefinite. -/
example : lipSDPMatrix W₁ (0 : Matrix o m ℝ) α β 0 0 = 0 := by
  simp [lipSDPMatrix]

/-- For the scalar ReLU network, `n = m = o = 1` with `W₁ = W₂ = 1`, the point `ρ = 1`, `t = 1`
is feasible: `M(1, 1) = [[1, -1], [-1, 1]]`, whose Schur matrix is `0`. -/
example : (lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1
    1).PosSemidef := by
  rw [lipSDPMatrix_posSemidef_iff _ _ one_pos]
  convert PosSemidef.zero (n := Fin 1) (R := ℝ) using 1
  simp [two_smul]

/-- For the scalar ReLU network, `n = m = o = 1` with `W₁ = W₂ = 1`, no `ρ < 1` is feasible:
the network is the ReLU itself, which is not `K`-Lipschitz for `K < 1`. -/
example {ρ : ℝ} {t : Fin 1 → ℝ}
    (hM : (lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ρ
      t).PosSemidef) : 1 ≤ ρ := by
  simpa using lipSDP_sound slopeRestricted_relu hM 0 0 1 0

/-- For the per-pair form of the network with `W₁ = [[1, 0], [1, 1]]` and the output row
`(1, -1)`, the point `ρ = 2`, `t = (2, 1)` is feasible: its Schur matrix is `diag(1, 0)`. -/
example : (lipSDPMatrix !![(1 : ℝ), 0; 1, 1] (replicateRow Unit ![(1 : ℝ), -1]) 0 1 2
    ![2, 1]).PosSemidef := by
  rw [lipSDPMatrix_posSemidef_iff _ _ two_pos]
  convert PosSemidef.diagonal (d := ![(1 : ℝ), 0]) ?_ using 1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply] <;> norm_num
  · intro i
    fin_cases i <;> simp

end TauCeti
