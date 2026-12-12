/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.NeuralNetwork.Robustness.LipSDP.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.InnerProductSpace.Euclidean.Lipschitz
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# LipSDP for multilayer perceptrons

Let `A : MLPSpec ℝ (L + 1)` be a multilayer perceptron with `L` hidden layers, whose hidden
activations are slope-restricted in `[α, β]`, and let `W` be its weight matrices, `W i` mapping
layer `i` to layer `i + 1`. The LipSDP certificate of Fazlyab et al. for `A` lives on the
coordinates `A.StackedIndex` of the layers `0, …, L`, the input and the hidden layers: a vector
`z` on them stacks one increment on each of these layers. With `E₀` and `E_L` the projections onto
the input layer and the last hidden layer (`MLPSpec.layerProj`), `P z` the stacked hidden
pre-activations `(W 0 z₀, …, W (L - 1) z_{L-1})` (`MLPSpec.preactMatrix`), `Q z` the stacked
hidden blocks `(z₁, …, z_L)` (`MLPSpec.postactMatrix`), and `T = diagonal t` for multipliers
`t : A.HiddenIndex → ℝ` on the hidden neurons, the LipSDP matrix is

`ρ • E₀ᵀ E₀ - (W_L E_L)ᵀ (W_L E_L) + 2 • [P; Q]ᵀ [[(α * β) • T, -((α + β) / 2) • T],
[-((α + β) / 2) • T, T]] [P; Q]`,

with `W_L = W (Fin.last L)` the output weight matrix. Its quadratic form at `z` is
`ρ ‖z₀‖₂² - ‖W_L z_L‖₂²` minus the weighted incremental quadratic term
`∑ h, 2 * t h * (y h - α * u h) * (β * u h - y h)` at `u = P z` and `y = Q z`. Taking for `z` the
increments of the prefixes of `A.realize θ` at two inputs, the slope restriction makes each term
of the weighted sum nonnegative when `t ≥ 0`, and a positive semidefinite LipSDP matrix forces
`t ≥ 0`. So a positive semidefinite LipSDP matrix gives
`‖A.realize θ x - A.realize θ x'‖₂² ≤ ρ ‖x - x'‖₂²`, and `A.realize θ` is `√ρ`-Lipschitz in `ℓ²`.
For one hidden layer, `A : MLPSpec ℝ 2`, the condition is that of
`TauCeti.lipSDPMatrix`.

For slopes in `[0, β]`, `(β ^ 2) ^ L` times the product of the squared `ℓ²` operator norms of the
weight matrices is always a feasible `ρ`. The multipliers `t` of this point telescope layer by
layer, by `2 ‖y‖² - 2 β y ⬝ᵥ W x ≥ ‖y‖² - β ^ 2 ‖W‖² ‖x‖²` (`TauCeti.sum_two_mul_mul_mulVec_le`).

## Main declarations

* `TauCeti.Neuromanifold.MLPSpec.StackedIndex`, `TauCeti.Neuromanifold.MLPSpec.HiddenIndex`: the
  coordinates of the input and hidden layers, and of the hidden layers.
* `TauCeti.Neuromanifold.MLPSpec.layerProj`, `TauCeti.Neuromanifold.MLPSpec.preactMatrix`,
  `TauCeti.Neuromanifold.MLPSpec.postactMatrix`: the projections `E_i`, `P` and `Q`, with their
  action on stacked vectors.
* `TauCeti.Neuromanifold.MLPSpec.lipSDPMatrix`: the LipSDP matrix of a multilayer perceptron, which
  is symmetric (`TauCeti.Neuromanifold.MLPSpec.isSymm_lipSDPMatrix`,
  `TauCeti.Neuromanifold.MLPSpec.transpose_lipSDPMatrix`) and vanishes at `ρ = 0`, `t = 0` when
  the output weight matrix does
  (`TauCeti.Neuromanifold.MLPSpec.lipSDPMatrix_eq_zero_of_last_eq_zero`).
* `TauCeti.Neuromanifold.MLPSpec.dotProduct_mulVec_lipSDPMatrix`: its quadratic form.
* `Matrix.PosSemidef.mlpSpec_lipSDPMatrix_multipliers_nonneg`: the multipliers `t` of a feasible
  point are nonnegative.
* `TauCeti.Neuromanifold.MLPSpec.sum_sub_sq_realize_le_of_posSemidef_lipSDPMatrix`: soundness,
  `‖A.realize θ x - A.realize θ x'‖₂² ≤ ρ ‖x - x'‖₂²`.
* `TauCeti.Neuromanifold.MLPSpec.lipschitzWith_realize_of_posSemidef_lipSDPMatrix`: the
  realization is then `√ρ`-Lipschitz between Euclidean spaces.
* `TauCeti.Neuromanifold.MLPSpec.posSemidef_lipSDPMatrix_depth_two_iff`: for one hidden layer the
  condition is that of the one-hidden-layer LipSDP matrix `TauCeti.lipSDPMatrix`.
* `TauCeti.Neuromanifold.MLPSpec.posSemidef_lipSDPMatrix_product_bound`: for the matrix parameters
  `α = 0` and `β`, the product point `ρ = (β ^ 2) ^ L * ∏ m, ‖W m‖ ^ 2` is feasible.

## References

* M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas, *Efficient and accurate
  estimation of Lipschitz constants for deep neural networks*, NeurIPS 2019, arXiv:1906.04893,
  Theorem 2, eq. (14), p. 6. The source assumes `0 ≤ α < β` and `ρ > 0`; the soundness here holds
  for all real `α`, `β` and `ρ`, by the same quadratic-form identity. The feasibility of the
  product point is proved here.
-/

public section

open Matrix

namespace TauCeti.Neuromanifold.MLPSpec

variable {L : ℕ} (A : MLPSpec ℝ (L + 1))

/-- The coordinates of the layers `0, …, L` of `A : MLPSpec ℝ (L + 1)`, that is, of every layer
except the output layer `L + 1`. A vector on these coordinates stacks one vector on each of these
layers. -/
abbrev StackedIndex : Type := Σ i : Fin (L + 1), Fin (A.width i.castSucc)

/-- The coordinates of the hidden layers `1, …, L` of `A : MLPSpec ℝ (L + 1)`: the coordinate
`⟨j, a⟩` is neuron `a` of the hidden layer `j + 1`. -/
abbrev HiddenIndex : Type := Σ j : Fin L, Fin (A.width j.castSucc.succ)

/-- The projection of a stacked vector onto its block at layer `i`. -/
noncomputable def layerProj (i : Fin (L + 1)) :
    Matrix (Fin (A.width i.castSucc)) A.StackedIndex ℝ :=
  (1 : Matrix A.StackedIndex A.StackedIndex ℝ).submatrix (fun k ↦ ⟨i, k⟩) id

/-- The projection onto layer `i` reads off the block of a stacked vector at layer `i`. -/
@[simp]
theorem layerProj_mulVec (i : Fin (L + 1)) (z : A.StackedIndex → ℝ) :
    A.layerProj i *ᵥ z = fun k ↦ z ⟨i, k⟩ := by
  funext k
  rw [layerProj, mulVec, dotProduct]
  simp only [submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  simp

/-- The stacked pre-activations of the hidden layers: row `⟨j, a⟩` applies row `a` of the weight
matrix `W j.castSucc` of hidden layer `j + 1` to the block at layer `j`. -/
noncomputable def preactMatrix (W : A.Weights) : Matrix A.HiddenIndex A.StackedIndex ℝ :=
  of fun h ↦ (W h.1.castSucc * A.layerProj h.1.castSucc) h.2

/-- The stacked pre-activations of a stacked vector. -/
@[simp]
theorem preactMatrix_mulVec (W : A.Weights) (z : A.StackedIndex → ℝ) :
    A.preactMatrix W *ᵥ z = fun h ↦ (W h.1.castSucc *ᵥ fun k ↦ z ⟨h.1.castSucc, k⟩) h.2 := by
  funext h
  rw [← layerProj_mulVec, mulVec_mulVec]
  -- Row `h` of `Matrix.of f` is `f h`, so both sides are the same dot product.
  rfl

/-- The stacked hidden layers: row `⟨j, a⟩` reads off coordinate `a` of the block at the hidden
layer `j + 1`. -/
noncomputable def postactMatrix : Matrix A.HiddenIndex A.StackedIndex ℝ :=
  of fun h ↦ A.layerProj h.1.succ h.2

/-- The stacked hidden blocks of a stacked vector. -/
@[simp]
theorem postactMatrix_mulVec (z : A.StackedIndex → ℝ) :
    A.postactMatrix *ᵥ z = fun h ↦ z ⟨h.1.succ, h.2⟩ := by
  funext h
  exact congrFun (A.layerProj_mulVec h.1.succ z) h.2

variable {A}

/-- The LipSDP matrix of `A : MLPSpec ℝ (L + 1)` with weight matrices `W`, for hidden
activations slope-restricted in `[α, β]`. With `E₀` and `E_L` the projections onto the input
layer and the last hidden layer, `P = A.preactMatrix W`, `Q = A.postactMatrix` and
`T = diagonal t`, it is
`ρ • E₀ᵀ E₀ - (W_L E_L)ᵀ (W_L E_L) + 2 • [P; Q]ᵀ [[(α * β) • T, -((α + β) / 2) • T],
[-((α + β) / 2) • T, T]] [P; Q]`, where `W_L = W (Fin.last L)` is the output weight matrix. -/
noncomputable def lipSDPMatrix (W : A.Weights) (α β ρ : ℝ) (t : A.HiddenIndex → ℝ) :
    Matrix A.StackedIndex A.StackedIndex ℝ :=
  ρ • ((A.layerProj 0)ᵀ * A.layerProj 0) -
    (W (Fin.last L) * A.layerProj (Fin.last L))ᵀ * (W (Fin.last L) * A.layerProj (Fin.last L)) +
    (2 : ℝ) • ((fromRows (A.preactMatrix W) A.postactMatrix)ᵀ *
      fromBlocks ((α * β) • diagonal t) (-((α + β) / 2) • diagonal t)
        (-((α + β) / 2) • diagonal t) (diagonal t) *
      fromRows (A.preactMatrix W) A.postactMatrix)

variable {W : A.Weights} {α β ρ : ℝ} {t : A.HiddenIndex → ℝ}

/-- The LipSDP matrix of a multilayer perceptron is symmetric. -/
@[simp]
theorem isSymm_lipSDPMatrix : (A.lipSDPMatrix W α β ρ t).IsSymm := by
  have hC : (fromBlocks ((α * β) • diagonal t) (-((α + β) / 2) • diagonal t)
      (-((α + β) / 2) • diagonal t) (diagonal t)).IsSymm :=
    IsSymm.fromBlocks ((isSymm_diagonal t).smul _) (by simp [transpose_smul])
      (isSymm_diagonal t)
  refine (((isSymm_transpose_mul_self _).smul ρ).sub (isSymm_transpose_mul_self _)).add
    (IsSymm.smul ?_ _)
  rw [IsSymm, transpose_mul, transpose_mul, hC.eq, transpose_transpose, Matrix.mul_assoc]

/-- The LipSDP matrix of a multilayer perceptron is its own transpose. -/
@[simp]
theorem transpose_lipSDPMatrix : (A.lipSDPMatrix W α β ρ t)ᵀ = A.lipSDPMatrix W α β ρ t :=
  isSymm_lipSDPMatrix.eq

/-- When the output weight matrix vanishes, the LipSDP matrix at `ρ = 0` and `t = 0` is `0`. -/
@[simp]
theorem lipSDPMatrix_eq_zero_of_last_eq_zero (hW : W (Fin.last L) = 0) :
    A.lipSDPMatrix W α β 0 0 = 0 := by
  simp [lipSDPMatrix, hW]

/-- The quadratic form of the LipSDP matrix at a stacked vector `z` is `ρ ‖z₀‖₂²` minus
`‖W_L z_L‖₂²` minus the weighted incremental quadratic term
`∑ h, 2 * t h * (y h - α * u h) * (β * u h - y h)`, where `z₀` and `z_L` are the blocks of `z` at
the input layer and the last hidden layer, `u = A.preactMatrix W *ᵥ z` and
`y = A.postactMatrix *ᵥ z`. -/
theorem dotProduct_mulVec_lipSDPMatrix (z : A.StackedIndex → ℝ) :
    z ⬝ᵥ (A.lipSDPMatrix W α β ρ t *ᵥ z) =
      ρ * ((fun k ↦ z ⟨0, k⟩) ⬝ᵥ fun k ↦ z ⟨0, k⟩) -
        (W (Fin.last L) *ᵥ fun k ↦ z ⟨Fin.last L, k⟩) ⬝ᵥ
          (W (Fin.last L) *ᵥ fun k ↦ z ⟨Fin.last L, k⟩) -
        ∑ h, 2 * t h * ((A.postactMatrix *ᵥ z) h - α * (A.preactMatrix W *ᵥ z) h) *
          (β * (A.preactMatrix W *ᵥ z) h - (A.postactMatrix *ᵥ z) h) := by
  have hG₀ := star_dotProduct_conjTranspose_mul_mulVec (A.layerProj 0) (A.layerProj 0) z z
  have hG := star_dotProduct_conjTranspose_mul_mulVec (W (Fin.last L) * A.layerProj (Fin.last L))
    (W (Fin.last L) * A.layerProj (Fin.last L)) z z
  simp only [star_trivial, conjTranspose_eq_transpose_of_trivial] at hG₀ hG
  set u := A.preactMatrix W *ᵥ z
  set y := A.postactMatrix *ᵥ z
  have hT : ∑ h, 2 * t h * (y h - α * u h) * (β * u h - y h) =
      -(2 * ((α * β) * (u ⬝ᵥ (diagonal t *ᵥ u)) - ((α + β) / 2) * (u ⬝ᵥ (diagonal t *ᵥ y)) -
        ((α + β) / 2) * (y ⬝ᵥ (diagonal t *ᵥ u)) + y ⬝ᵥ (diagonal t *ᵥ y))) := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hT, lipSDPMatrix]
  -- The Gram and weighted terms are rewritten first, before `← mulVec_mulVec` splits products.
  simp only [add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
    hG₀, hG, dotProduct_transpose_mul_mul_mulVec, fromRows_mulVec, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim, dotProduct_add,
    dotProduct_smul, smul_eq_mul, layerProj_mulVec, ← mulVec_mulVec, u, y]
  ring

/-- The multipliers `t` of a positive semidefinite LipSDP matrix of a multilayer perceptron are
nonnegative. -/
theorem _root_.Matrix.PosSemidef.mlpSpec_lipSDPMatrix_multipliers_nonneg
    (hM : (A.lipSDPMatrix W α β ρ t).PosSemidef) : 0 ≤ t := by
  rintro ⟨j, a⟩
  rw [Pi.zero_apply]
  -- For the hidden neuron `⟨j, a⟩`, test the quadratic form on the stacked vector `z` that
  -- vanishes up to layer `j`, is the basis vector `e_a` on the hidden layer `j + 1`, and satisfies
  -- `z_{k + 1} = β • W k *ᵥ z_k` above it: the form is `2 * t ⟨j, a⟩ - ‖W_L z_L‖₂²`.
  -- The test vector is the prefix evaluation at `0` of a network with the widths of `A`, whose
  -- activation is `0` below the hidden layer `j + 1`, the identity there and `β • ·` above, and
  -- whose only nonzero bias is `e_a` on the hidden layer `j + 1`.
  let B : MLPSpec ℝ (L + 1) :=
    ⟨A.width, fun k s ↦ if k < j then 0 else if k = j then s else β * s⟩
  let θ : B.Parameters := fun k ↦
    (W k, fun c ↦ if k = j.castSucc ∧ (c : ℕ) = a then 1 else 0)
  let z : A.StackedIndex → ℝ := fun s ↦ B.evalPrefix θ 0 s.1.castSucc s.2
  -- The block of `z` at the hidden layer `k + 1` is the prefix evaluation at `k.succ.castSucc`,
  -- which is definitionally `k.castSucc.succ` (`Fin.succ_castSucc`), the layer that
  -- `evalPrefix_succ` computes.
  have hzs : ∀ (k : Fin L) (b : Fin (A.width k.castSucc.succ)),
      z ⟨k.succ, b⟩ = B.evalPrefix θ 0 k.castSucc.succ b := fun _ _ ↦ rfl
  have hz : ∀ i : Fin (L + 1), i ≤ j.castSucc → ∀ c, z ⟨i, c⟩ = 0 := by
    intro i hi c
    cases i using Fin.cases with
    -- The block at layer `(0 : Fin (L + 1)).castSucc`, definitionally `0`, is the input `0`.
    | zero => exact congrFun (B.evalPrefix_zero θ 0) c
    | succ i =>
      have hij : i < j := by simpa [Fin.le_def] using hi
      rw [hzs]
      simp [B, hij]
  have hy : ∀ (k : Fin L) (b : Fin (A.width k.castSucc.succ)), z ⟨k.succ, b⟩ =
      if k < j then 0 else if k = j then
        (W k.castSucc *ᵥ fun c ↦ z ⟨k.castSucc, c⟩) b + if (b : ℕ) = a then 1 else 0
      else β * (W k.castSucc *ᵥ fun c ↦ z ⟨k.castSucc, c⟩) b := by
    intro k b
    rw [hzs, evalPrefix_succ, layerActivation_castSucc]
    by_cases hk : k = j
    · subst hk
      simp [B, θ, z]
    · simp [B, θ, z, hk, Fin.castSucc_inj]
  have hu : ∀ k : Fin L, k ≤ j → (W k.castSucc *ᵥ fun c ↦ z ⟨k.castSucc, c⟩) = 0 := fun k hk ↦ by
    rw [funext (hz k.castSucc (Fin.castSucc_le_castSucc_iff.2 hk))]
    exact mulVec_zero _
  have hq := hM.dotProduct_mulVec_nonneg z
  rw [star_trivial, dotProduct_mulVec_lipSDPMatrix, Fintype.sum_sigma] at hq
  simp only [preactMatrix_mulVec, postactMatrix_mulVec] at hq
  rw [Finset.sum_eq_single j ?_ (by simp), Finset.sum_eq_single a ?_ (by simp)] at hq
  · have hv := dotProduct_self_nonneg
      (W (Fin.last L) *ᵥ fun k ↦ z ⟨Fin.last L, k⟩)
    have h₀ : (fun k ↦ z ⟨0, k⟩) = 0 := funext (hz 0 (Fin.zero_le _))
    simp only [hy, hu j le_rfl, h₀, zero_dotProduct, lt_irrefl, ite_false, ite_true,
      Pi.zero_apply, zero_add, mul_zero] at hq
    linarith
  · intro b _ hb
    simp [hy, hu j le_rfl, Fin.val_ne_of_ne hb]
  · intro k _ hk
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rcases lt_or_gt_of_ne hk with hk | hk
    · simp [hy, hu k hk.le, hk]
    · simp [hy, hk.not_gt, hk.ne']

/-- **LipSDP soundness for multilayer perceptrons.** If every hidden activation of
`A : MLPSpec ℝ (L + 1)` is slope-restricted in `[α, β]` and the LipSDP matrix of the weight
matrices of `θ` is positive semidefinite, then
`‖A.realize θ x - A.realize θ x'‖₂² ≤ ρ ‖x - x'‖₂²`, with `‖·‖₂` the Euclidean norm. -/
theorem sum_sub_sq_realize_le_of_posSemidef_lipSDPMatrix {θ : A.Parameters}
    (hσ : ∀ j, SlopeRestricted α β (A.activation j))
    (hM : (A.lipSDPMatrix (fun i ↦ (θ i).1) α β ρ t).PosSemidef) (x x' : Fin (A.width 0) → ℝ) :
    ∑ p, (A.realize θ x p - A.realize θ x' p) ^ 2 ≤ ρ * ∑ q, (x q - x' q) ^ 2 := by
  have ht := hM.mlpSpec_lipSDPMatrix_multipliers_nonneg
  -- The stacked vector of the increments at the input layer and the hidden layers.
  set z : A.StackedIndex → ℝ := fun s ↦
    A.evalPrefix θ x s.1.castSucc s.2 - A.evalPrefix θ x' s.1.castSucc s.2
  have hq := hM.dotProduct_mulVec_nonneg z
  rw [star_trivial, dotProduct_mulVec_lipSDPMatrix] at hq
  have h₀ : (fun k : Fin (A.width (0 : Fin (L + 1)).castSucc) ↦ z ⟨0, k⟩) = x - x' := by
    funext k
    simp [z]
    -- The coordinate `k` has type `Fin (A.width (0 : Fin (L + 1)).castSucc)`, which is
    -- definitionally `Fin (A.width 0)`.
    rfl
  have hL : ((θ (Fin.last L)).1 *ᵥ fun k ↦ z ⟨Fin.last L, k⟩) =
      A.realize θ x - A.realize θ x' := by
    rw [realize_succ, realize_succ, add_sub_add_right_eq_sub, ← mulVec_sub]
    -- The block of `z` at the last hidden layer is the increment of that prefix, by definition.
    rfl
  -- The incremental quadratic constraint, layer by layer.
  have hc : 0 ≤ ∑ h, 2 * t h *
      ((A.postactMatrix *ᵥ z) h - α * (A.preactMatrix (fun i ↦ (θ i).1) *ᵥ z) h) *
      (β * (A.preactMatrix (fun i ↦ (θ i).1) *ᵥ z) h - (A.postactMatrix *ᵥ z) h) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    -- The pre-activations of the hidden layer `j + 1` at an input.
    set u : (Fin (A.width 0) → ℝ) → Fin (A.width j.castSucc.succ) → ℝ := fun x ↦
      (θ j.castSucc).1 *ᵥ A.evalPrefix θ x j.castSucc.castSucc + (θ j.castSucc).2
    have hy : ∀ x a, A.evalPrefix θ x j.succ.castSucc a = A.activation j (u x a) := fun x a ↦ by
      have h := congrFun (A.evalPrefix_succ θ x j.castSucc) a
      rw [layerActivation_castSucc] at h
      -- `h` is stated at `j.castSucc.succ`, which is definitionally `j.succ.castSucc`
      -- (`Fin.succ_castSucc`).
      exact h
    have hz : (fun k ↦ z ⟨j.castSucc, k⟩) =
        A.evalPrefix θ x j.castSucc.castSucc - A.evalPrefix θ x' j.castSucc.castSucc := by
      funext k
      simp only [z, Pi.sub_apply]
    have hu : ∀ a, ((θ j.castSucc).1 *ᵥ fun k ↦ z ⟨j.castSucc, k⟩) a = u x a - u x' a :=
      fun a ↦ by
        rw [hz, mulVec_sub]
        simp only [u, Pi.add_apply, Pi.sub_apply]
        ring
    simp only [preactMatrix_mulVec, postactMatrix_mulVec, hu]
    simp only [z, hy]
    exact (hσ j).sum_nonneg (fun a ↦ ht ⟨j, a⟩) (u x) (u x')
  have e₁ : ∑ p, (A.realize θ x p - A.realize θ x' p) ^ 2 =
      (A.realize θ x - A.realize θ x') ⬝ᵥ (A.realize θ x - A.realize θ x') := by
    simp [dotProduct, sq]
  have e₂ : ∑ q, (x q - x' q) ^ 2 = (x - x') ⬝ᵥ (x - x') := by simp [dotProduct, sq]
  have key := add_nonneg hq hc
  rw [sub_add_cancel, h₀, hL, sub_nonneg] at key
  rw [e₁, e₂]
  -- `key` is the goal, up to the definitional equality `(0 : Fin (L + 1)).castSucc = 0` in
  -- the type of the input coordinates.
  exact key

/-- **LipSDP Lipschitz bound for multilayer perceptrons.** If every hidden activation of
`A : MLPSpec ℝ (L + 1)` is slope-restricted in `[α, β]` and the LipSDP matrix of the weight
matrices of `θ` is positive semidefinite, then `A.realize θ` is
`√ρ`-Lipschitz between Euclidean spaces, with `√ρ = Real.sqrt ρ`, which is `0` for `ρ < 0`. -/
theorem lipschitzWith_realize_of_posSemidef_lipSDPMatrix {θ : A.Parameters}
    (hσ : ∀ j, SlopeRestricted α β (A.activation j))
    (hM : (A.lipSDPMatrix (fun i ↦ (θ i).1) α β ρ t).PosSemidef) :
    LipschitzWith (NNReal.sqrt ρ.toNNReal) fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
      WithLp.toLp 2 (A.realize θ x) :=
  EuclideanSpace.lipschitzWith_toLp_of_sum_sub_sq_le (f := A.realize θ)
    (sum_sub_sq_realize_le_of_posSemidef_lipSDPMatrix hσ hM)

/-- For one hidden layer, the quadratic form of the LipSDP matrix of `A : MLPSpec ℝ 2` at `z` is
that of the one-hidden-layer LipSDP matrix `TauCeti.lipSDPMatrix (W 0) (W 1) α β ρ t'` at the
pair of blocks of `z`, where `t' k = t ⟨0, k⟩`. -/
theorem dotProduct_mulVec_lipSDPMatrix_depth_two (A : MLPSpec ℝ 2) (W : A.Weights)
    (α β ρ : ℝ) (t : A.HiddenIndex → ℝ) (z : A.StackedIndex → ℝ) :
    z ⬝ᵥ (A.lipSDPMatrix W α β ρ t *ᵥ z) =
      Sum.elim (fun k ↦ z ⟨0, k⟩) (fun k ↦ z ⟨1, k⟩) ⬝ᵥ
        (TauCeti.lipSDPMatrix (W 0) (W 1) α β ρ (fun k ↦ t ⟨0, k⟩) *ᵥ
          Sum.elim (fun k ↦ z ⟨0, k⟩) (fun k ↦ z ⟨1, k⟩)) := by
  rw [dotProduct_mulVec_lipSDPMatrix, TauCeti.dotProduct_mulVec_lipSDPMatrix, Fintype.sum_sigma,
    Fin.sum_univ_one, preactMatrix_mulVec, postactMatrix_mulVec]
  -- The two sides agree up to the definitional equalities `Fin.last 1 = 1`,
  -- `(0 : Fin 1).succ = 1` and `(0 : Fin 1).castSucc = 0` of the layer indices.
  rfl

/-- The stacked vector of `A : MLPSpec ℝ 2` whose input and hidden blocks are the two blocks of
`v`. -/
private def depthTwoStack (A : MLPSpec ℝ 2)
    (v : Fin (A.width 0) ⊕ Fin (A.width 1) → ℝ) : A.StackedIndex → ℝ
  | ⟨0, k⟩ => v (Sum.inl k)
  | ⟨1, k⟩ => v (Sum.inr k)

/-- **LipSDP for one hidden layer as a special case.** For `A : MLPSpec ℝ 2`, which has one
hidden layer, the LipSDP matrix of `A` is positive semidefinite if and only if the
one-hidden-layer LipSDP matrix `TauCeti.lipSDPMatrix (W 0) (W 1) α β ρ t'` is, where
`t' k = t ⟨0, k⟩`. -/
theorem posSemidef_lipSDPMatrix_depth_two_iff (A : MLPSpec ℝ 2) (W : A.Weights)
    (α β ρ : ℝ) (t : A.HiddenIndex → ℝ) :
    (A.lipSDPMatrix W α β ρ t).PosSemidef ↔
      (TauCeti.lipSDPMatrix (W 0) (W 1) α β ρ fun k ↦ t ⟨0, k⟩).PosSemidef := by
  refine ⟨fun hM ↦ .of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.2 TauCeti.isSymm_lipSDPMatrix) fun v ↦ ?_,
    fun hM ↦ .of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.2 isSymm_lipSDPMatrix)
      fun z ↦ ?_⟩
  · let z := depthTwoStack A v
    have hv : v = Sum.elim (fun k ↦ z ⟨0, k⟩) (fun k ↦ z ⟨1, k⟩) := by
      funext p
      cases p <;> simp only [z, Sum.elim_inl, Sum.elim_inr, depthTwoStack]
    have h := hM.dotProduct_mulVec_nonneg z
    rw [star_trivial, dotProduct_mulVec_lipSDPMatrix_depth_two] at h
    rw [star_trivial, hv]
    exact h
  · rw [star_trivial, dotProduct_mulVec_lipSDPMatrix_depth_two]
    have h := hM.dotProduct_mulVec_nonneg (Sum.elim (fun k ↦ z ⟨0, k⟩) (fun k ↦ z ⟨1, k⟩))
    rw [star_trivial] at h
    exact h

section L2Operator

open scoped Matrix.Norms.L2Operator

/-- The weight `(β ^ 2) ^ (L - i) * ∏ m ≥ i, ‖W m‖ ^ 2` of layer `i` at the product point. -/
private noncomputable def productWeight (W : A.Weights) (β : ℝ) (i : Fin (L + 1)) : ℝ :=
  (β ^ 2) ^ (L - i) * ∏ m with i ≤ m, ‖W m‖ ^ 2

private theorem productWeight_zero (W : A.Weights) (β : ℝ) :
    productWeight W β 0 = (β ^ 2) ^ L * ∏ m, ‖W m‖ ^ 2 := by
  simp [productWeight]

private theorem productWeight_last (W : A.Weights) (β : ℝ) :
    productWeight W β (Fin.last L) = ‖W (Fin.last L)‖ ^ 2 := by
  simp [productWeight, Fin.last_le_iff, Finset.filter_eq']

private theorem productWeight_castSucc (W : A.Weights) (β : ℝ) (j : Fin L) :
    productWeight W β j.castSucc = β ^ 2 * ‖W j.castSucc‖ ^ 2 * productWeight W β j.succ := by
  have hset : Finset.univ.filter (j.castSucc ≤ ·) =
      insert j.castSucc (Finset.univ.filter (j.succ ≤ ·)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have hnot : j.castSucc ∉ Finset.univ.filter (j.succ ≤ ·) := by
    simp [Fin.le_def]
  have hpow : L - (j.castSucc : ℕ) = L - (j.succ : ℕ) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [productWeight, hset, Finset.prod_insert hnot, hpow, pow_succ]
  ring

private theorem productWeight_nonneg (W : A.Weights) (β : ℝ) (i : Fin (L + 1)) :
    0 ≤ productWeight W β i := by
  unfold productWeight
  positivity

variable (A) in
/-- **LipSDP is never worse than the product bound.** For the matrix parameters `α = 0` and
`β`, the point `ρ = (β ^ 2) ^ L * ∏ m, ‖W m‖ ^ 2`, with the weight
`(β ^ 2) ^ (L - 1 - j) * ∏ m ≥ j + 1, ‖W m‖ ^ 2` on the hidden layer `j + 1`, is feasible for
the LipSDP matrix of `A : MLPSpec ℝ (L + 1)`, where `‖·‖` is the `ℓ²` operator norm. -/
theorem posSemidef_lipSDPMatrix_product_bound (W : A.Weights) (β : ℝ) :
    (A.lipSDPMatrix W 0 β ((β ^ 2) ^ L * ∏ m, ‖W m‖ ^ 2)
      fun h ↦ (β ^ 2) ^ (L - 1 - h.1) * ∏ m with h.1.succ ≤ m, ‖W m‖ ^ 2).PosSemidef := by
  have ht : (fun h : A.HiddenIndex ↦ (β ^ 2) ^ (L - 1 - h.1) * ∏ m with h.1.succ ≤ m,
      ‖W m‖ ^ 2) = fun h ↦ productWeight W β h.1.succ := by
    funext h
    simp only [productWeight, Fin.val_succ]
    congr 2
    omega
  rw [ht, ← productWeight_zero]
  refine .of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.2 isSymm_lipSDPMatrix) fun z ↦ ?_
  rw [star_trivial, dotProduct_mulVec_lipSDPMatrix, Fintype.sum_sigma]
  simp only [preactMatrix_mulVec, postactMatrix_mulVec, zero_mul, sub_zero]
  set X : Fin (L + 1) → ℝ := fun i ↦ (fun k ↦ z ⟨i, k⟩) ⬝ᵥ fun k ↦ z ⟨i, k⟩
  -- With `c = productWeight W β`, hidden layer `j + 1` contributes at most
  -- `c j * X j - c (j + 1) * X (j + 1)`, so the incremental quadratic terms telescope to at
  -- most `c 0 * X 0 - c L * X L`. The closing `rfl` unfolds `X`; the neurons of hidden layer
  -- `j + 1` are indexed by `Fin (A.width j.castSucc.succ)` in the sum and by the definitionally
  -- equal `Fin (A.width j.succ.castSucc)` in `X j.succ`.
  have hsum := Finset.sum_le_sum fun (j : Fin L) (_ : j ∈ Finset.univ) ↦
    (sum_two_mul_mul_mulVec_le (productWeight_nonneg W β j.succ) β (W j.castSucc)
      (fun k ↦ z ⟨j.castSucc, k⟩) fun a : Fin (A.width j.castSucc.succ) ↦ z ⟨j.succ, a⟩).trans
      (le_of_eq (by rw [productWeight_castSucc]; rfl :
        _ = productWeight W β j.castSucc * X j.castSucc -
          productWeight W β j.succ * X j.succ))
  rw [Fin.sum_univ_castSucc_sub_succ fun i ↦ productWeight W β i * X i] at hsum
  -- The output layer contributes at most `‖W L‖ ^ 2 * X L = c L * X L`.
  have hlast : (W (Fin.last L) *ᵥ fun k ↦ z ⟨Fin.last L, k⟩) ⬝ᵥ
      (W (Fin.last L) *ᵥ fun k ↦ z ⟨Fin.last L, k⟩) ≤
      productWeight W β (Fin.last L) * X (Fin.last L) := by
    rw [productWeight_last]
    simpa only [X] using (W (Fin.last L)).mulVec_dotProduct_mulVec_self_le _
  simp only [X] at hsum hlast
  linarith

/-! ### Examples -/

/-- For the depth-three network with all widths `1`, all weights `1` and ReLU activations, the
point `ρ = 1`, `t = (1, 1)` is feasible: it is the product point for `β = 1`. -/
private theorem posSemidef_lipSDPMatrix_relu_ones :
    (lipSDPMatrix (A := (⟨fun _ ↦ 1, fun _ s ↦ max 0 s⟩ : MLPSpec ℝ 3)) (fun _ ↦ 1) 0 1
      1 1).PosSemidef := by
  convert posSemidef_lipSDPMatrix_product_bound (⟨fun _ ↦ 1, fun _ s ↦ max 0 s⟩ : MLPSpec ℝ 3)
    (fun _ ↦ 1) 1 using 2 <;> simp [Pi.one_def]

/-- The depth-three ReLU network with all widths `1` and all weights `1` is `1`-Lipschitz, for
all biases. -/
example (θ : (⟨fun _ ↦ 1, fun _ s ↦ max 0 s⟩ : MLPSpec ℝ 3).Parameters)
    (hθ : ∀ i, (θ i).1 = 1) :
    LipschitzWith 1 fun x : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 ((⟨fun _ ↦ 1, fun _ s ↦ max 0 s⟩ : MLPSpec ℝ 3).realize θ x) := by
  have hM : (lipSDPMatrix (A := (⟨fun _ ↦ 1, fun _ s ↦ max 0 s⟩ : MLPSpec ℝ 3))
      (fun i ↦ (θ i).1) 0 1 1 1).PosSemidef := by
    rw [funext hθ]
    exact posSemidef_lipSDPMatrix_relu_ones
  simpa using lipschitzWith_realize_of_posSemidef_lipSDPMatrix (fun _ ↦ slopeRestricted_relu) hM

end L2Operator

/-- When the output weight matrix vanishes, the point `ρ = 0`, `t = 0` is feasible: the LipSDP
matrix is then `0`. -/
example (W : A.Weights) (hW : W (Fin.last L) = 0) (α β : ℝ) :
    (A.lipSDPMatrix W α β 0 0).PosSemidef := by
  rw [lipSDPMatrix_eq_zero_of_last_eq_zero hW]
  exact .zero

end TauCeti.Neuromanifold.MLPSpec
