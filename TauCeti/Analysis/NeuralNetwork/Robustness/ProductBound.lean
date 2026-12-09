/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Geometry.Neuromanifold.MLP.Linear
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Lipschitz
import TauCeti.Analysis.Matrix.PosSemidef.L2OpNorm
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
import TauCeti.Data.Fin.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# The product bound on the Lipschitz constant of a multilayer perceptron

Let `A : MLPSpec ℝ L` be a multilayer perceptron whose hidden activations `σ_j` are
`K_j`-Lipschitz, with parameters `θ` made of weight matrices `W_i` and biases `b_i`. Each layer
`h ↦ σ (W_i h + b_i)` is the coordinatewise activation after an affine map, so it is Lipschitz
with constant the operator norm of `W_i` times the Lipschitz constant of its activation, which is
`1` for the output layer since it applies the identity.
Composing the layers, the realization `A.realize θ` is Lipschitz with constant
`∏ i, ‖W_i‖ * ∏ j, K_j`, whatever the biases. This holds in two norms:

* between Euclidean spaces, with the `ℓ²` operator norms `‖W_i‖₂`
  (`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_toLp_realize_prod`);
* between function types with their sup norms, with the `ℓ∞` operator norms
  `‖W_i‖_∞ = max_p ∑_q |W_i p q|` (`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_realize_prod`).

Both are instances of `TauCeti.Neuromanifold.MLPSpec.lipschitzWith_realize_of_layer`, which
multiplies Lipschitz constants of the individual layers, measured in any metrics on the layer
spaces.

The product is not the least constant in general. For identity activations the realization is
affine, with linear part the weight product `W_L ⋯ W_1`, and its least Lipschitz constant is the
operator norm of that product
(`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_toLp_realize_iff_of_activation_eq_id` and
`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_realize_iff_of_activation_eq_id`). In depth two with
`W_2 = W_1ᵀ` the two agree, since `‖W_1ᵀ W_1‖₂ = ‖W_1‖₂²`.

## References

* C. Szegedy, W. Zaremba, I. Sutskever, J. Bruna, D. Erhan, I. Goodfellow and R. Fergus,
  *Intriguing properties of neural networks*, ICLR 2014, arXiv:1312.6199, §4.3, pp. 8–9, and
  Table 5, p. 9: the upper bound on the Lipschitz constant of a network by the product of the
  operator norms of its layers.
-/

public section

open Matrix
open scoped NNReal

namespace TauCeti.Neuromanifold.MLPSpec

variable {L : ℕ}

section Layers

variable {K : Type*} [NonUnitalNonAssocSemiring K]

/-- **Lipschitz bound by layers, for prefixes.** Let `e d` identify `Fin d → K` with a space
`E d` carrying an extended pseudometric. If the layer `h ↦ σᵢ (Wᵢ h + bᵢ)` of `A` with parameters
at `i` is `C i`-Lipschitz for these metrics, then the prefix of `A` at layer `i` is Lipschitz with
constant the partial product `C 0 * ⋯ * C (i - 1)`. -/
theorem lipschitzWith_evalPrefix_of_layer {E : ℕ → Type*} [∀ d, PseudoEMetricSpace (E d)]
    (e : ∀ d, (Fin d → K) ≃ E d) (A : MLPSpec K L) (θ : A.Parameters) {C : Fin L → ℝ≥0}
    (hC : ∀ i, LipschitzWith (C i) fun y : E (A.width i.castSucc) ↦
      e (A.width i.succ) fun j ↦
        A.layerActivation i (((θ i).1 *ᵥ (e (A.width i.castSucc)).symm y) j + (θ i).2 j))
    (i : Fin (L + 1)) :
    LipschitzWith (Fin.partialProd C i) fun x : E (A.width 0) ↦
      e (A.width i) (A.evalPrefix θ ((e (A.width 0)).symm x) i) := by
  induction i using Fin.induction with
  | zero =>
    simp only [Fin.partialProd_zero, evalPrefix_zero, Equiv.apply_symm_apply]
    exact LipschitzWith.id
  | succ i ih =>
    rw [Fin.partialProd_succ, mul_comm]
    simpa [Function.comp_def] using (hC i).comp ih

/-- **Lipschitz bound by layers.** Let `e d` identify `Fin d → K` with a space `E d` carrying an
extended pseudometric. If the layer `h ↦ σᵢ (Wᵢ h + bᵢ)` of `A` with parameters at `i` is
`C i`-Lipschitz for these metrics, then the realization of `A` is `∏ i, C i`-Lipschitz. -/
theorem lipschitzWith_realize_of_layer {E : ℕ → Type*} [∀ d, PseudoEMetricSpace (E d)]
    (e : ∀ d, (Fin d → K) ≃ E d) (A : MLPSpec K L) (θ : A.Parameters) {C : Fin L → ℝ≥0}
    (hC : ∀ i, LipschitzWith (C i) fun y : E (A.width i.castSucc) ↦
      e (A.width i.succ) fun j ↦
        A.layerActivation i (((θ i).1 *ᵥ (e (A.width i.castSucc)).symm y) j + (θ i).2 j)) :
    LipschitzWith (∏ i, C i) fun x : E (A.width 0) ↦
      e (A.width (Fin.last L)) (A.realize θ ((e (A.width 0)).symm x)) := by
  simpa only [← Fin.partialProd_last, realize_def] using
    lipschitzWith_evalPrefix_of_layer e A θ hC (Fin.last L)

end Layers

section Activation

/-- The Lipschitz constant of the activation of the layer with parameters at `i`: the constant
`K` of the hidden activation, and `1` for the output layer, which applies the identity. -/
private def layerConst (K : Fin (L - 1) → ℝ≥0) (i : Fin L) : ℝ≥0 :=
  if h : i.val + 1 < L then K ⟨i.val, by omega⟩ else 1

private theorem lipschitzWith_layerActivation {A : MLPSpec ℝ L} {K : Fin (L - 1) → ℝ≥0}
    (hK : ∀ j, LipschitzWith (K j) (A.activation j)) (i : Fin L) :
    LipschitzWith (layerConst K i) (A.layerActivation i) := by
  by_cases h : i.val + 1 < L
  · rw [A.layerActivation_of_lt i h]
    simpa [layerConst, h] using hK _
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]
    simpa [layerConst, h] using LipschitzWith.id

private theorem prod_layerConst (K : Fin (L - 1) → ℝ≥0) : ∏ i, layerConst K i = ∏ j, K j := by
  cases L with
  | zero => simp
  | succ L =>
    rw [Fin.prod_univ_castSucc]
    simp [layerConst]

end Activation

section L2

open scoped Matrix.Norms.L2Operator

/-- **Product bound in `ℓ²`.** If every hidden activation `σ_j` of `A` is `K j`-Lipschitz, then
the realization of `A` between Euclidean spaces is Lipschitz with constant the product of the
`ℓ²` operator norms of the weight matrices times `∏ j, K j`. The constant does not depend on the
biases. -/
theorem lipschitzWith_toLp_realize_prod (A : MLPSpec ℝ L) (θ : A.Parameters)
    {K : Fin (L - 1) → ℝ≥0} (hK : ∀ j, LipschitzWith (K j) (A.activation j)) :
    LipschitzWith ((∏ i, ‖(θ i).1‖₊) * ∏ j, K j)
      fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ WithLp.toLp 2 (A.realize θ (WithLp.ofLp x)) := by
  have hlayer (i : Fin L) : LipschitzWith (‖(θ i).1‖₊ * layerConst K i)
      fun y : EuclideanSpace ℝ (Fin (A.width i.castSucc)) ↦ WithLp.toLp 2 fun j ↦
        A.layerActivation i (((θ i).1 *ᵥ WithLp.ofLp y) j + (θ i).2 j) := by
    have hσ : LipschitzWith (layerConst K i)
        (WithLp.map 2 (Pi.map fun _ ↦ A.layerActivation i) :
          EuclideanSpace ℝ (Fin (A.width i.succ)) → EuclideanSpace ℝ (Fin (A.width i.succ))) :=
      LipschitzWith.withLpPiMap fun _ ↦ lipschitzWith_layerActivation hK i
    rw [mul_comm]
    convert hσ.comp (lipschitzWith_toLp_mulVec_add (θ i).1 (θ i).2) using 1
    ext y j
    simp [Pi.map_apply]
  rw [← prod_layerConst, ← Finset.prod_mul_distrib]
  simpa using lipschitzWith_realize_of_layer (E := fun d ↦ EuclideanSpace ℝ (Fin d))
    (fun d ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm) A θ hlayer

/-- **Least constant for identity activations, in `ℓ²`.** If every hidden activation of `A` is
the identity, then the realization of `A` between Euclidean spaces is `K`-Lipschitz exactly when
the `ℓ²` operator norm of the weight product `W_L ⋯ W_1` is at most `K`. -/
theorem lipschitzWith_toLp_realize_iff_of_activation_eq_id (A : MLPSpec ℝ L)
    (h : ∀ j, A.activation j = id) (θ : A.Parameters) {K : ℝ≥0} :
    LipschitzWith K
        (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦ WithLp.toLp 2 (A.realize θ (WithLp.ofLp x))) ↔
      ‖A.weightProduct (fun i ↦ (θ i).1) (Fin.last L)‖₊ ≤ K := by
  have hf : (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
      WithLp.toLp 2 (A.realize θ (WithLp.ofLp x))) = fun x ↦
      WithLp.toLp 2 (A.weightProduct (fun i ↦ (θ i).1) (Fin.last L) *ᵥ WithLp.ofLp x +
        A.realize θ 0) := by
    funext x
    rw [realize_def, realize_def]
    exact congrArg _ (A.evalPrefix_eq_mulVec_add_of_activation_eq_id h θ _ (Fin.last L))
  rw [hf]
  exact lipschitzWith_toLp_mulVec_add_iff

end L2

section Linfty

open scoped Matrix.Norms.Operator

/-- **Product bound in `ℓ∞`.** If every hidden activation `σ_j` of `A` is `K j`-Lipschitz, then
the realization of `A`, between function types with their sup norms, is Lipschitz with constant
the product of the `ℓ∞` operator norms `max_p ∑_q |W p q|` of the weight matrices times
`∏ j, K j`. The constant does not depend on the biases. -/
theorem lipschitzWith_realize_prod (A : MLPSpec ℝ L) (θ : A.Parameters)
    {K : Fin (L - 1) → ℝ≥0} (hK : ∀ j, LipschitzWith (K j) (A.activation j)) :
    LipschitzWith ((∏ i, ‖(θ i).1‖₊) * ∏ j, K j) (A.realize θ) := by
  have hlayer (i : Fin L) : LipschitzWith (‖(θ i).1‖₊ * layerConst K i)
      fun y : Fin (A.width i.castSucc) → ℝ ↦ fun j ↦
        A.layerActivation i (((θ i).1 *ᵥ y) j + (θ i).2 j) := by
    rw [mul_comm]
    exact (LipschitzWith.piMap fun _ ↦ lipschitzWith_layerActivation hK i).comp
      (lipschitzWith_mulVec_add (θ i).1 (θ i).2)
  rw [← prod_layerConst, ← Finset.prod_mul_distrib]
  exact lipschitzWith_realize_of_layer (E := fun d ↦ Fin d → ℝ)
    (fun d ↦ Equiv.refl (Fin d → ℝ)) A θ hlayer

/-- **Least constant for identity activations, in `ℓ∞`.** If every hidden activation of `A` is
the identity, then the realization of `A`, between function types with their sup norms, is
`K`-Lipschitz exactly when the `ℓ∞` operator norm of the weight product `W_L ⋯ W_1` is at most
`K`. -/
theorem lipschitzWith_realize_iff_of_activation_eq_id (A : MLPSpec ℝ L)
    (h : ∀ j, A.activation j = id) (θ : A.Parameters) {K : ℝ≥0} :
    LipschitzWith K (A.realize θ) ↔ ‖A.weightProduct (fun i ↦ (θ i).1) (Fin.last L)‖₊ ≤ K := by
  have hf : A.realize θ =
      fun x ↦ A.weightProduct (fun i ↦ (θ i).1) (Fin.last L) *ᵥ x + A.realize θ 0 := by
    funext x
    rw [realize_def, realize_def]
    exact A.evalPrefix_eq_mulVec_add_of_activation_eq_id h θ _ (Fin.last L)
  rw [hf]
  exact lipschitzWith_mulVec_add_iff

end Linfty

/-! ### Examples -/

section Examples

section L2

open scoped Matrix.Norms.L2Operator

/-- `W = diag(3, 1)` has `ℓ²` operator norm `3`: `9 • 1 - Wᵀ W = diag(0, 8)` is positive
semidefinite, while `8 • 1 - Wᵀ W` is not. -/
example : ‖(diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 3 ∧
    ((9 : ℝ) • 1 - (diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * diagonal ![3, 1]).PosSemidef ∧
    ¬ ((8 : ℝ) • 1 - (diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᴴ *
      diagonal ![3, 1]).PosSemidef := by
  have hn : ‖(diagonal ![3, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖ = 3 := by
    rw [l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![3, 1] : Fin 2 → ℝ) 0
  refine ⟨hn, (l2_opNorm_sq_le_iff_posSemidef _ (by norm_num)).1 (by rw [hn]; norm_num),
    fun h ↦ ?_⟩
  have := (l2_opNorm_sq_le_iff_posSemidef _ (by norm_num)).2 h
  rw [hn] at this
  norm_num at this

/-- The row `W = [[1, 1]]` has `ℓ²` operator norm `√2`. -/
example : ‖(replicateRow (Fin 1) ![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)‖ = √2 := by
  set W : Matrix (Fin 1) (Fin 2) ℝ := replicateRow (Fin 1) ![1, 1] with hW
  have hWa (a : Fin 2 → ℝ) : W *ᵥ a = fun _ ↦ a 0 + a 1 := by
    rw [hW, replicateRow_mulVec_eq_const]
    ext
    simp [dotProduct, Fin.sum_univ_two]
  have h2 : ‖W‖ ^ 2 = 2 := by
    refine le_antisymm ((l2_opNorm_sq_le_iff (by norm_num)).2 fun a ↦ ?_) ?_
    · simp only [hWa, Real.norm_eq_abs, sq_abs, Finset.univ_unique, Finset.sum_singleton,
        Fin.sum_univ_two]
      nlinarith [sq_nonneg (a 0 - a 1)]
    · have := W.sum_norm_sq_mulVec_le ![1, 1]
      norm_num [hWa, Fin.sum_univ_two] at this
      linarith
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

/-- In depth one the product constant `‖W₁‖₂` is the least Lipschitz constant. -/
example (A : MLPSpec ℝ 1) (θ : A.Parameters) (K : ℝ≥0) :
    LipschitzWith K (fun x : EuclideanSpace ℝ (Fin (A.width 0)) ↦
      WithLp.toLp 2 (A.realize θ (WithLp.ofLp x))) ↔ ∏ i, ‖(θ i).1‖₊ ≤ K := by
  simp only [realize_depth_one, Fin.prod_univ_one]
  exact lipschitzWith_toLp_mulVec_add_iff

/-- In depth two with identity activation, the least Lipschitz constant is `‖W₂ W₁‖₂`. For
`W₂ = W₁ᵀ = Wᵀ` it is `‖Wᵀ W‖₂ = ‖Wᵀ‖₂ ‖W‖₂`, the product constant. -/
example {n h : Type*} [Fintype n] [Fintype h] [DecidableEq n] [DecidableEq h]
    (W : Matrix h n ℝ) : ‖Wᵀ * W‖₊ = ‖Wᵀ‖₊ * ‖W‖₊ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNNNorm_conjTranspose_mul_self,
    l2_opNNNorm_conjTranspose]

end L2

section Linfty

open scoped Matrix.Norms.Operator

/-- The row `W = [[1, 1]]` has `ℓ∞` operator norm `2`. -/
example : ‖(replicateRow (Fin 1) ![1, 1] : Matrix (Fin 1) (Fin 2) ℝ)‖ = 2 := by
  refine (linfty_opNorm_replicateRow _).trans ?_
  norm_num [Fin.sum_univ_two]

end Linfty

/-- The ReLU is `1`-Lipschitz. -/
example : LipschitzWith 1 fun t : ℝ ↦ max 0 t := LipschitzWith.id.const_max 0

/-- The ReLU is not `K`-Lipschitz for any `K < 1`. -/
example {K : ℝ≥0} (hK : K < 1) : ¬ LipschitzWith K fun t : ℝ ↦ max 0 t := fun h ↦ by
  have := h.dist_le_mul 1 0
  norm_num at this
  exact absurd this (not_le.2 (by exact_mod_cast hK))

end Examples

end TauCeti.Neuromanifold.MLPSpec
