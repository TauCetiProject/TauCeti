/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Geometry.Neuromanifold.MLP.Linear
public import TauCeti.Geometry.Neuromanifold.MLP.Lipschitz
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Neuromanifold.Activation.Lipschitz

/-!
# The product bound on the Lipschitz constant of a multilayer perceptron

Let `A : MLPSpec 𝕜 L` be a multilayer perceptron whose hidden activations `σ_j` are
`K_j`-Lipschitz, with parameters `θ` made of weight matrices `W_i` and biases `b_i`. Each layer
`h ↦ σ (W_i h + b_i)` is the coordinatewise activation after an affine map, so it is Lipschitz
with constant the operator norm of `W_i` times the Lipschitz constant of its activation, which is
`1` for the output layer since it applies the identity.
Composing the layers, the realization `A.realize θ` is Lipschitz with constant
`∏ i, ‖W_i‖ * ∏ j, K_j`, whatever the biases. This holds in two norms:

* between Euclidean spaces over `ℝ` or `ℂ`, with the `ℓ²` operator norms `‖W_i‖₂`
  (`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_toLp_realize_prod`);
* between function types with their sup norms, with the `ℓ∞` operator norms
  `‖W_i‖_∞ = sup_p ∑_q ‖W_i p q‖`, the supremum of the row sums, which is `0` for a matrix with no
  rows (`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_realize_prod`).

Both are instances of `TauCeti.Neuromanifold.MLPSpec.lipschitzWith_realize_of_layer`, which
multiplies Lipschitz constants of the individual layers. There an extended pseudometric is chosen
once for each width and transported along an equivalence with the coordinate space of that width.

The product is not the least constant in general. For identity activations the realization is
affine, with linear part the weight product `W_L ⋯ W_1`, and its least Lipschitz constant is the
operator norm of that product
(`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_toLp_realize_iff_of_activation_eq_id` and
`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_realize_iff_of_activation_eq_id`). In depth two with
`W_2 = W_1ᴴ`, the conjugate transpose (the transpose for real weights), the two agree in `ℓ²`,
since `‖W_1ᴴ W_1‖₂ = ‖W_1‖₂²`.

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

section Activation

/-- If every hidden activation of `A` is `K j`-Lipschitz, the activation of layer `i` is
`C i`-Lipschitz for constants with `∏ i, C i = ∏ j, K j`: `C` extends `K` by `1` for the output
layer, which applies the identity. -/
private theorem exists_lipschitzWith_layerActivation {𝕜 : Type*} [PseudoEMetricSpace 𝕜]
    {A : MLPSpec 𝕜 L} {K : Fin (L - 1) → ℝ≥0} (hK : ∀ j, LipschitzWith (K j) (A.activation j)) :
    ∃ C : Fin L → ℝ≥0, (∀ i, LipschitzWith (C i) (A.layerActivation i)) ∧
      ∏ i, C i = ∏ j, K j := by
  cases L with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ L =>
    refine ⟨Fin.snoc K 1, fun i ↦ ?_, (Fin.prod_snoc _ _).trans (mul_one _)⟩
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, layerActivation_last]
      exact LipschitzWith.id
    | cast j =>
      rw [Fin.snoc_castSucc, layerActivation_castSucc]
      exact hK j

end Activation

section L2

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Product bound in `ℓ²`.** If every hidden activation `σ_j` of `A` is `K j`-Lipschitz, then
the realization of `A` between Euclidean spaces is Lipschitz with constant the product of the
`ℓ²` operator norms of the weight matrices times `∏ j, K j`. The constant does not depend on the
biases. -/
theorem lipschitzWith_toLp_realize_prod (A : MLPSpec 𝕜 L) (θ : A.Parameters)
    {K : Fin (L - 1) → ℝ≥0} (hK : ∀ j, LipschitzWith (K j) (A.activation j)) :
    LipschitzWith ((∏ i, ‖(θ i).1‖₊) * ∏ j, K j)
      fun x : EuclideanSpace 𝕜 (Fin (A.width 0)) ↦ WithLp.toLp 2 (A.realize θ (WithLp.ofLp x)) := by
  obtain ⟨C, hC, hprod⟩ := exists_lipschitzWith_layerActivation hK
  have hlayer (i : Fin L) : LipschitzWith (‖(θ i).1‖₊ * C i)
      fun y : EuclideanSpace 𝕜 (Fin (A.width i.castSucc)) ↦ WithLp.toLp 2
        ((Neuromanifold.activation (A.layerActivation i) () ∘ dense (θ i)) (WithLp.ofLp y)) := by
    rw [mul_comm]
    convert (lipschitzWith_withLpMap_activation (ι := Fin (A.width i.succ)) (p := ()) (q := 2)
      (hC i)).comp (lipschitzWith_l2_opNNNorm_mulVec_add (θ i).1 (θ i).2) using 1
    funext y
    simp only [Function.comp_apply, WithLp.map, dense_apply]
  rw [← hprod, ← Finset.prod_mul_distrib]
  simpa using lipschitzWith_realize_of_layer (E := fun d ↦ EuclideanSpace 𝕜 (Fin d))
    (fun d ↦ (WithLp.equiv 2 (Fin d → 𝕜)).symm) A θ hlayer

/-- **Least constant for identity activations, in `ℓ²`.** If every hidden activation of `A` is
the identity, then the realization of `A` between Euclidean spaces is `K`-Lipschitz exactly when
the `ℓ²` operator norm of the weight product `W_L ⋯ W_1` is at most `K`. -/
theorem lipschitzWith_toLp_realize_iff_of_activation_eq_id (A : MLPSpec 𝕜 L)
    (h : ∀ j, A.activation j = id) (θ : A.Parameters) {K : ℝ≥0} :
    LipschitzWith K
        (fun x : EuclideanSpace 𝕜 (Fin (A.width 0)) ↦ WithLp.toLp 2 (A.realize θ (WithLp.ofLp x))) ↔
      ‖A.weightProduct (fun i ↦ (θ i).1) (Fin.last L)‖₊ ≤ K := by
  rw [funext fun x ↦ congrArg (WithLp.toLp 2)
    (A.realize_eq_mulVec_add_of_activation_eq_id h θ (WithLp.ofLp x))]
  exact (l2_opNNNorm_le_iff_lipschitzWith_mulVec_add _ _).symm

end L2

section Linfty

open scoped Matrix.Norms.Operator

/-- **Product bound in `ℓ∞`.** If every hidden activation `σ_j` of `A` is `K j`-Lipschitz, then
the realization of `A`, between function types with their sup norms, is Lipschitz with constant
the product of the `ℓ∞` operator norms of the weight matrices times `∏ j, K j`. The `ℓ∞` operator
norm of `W` is the supremum `sup_p ∑_q ‖W p q‖` of its row sums, which is `0` when `W` has no
rows. The constant does not depend on the biases. -/
theorem lipschitzWith_realize_prod {𝕜 : Type*} [NonUnitalSeminormedRing 𝕜] (A : MLPSpec 𝕜 L)
    (θ : A.Parameters) {K : Fin (L - 1) → ℝ≥0} (hK : ∀ j, LipschitzWith (K j) (A.activation j)) :
    LipschitzWith ((∏ i, ‖(θ i).1‖₊) * ∏ j, K j) (A.realize θ) := by
  obtain ⟨C, hC, hprod⟩ := exists_lipschitzWith_layerActivation hK
  have hlayer (i : Fin L) : LipschitzWith (‖(θ i).1‖₊ * C i)
      (Neuromanifold.activation (A.layerActivation i) () ∘ dense (θ i)) := by
    rw [mul_comm, show dense (θ i) = fun y ↦ (θ i).1 *ᵥ y + (θ i).2 from funext (dense_apply _)]
    exact (lipschitzWith_activation (hC i)).comp
      (lipschitzWith_linfty_opNNNorm_mulVec_add (θ i).1 (θ i).2)
  rw [← hprod, ← Finset.prod_mul_distrib]
  simpa only [Equiv.refl_symm, Equiv.refl_apply] using
    lipschitzWith_realize_of_layer (E := fun d ↦ Fin d → 𝕜) (fun d ↦ Equiv.refl (Fin d → 𝕜)) A θ
      (C := fun i ↦ ‖(θ i).1‖₊ * C i)
      (by simpa only [Equiv.refl_symm, Equiv.refl_apply] using hlayer)

/-- **Least constant for identity activations, in `ℓ∞`.** If every hidden activation of `A` is
the identity, then the realization of `A`, between function types with their sup norms, is
`K`-Lipschitz exactly when the `ℓ∞` operator norm of the weight product `W_L ⋯ W_1` is at most
`K`. -/
theorem lipschitzWith_realize_iff_of_activation_eq_id {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] (A : MLPSpec 𝕜 L) (h : ∀ j, A.activation j = id) (θ : A.Parameters)
    {K : ℝ≥0} :
    LipschitzWith K (A.realize θ) ↔ ‖A.weightProduct (fun i ↦ (θ i).1) (Fin.last L)‖₊ ≤ K := by
  rw [funext (A.realize_eq_mulVec_add_of_activation_eq_id h θ)]
  exact (linfty_opNNNorm_le_iff_lipschitzWith_mulVec_add _ _).symm

end Linfty

/-! ### Examples -/

section Examples

section L2

open scoped Matrix.Norms.L2Operator

/-- In depth one the product constant `‖W₁‖₂` is the least Lipschitz constant. -/
example {𝕜 : Type*} [RCLike 𝕜] (A : MLPSpec 𝕜 1) (θ : A.Parameters) (K : ℝ≥0) :
    LipschitzWith K (fun x : EuclideanSpace 𝕜 (Fin (A.width 0)) ↦
      WithLp.toLp 2 (A.realize θ (WithLp.ofLp x))) ↔ ∏ i, ‖(θ i).1‖₊ ≤ K := by
  rw [lipschitzWith_toLp_realize_iff_of_activation_eq_id A (fun j ↦ j.elim0),
    show Fin.last 1 = (0 : Fin 1).succ from rfl, weightProduct_succ]
  simp

/-- In depth two with identity activation, the least Lipschitz constant is `‖W₂ W₁‖₂`. For
`W₂ = W₁ᴴ = Wᴴ`, the conjugate transpose (the transpose for real weights), it is
`‖Wᴴ W‖₂ = ‖Wᴴ‖₂ ‖W‖₂`, the product constant. -/
example {𝕜 n h : Type*} [RCLike 𝕜] [Fintype n] [Fintype h] [DecidableEq n] [DecidableEq h]
    (W : Matrix h n 𝕜) : ‖Wᴴ * W‖₊ = ‖Wᴴ‖₊ * ‖W‖₊ := by
  rw [l2_opNNNorm_conjTranspose_mul_self, l2_opNNNorm_conjTranspose]

end L2

end Examples

end TauCeti.Neuromanifold.MLPSpec
