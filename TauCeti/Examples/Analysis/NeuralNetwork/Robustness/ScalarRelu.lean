/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.NeuralNetwork.Robustness.LipSDP.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum

/-!
# LipSDP for the scalar ReLU network

The one-hidden-layer network `f x = W₂ *ᵥ relu (W₁ *ᵥ x + b₁) + b₂` with
`W₁ = W₂ = 1 ∈ ℝ^{1 × 1}` and `b₁ = b₂ = 0` is the scalar rectifier `relu`: it is the
realization of the depth-two multilayer perceptron with all widths one and ReLU activation
(`TauCeti.Examples.ScalarRelu.realize_params`).

For the ReLU parameters `α = 0`, `β = 1`, the LipSDP matrix of this network at `ρ` and the
weight `t` of its hidden neuron is the `2 × 2` matrix `M(ρ, t) = [[ρ, -t], [-t, 2t - 1]]`. No
`ρ < 1` is feasible: by LipSDP soundness, a feasible point would make `relu` `√ρ`-Lipschitz, and
`relu` is not `K`-Lipschitz for any `K < 1`. The feasible points are exactly those with `ρ > 0`
and `t ^ 2 ≤ ρ (2t - 1)`, by the Schur form of the LipSDP condition. So `ρ` is feasible for some
weight exactly when `1 ≤ ρ`, and at `ρ = 1` the only feasible weight is `t = 1`, where
`M(1, 1) = [[1, -1], [-1, 1]]`. LipSDP soundness at this point shows that `relu` is
`1`-Lipschitz, and `1` is the least Lipschitz constant of `relu`: the best LipSDP constant
`√1 = 1` is sharp for this network.

## Main declarations

* `TauCeti.Examples.ScalarRelu.spec`, `TauCeti.Examples.ScalarRelu.params`: the network, as a
  multilayer perceptron, and `TauCeti.Examples.ScalarRelu.realize_params`: it realizes `relu`.
* `TauCeti.Examples.ScalarRelu.lipSDPMatrix_eq_fromBlocks`: the LipSDP matrix is
  `[[ρ, -t], [-t, 2t - 1]]`.
* `TauCeti.Examples.ScalarRelu.one_le_of_posSemidef_lipSDPMatrix`: no `ρ < 1` is feasible.
* `TauCeti.Examples.ScalarRelu.posSemidef_lipSDPMatrix_iff`: the feasible points.
* `TauCeti.Examples.ScalarRelu.exists_posSemidef_lipSDPMatrix_iff`: `ρ` is feasible exactly when
  `1 ≤ ρ`.
* `TauCeti.Examples.ScalarRelu.posSemidef_lipSDPMatrix_one_iff`: at `ρ = 1` the only feasible
  weight is `t = 1`.
* `TauCeti.Examples.ScalarRelu.lipschitzWith_realize_params`: LipSDP certifies that the network
  is `1`-Lipschitz, and `TauCeti.Examples.ScalarRelu.isLeast_setOf_lipschitzWith_realize_params`:
  `1` is its least Lipschitz constant.

## References

* M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas, *Efficient and accurate
  estimation of Lipschitz constants for deep neural networks*, NeurIPS 2019, arXiv:1906.04893,
  Theorem 1, eq. (10), p. 5, for the LipSDP matrix.
-/

public section

open Matrix WithLp
open scoped NNReal

namespace TauCeti.Examples.ScalarRelu

open Neuromanifold

/-- The ReLU specification of depth two with all widths one. It is spelled out as a reducible
structure so that its widths reduce to `1` in the types of inputs, parameters and outputs. -/
abbrev spec : MLPSpec ℝ 2 where
  width _ := 1
  activation _ t := max 0 t

/-- The parameters `W₁ = W₂ = 1`, with zero biases. -/
def params : spec.Parameters :=
  spec.zeroBias fun _ ↦ 1

/-- The hidden layer has the weight `1` and the bias `0`. -/
@[simp]
theorem params_zero : params 0 = (1, 0) := by
  simp [params]

/-- The output layer has the weight `1` and the bias `0`. -/
@[simp]
theorem params_one : params 1 = (1, 0) := by
  simp [params]

/-- The first layer, which produces the hidden layer, applies the rectifier. -/
@[simp]
theorem layerActivation_zero : spec.layerActivation 0 = fun t ↦ max 0 t := by
  rw [← Fin.castSucc_zero, spec.layerActivation_castSucc]

/-- **The network is the scalar rectifier.** The one-hidden-layer network with
`W₁ = W₂ = 1`, `b₁ = b₂ = 0` and ReLU activation maps `x` to `relu (x 0)`. -/
theorem realize_params (x : Fin 1 → ℝ) : spec.realize params x = fun _ ↦ max 0 (x 0) := by
  have h : spec.evalPrefix params x 1 = fun _ ↦ max 0 (x 0) := by
    rw [← Fin.succ_zero_eq_one, MLPSpec.evalPrefix_succ]
    ext p
    simp [Subsingleton.elim p 0]
  rw [MLPSpec.realize_succ]
  simp only [Fin.reduceLast, Fin.reduceCastSucc, h, params_one]
  ext p
  simp [Subsingleton.elim p 0]

/-- The network in the form `x ↦ W₂ *ᵥ σ (W₁ *ᵥ x + b₁) + b₂` used by the LipSDP certificate, with
`W₁ = W₂ = 1` and `b₁ = b₂ = 0`, is the realization of `spec` at `params`. -/
private theorem mulVec_relu_mulVec_eq_realize_params (x : Fin 1 → ℝ) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun q ↦ max 0 (((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x +
      0) q)) + 0 = spec.realize params x := by
  rw [realize_params]
  ext p
  simp [Subsingleton.elim p 0]

/-- **The LipSDP matrix of the scalar ReLU network.** For `W₁ = W₂ = 1` and the ReLU parameters
`α = 0`, `β = 1`, the LipSDP matrix at `ρ` and the hidden weight `t` is the block matrix
`[[ρ, -t 0], [-t 0, 2 * t 0 - 1]]` with `1 × 1` blocks. -/
theorem lipSDPMatrix_eq_fromBlocks (ρ : ℝ) (t : Fin 1 → ℝ) :
    lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ρ t =
      fromBlocks !![ρ] !![-t 0] !![-t 0] !![2 * t 0 - 1] := by
  rw [← fromBlocks_toBlocks (lipSDPMatrix _ _ _ _ _ _)]
  congr 1 <;> ext i j <;> simp [Subsingleton.elim i 0, Subsingleton.elim j 0]

/-- At `ρ = 1` and `t = 1` the LipSDP matrix of the scalar ReLU network is
`[[1, -1], [-1, 1]]`. -/
example :
    lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 1 =
      fromBlocks !![1] !![-1] !![-1] !![1] := by
  rw [lipSDPMatrix_eq_fromBlocks]
  norm_num

/-- **No `ρ < 1` is feasible.** If the LipSDP matrix of the scalar ReLU network is positive
semidefinite at `ρ` and `t`, then `1 ≤ ρ`: by LipSDP soundness the network, which is `relu`, would
otherwise be `K`-Lipschitz for some `K < 1`, yet it moves `0` to `1` when its input moves from `0`
to `1`. -/
theorem one_le_of_posSemidef_lipSDPMatrix {ρ : ℝ} {t : Fin 1 → ℝ}
    (hM : (lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ρ
      t).PosSemidef) :
    1 ≤ ρ := by
  simpa using sum_sub_sq_le_of_posSemidef_lipSDPMatrix slopeRestricted_relu hM 0 0 1 0

/-- **The feasible points of the scalar ReLU network.** For `W₁ = W₂ = 1` and the ReLU
parameters `α = 0`, `β = 1`, the LipSDP matrix at `ρ` and the hidden weight `t` is positive
semidefinite if and only if `0 < ρ` and `t 0 ^ 2 ≤ ρ * (2 * t 0 - 1)`. -/
theorem posSemidef_lipSDPMatrix_iff {ρ : ℝ} {t : Fin 1 → ℝ} :
    (lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ρ
      t).PosSemidef ↔ 0 < ρ ∧ t 0 ^ 2 ≤ ρ * (2 * t 0 - 1) := by
  -- Both sides force `0 < ρ`; then the Schur form reduces to the `1 × 1` matrix
  -- `2 * t 0 - 1 - ρ⁻¹ * t 0 ^ 2`.
  suffices h : ∀ hρ : 0 < ρ, ((lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ρ t).PosSemidef ↔ t 0 ^ 2 ≤ ρ * (2 * t 0 - 1)) by
    exact ⟨fun hM ↦ have hρ := one_pos.trans_le (one_le_of_posSemidef_lipSDPMatrix hM)
      ⟨hρ, (h hρ).1 hM⟩, fun ⟨hρ, ht⟩ ↦ (h hρ).2 ht⟩
  intro hρ
  have hS : (2 : ℝ) • diagonal t - (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 -
      ((1 : ℝ) ^ 2 * ρ⁻¹) • (diagonal t * 1 * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * diagonal t) =
      diagonal fun _ ↦ 2 * t 0 - 1 - ρ⁻¹ * t 0 ^ 2 := by
    ext i j
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0, sq]
  rw [TauCeti.posSemidef_lipSDPMatrix_iff _ _ hρ, hS, posSemidef_diagonal_iff]
  simp only [forall_const]
  rw [sub_nonneg, inv_mul_le_iff₀ hρ]

/-- At `ρ = 1` and `t = 1` the LipSDP matrix of the scalar ReLU network is positive
semidefinite. -/
example :
    (lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1
      1).PosSemidef :=
  posSemidef_lipSDPMatrix_iff.2 (by norm_num)

/-- **The feasible values of `ρ`.** For the scalar ReLU network, some hidden weight `t` makes the
LipSDP matrix at `ρ` positive semidefinite if and only if `1 ≤ ρ`. For `1 ≤ ρ` the weight
`t = ρ` works. -/
theorem exists_posSemidef_lipSDPMatrix_iff {ρ : ℝ} :
    (∃ t : Fin 1 → ℝ, (lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 ρ t).PosSemidef) ↔ 1 ≤ ρ := by
  refine ⟨fun ⟨_, hM⟩ ↦ one_le_of_posSemidef_lipSDPMatrix hM, fun hρ ↦
    ⟨fun _ ↦ ρ, posSemidef_lipSDPMatrix_iff.2 ⟨one_pos.trans_le hρ, ?_⟩⟩⟩
  nlinarith

/-- **The only feasible weight at `ρ = 1`.** For the scalar ReLU network, the LipSDP matrix at
`ρ = 1` is positive semidefinite exactly for the hidden weight `t = 1`. -/
theorem posSemidef_lipSDPMatrix_one_iff {t : Fin 1 → ℝ} :
    (lipSDPMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1
      t).PosSemidef ↔ t = 1 := by
  rw [posSemidef_lipSDPMatrix_iff, funext_iff, Fin.forall_fin_one, Pi.one_apply]
  constructor
  · rintro ⟨-, h⟩
    nlinarith
  · rintro h
    norm_num [h]

/-- **LipSDP certifies the scalar rectifier.** By LipSDP soundness at `ρ = 1`, `t = 1`, the scalar
ReLU network is `1`-Lipschitz on the Euclidean line. -/
theorem lipschitzWith_realize_params :
    LipschitzWith 1 fun x : EuclideanSpace ℝ (Fin 1) ↦ toLp 2 (spec.realize params x) := by
  have h := lipschitzWith_of_posSemidef_lipSDPMatrix slopeRestricted_relu
    (posSemidef_lipSDPMatrix_one_iff.2 rfl) 0 0
  simpa only [mulVec_relu_mulVec_eq_realize_params, Real.toNNReal_one, NNReal.sqrt_one] using h

/-- **The LipSDP constant is sharp.** The least `K` for which the scalar ReLU network is
`K`-Lipschitz on the Euclidean line is `1`, the square root of the least feasible `ρ`. -/
theorem isLeast_setOf_lipschitzWith_realize_params :
    IsLeast {K : ℝ≥0 | LipschitzWith K fun x : EuclideanSpace ℝ (Fin 1) ↦
      toLp 2 (spec.realize params x)} 1 := by
  refine ⟨lipschitzWith_realize_params, fun K hK ↦ ?_⟩
  -- The inputs `1` and `0` are at distance `1`, and so are their images `1` and `0`.
  have h := hK.dist_le_mul (toLp 2 1) (toLp 2 0)
  simp only [realize_params, EuclideanSpace.dist_eq, Fin.sum_univ_one] at h
  norm_num at h
  exact_mod_cast h

/-- **A vanishing output layer.** For `W₂ = 0`, all input weights `W₁`, biases, and activations
slope-restricted in `[α, β]`, the point `ρ = 0`, `t = 0` is feasible, since the LipSDP matrix
vanishes there, and LipSDP certifies the Lipschitz constant `√0 = 0`: the network is constant. -/
example {m n o : Type*} [Fintype m] [Fintype n] [Fintype o] [DecidableEq m] [DecidableEq n]
    (W₁ : Matrix m n ℝ) {α β : ℝ} {σ : ℝ → ℝ} (hσ : SlopeRestricted α β σ) (b₁ : m → ℝ)
    (b₂ : o → ℝ) :
    (lipSDPMatrix W₁ (0 : Matrix o m ℝ) α β 0 0).PosSemidef ∧
      LipschitzWith 0 fun x : EuclideanSpace ℝ n ↦
        toLp 2 ((0 : Matrix o m ℝ) *ᵥ (fun q ↦ σ ((W₁ *ᵥ x + b₁) q)) + b₂) := by
  have hM : (lipSDPMatrix W₁ (0 : Matrix o m ℝ) α β 0 0).PosSemidef := by
    rw [lipSDPMatrix_zero_zero_zero]
    exact .zero
  refine ⟨hM, ?_⟩
  simpa only [Real.toNNReal_zero, NNReal.sqrt_zero] using
    lipschitzWith_of_posSemidef_lipSDPMatrix hσ hM b₁ b₂

end TauCeti.Examples.ScalarRelu
