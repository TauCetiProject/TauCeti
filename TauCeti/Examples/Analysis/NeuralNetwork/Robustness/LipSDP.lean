/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Robustness.LipSDP
public import TauCeti.Analysis.NeuralNetwork.Robustness.Margin
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A worked LipSDP certificate for a two-neuron ReLU network

Let `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` be the network with `W₁ = [[1, 0], [1, 1]]` and
`W₂ = [[1, -1], [0, 0]]` on the Euclidean plane. Its gap between the two logits is
`g x = relu (x 0) - relu (x 0 + x 1)`, and at `x₀ = (1, -1)` the logits are `(1, 0)`, so `f`
predicts the class `0` with margin `1`.

The per-pair LipSDP condition for the gap uses the LipSDP matrix of the single output row
`W₂ 0 - W₂ 1 = (1, -1)`, with the ReLU parameters `α = 0`, `β = 1`. At `ρ = 2` and weights
`t = (2, 1)` its Schur matrix is exactly `diag(1, 0)`, which has the rational `LDLᵀ` certificate
`L = 1`, `d = (1, 0)`. So the LipSDP matrix is positive semidefinite, the gap is `√2`-Lipschitz,
and the Lipschitz-margin certificate gives the open Euclidean ball of radius `1 / √2` about `x₀`.

The constant is sharp. On the region `x 0 < 0 < x 0 + x 1` the gap is `-(x 0 + x 1)`, whose
gradient `(-1, -1)` has length `√2`; so the gap is `K`-Lipschitz only for `√2 ≤ K`, and by
LipSDP soundness no `ρ < 2` is feasible for any weights.

## Main declarations

* `TauCeti.Examples.LipSDP.schur_eq_diagonal`: the Schur matrix at `ρ = 2`, `t = (2, 1)` is
  `diag(1, 0)`.
* `TauCeti.Examples.LipSDP.posSemidef_lipSDPMatrix`: the point `ρ = 2`, `t = (2, 1)` is feasible.
* `TauCeti.Examples.LipSDP.lipschitzWith_gap`: the gap is `√2`-Lipschitz.
* `TauCeti.Examples.LipSDP.sqrt_two_le_of_lipschitzWith_gap`: no smaller Lipschitz constant.
* `TauCeti.Examples.LipSDP.isLeast_setOf_posSemidef_lipSDPMatrix`: `2` is the least feasible
  `ρ`.
* `TauCeti.Examples.LipSDP.certifiedOn_ball`: the certificate on the ball of radius `1 / √2`.

## References

* M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas, *Efficient and accurate
  estimation of Lipschitz constants for deep neural networks*, NeurIPS 2019, arXiv:1906.04893.
* Y. Tsuzuku, I. Sato and M. Sugiyama, *Lipschitz-margin training: scalable certification of
  perturbation invariance for deep neural networks*, NeurIPS 2018, arXiv:1802.04034.
-/

public section

open Matrix Metric WithLp
open scoped NNReal

namespace TauCeti.Examples.LipSDP

/-- The Schur matrix `2 • T - W₂ᵀ W₂ - (β ^ 2 * ρ⁻¹) • T W₁ W₁ᵀ T` of the per-pair LipSDP
condition for the network with `W₁ = [[1, 0], [1, 1]]` and the output row `(1, -1)`, at `β = 1`,
`ρ = 2` and `T = diag(2, 1)`, is `diag(1, 0)`. -/
theorem schur_eq_diagonal :
    (2 : ℝ) • diagonal ![2, 1] -
        (replicateRow Unit ![(1 : ℝ), -1])ᵀ * replicateRow Unit ![(1 : ℝ), -1] -
        ((1 : ℝ) ^ 2 * 2⁻¹) •
          (diagonal ![(2 : ℝ), 1] * !![(1 : ℝ), 0; 1, 1] * !![(1 : ℝ), 0; 1, 1]ᵀ *
            diagonal ![(2 : ℝ), 1]) =
      diagonal ![1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]

/-- **A LipSDP certificate.** For the network with `W₁ = [[1, 0], [1, 1]]` and the output row
`(1, -1)` of the gap between its two logits, the point `ρ = 2`, `t = (2, 1)` of the LipSDP matrix
with the ReLU parameters `α = 0`, `β = 1` is feasible. -/
theorem posSemidef_lipSDPMatrix :
    (lipSDPMatrix !![(1 : ℝ), 0; 1, 1] (replicateRow Unit ![(1 : ℝ), -1]) 0 1 2
      ![2, 1]).PosSemidef := by
  rw [posSemidef_lipSDPMatrix_iff _ _ two_pos, schur_eq_diagonal]
  -- The rational `LDLᵀ` factorization `L = 1`, `d = (1, 0)` certifies `diag(1, 0)`.
  have hQ : (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℚ).PosSemidef :=
    posSemidef_iff_exists_LDL.2 ⟨1, ![1, 0], blockTriangular_one, fun _ ↦ one_apply_eq _,
      by simp [Pi.le_def, Fin.forall_fin_two], by simp⟩
  convert hQ.map_ratCast (F := ℝ) using 1
  simp [diagonal_map]

/-- The difference of the two rows of `W₂ = [[1, -1], [0, 0]]` is the output row `(1, -1)` of the
gap. -/
private theorem row_sub_row : !![(1 : ℝ), -1; 0, 0] 0 - !![(1 : ℝ), -1; 0, 0] 1 = ![1, -1] := by
  ext p
  fin_cases p <;> simp

/-- Every feasible point `(ρ, t)` of the LipSDP matrix for the output row `(1, -1)` makes the gap
of the network with `W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]` `√ρ`-Lipschitz. -/
private theorem lipschitzWith_gap_of_posSemidef {ρ : ℝ} {t : Fin 2 → ℝ}
    (hM : (lipSDPMatrix !![(1 : ℝ), 0; 1, 1] (replicateRow Unit ![(1 : ℝ), -1]) 0 1 ρ
      t).PosSemidef) :
    LipschitzWith (NNReal.sqrt ρ.toNNReal) fun x : EuclideanSpace ℝ (Fin 2) ↦
      (!![(1 : ℝ), -1; 0, 0] *ᵥ fun q ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) q)) 0 -
        (!![(1 : ℝ), -1; 0, 0] *ᵥ fun q ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) q)) 1 := by
  simpa only [add_zero] using lipschitzWith_gap_of_posSemidef_lipSDPMatrix slopeRestricted_relu
    (i := 0) (j := 1) (W₂ := !![(1 : ℝ), -1; 0, 0]) (row_sub_row ▸ hM) 0 0

/-- **The gap is `√2`-Lipschitz.** The gap `x ↦ f x 0 - f x 1` of the network
`f x = W₂ *ᵥ relu (W₁ *ᵥ x)` with `W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]` is
`√2`-Lipschitz on the Euclidean plane, by the per-pair LipSDP certificate at `ρ = 2`. -/
theorem lipschitzWith_gap :
    LipschitzWith (NNReal.sqrt 2) fun x : EuclideanSpace ℝ (Fin 2) ↦
      (!![(1 : ℝ), -1; 0, 0] *ᵥ fun q ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) q)) 0 -
        (!![(1 : ℝ), -1; 0, 0] *ᵥ fun q ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) q)) 1 := by
  simpa only [Real.toNNReal_ofNat] using lipschitzWith_gap_of_posSemidef posSemidef_lipSDPMatrix

/-- **The constant `√2` is sharp.** If the gap `x ↦ f x 0 - f x 1` of the network
`f x = W₂ *ᵥ relu (W₁ *ᵥ x)` with `W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]` is
`K`-Lipschitz on the Euclidean plane, then `√2 ≤ K`, so the constant of `lipschitzWith_gap` is
sharp. -/
theorem sqrt_two_le_of_lipschitzWith_gap {K : ℝ≥0}
    (hK : LipschitzWith K fun x : EuclideanSpace ℝ (Fin 2) ↦
      (!![(1 : ℝ), -1; 0, 0] *ᵥ fun q ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) q)) 0 -
        (!![(1 : ℝ), -1; 0, 0] *ᵥ fun q ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) q)) 1) :
    NNReal.sqrt 2 ≤ K := by
  -- On the region `x 0 ≤ 0 ≤ x 0 + x 1` the gap is `-(x 0 + x 1)`; the points `(-1, 3)` and
  -- `(-2, 2)` at distance `√2` have gaps `-2` and `0`.
  have h := hK.dist_le_mul (toLp 2 ![-1, 3]) (toLp 2 ![-2, 2])
  have hd : dist (toLp 2 ![(-1 : ℝ), 3]) (toLp 2 ![-2, 2]) = √2 := by
    rw [EuclideanSpace.dist_eq]
    norm_num [Fin.sum_univ_two, Real.dist_eq]
  rw [hd] at h
  norm_num [mulVec, dotProduct, Fin.sum_univ_two] at h
  rw [← NNReal.coe_le_coe, Real.coe_sqrt, NNReal.coe_ofNat]
  have h2 : (0 : ℝ) < √2 := by positivity
  nlinarith [Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]

/-- **The least feasible `ρ` is `2`.** For the network with `W₁ = [[1, 0], [1, 1]]` and the output
row `(1, -1)` of the gap between its two logits, with the ReLU parameters `α = 0`, `β = 1`, the
least `ρ` for which the LipSDP matrix is positive semidefinite for some weights `t` is `2`. -/
theorem isLeast_setOf_posSemidef_lipSDPMatrix :
    IsLeast {ρ : ℝ | ∃ t : Fin 2 → ℝ,
      (lipSDPMatrix !![(1 : ℝ), 0; 1, 1] (replicateRow Unit ![(1 : ℝ), -1]) 0 1 ρ t).PosSemidef}
      2 := by
  refine ⟨⟨_, posSemidef_lipSDPMatrix⟩, fun ρ ⟨t, hM⟩ ↦ ?_⟩
  have h2 := NNReal.sqrt_le_sqrt.1
    (sqrt_two_le_of_lipschitzWith_gap (lipschitzWith_gap_of_posSemidef hM))
  exact (Real.le_toNNReal_iff_coe_le' two_pos).1 h2

/-- **The LipSDP certified radius.** The network `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` with
`W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]` is certified with class `0` on the open
Euclidean ball of radius `1 / √2` about `(1, -1)`: its margin at the centre is `1` and its gap is
`√2`-Lipschitz, so the gap stays positive throughout the open ball. -/
theorem certifiedOn_ball :
    CertifiedOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        !![(1 : ℝ), -1; 0, 0] *ᵥ fun q ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) q))
      (ball (toLp 2 ![1, -1]) (1 / √2)) 0 := by
  refine certifiedOn_ball_of_lipschitzWith_gap (L := fun _ ↦ NNReal.sqrt 2)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) <;>
    obtain rfl := Fin.eq_one_of_ne_zero j hj
  · exact lipschitzWith_gap
  · norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [mulVec, dotProduct, Fin.sum_univ_two]

end TauCeti.Examples.LipSDP
