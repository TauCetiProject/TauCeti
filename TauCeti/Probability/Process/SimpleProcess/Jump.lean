/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Jump.SqSum
public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.Probability.Process.SimpleProcess.NormalForm

/-!
# The jumps of the elementary integral

Let `V` be a simple process, `X` a process with left limits and `B` a continuous bilinear map. The
jumps of the elementary integral `V ●[B] X` are those of `X` transformed by `V`:
`Δ(V ●[B] X)_s = B(V_s, ΔX_s)`. The left value of a path is that of
`MeasureTheory.leftLimProcess`, so that on `ℕ` this is a statement about increments.

Consequently, when the sums of the squared jumps of the integrator are finite at all times, the
squared jumps of the integral are controlled by their real-valued sum `J = jumpSqSumReal X`: over
every set `S` of times, `∑_{s ∈ S} ‖Δ(V ●[B] X)_s‖² ≤ ‖B‖² ∫_S ‖V‖² dJ`. The set `{s | s < τ}` of
the times strictly before a random time `τ` gives the jump term in the control processes of
square-integrable martingales.

## Main statements

* `TauCeti.SimpleProcess.integral_sub_leftLimProcess_integral`: the jump formula.
* `TauCeti.SimpleProcess.tsum_eNorm_integral_sub_leftLimProcess_sq_le`: the bound for the squared
  jumps of the integral by an integral against the sum of the squared jumps of the integrator.

## Provenance

Both results have prior formalizations by Rémy Degenne in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0. The jump formula
`integral_sub_leftLimProcess_integral` is `jump_integral` in
`BrownianMotion/StochasticIntegral/ElementaryIntegralJump.lean`. The proof here is different: that
file writes the integral as a finite sum and takes the jump of each term, while here the formula
follows from the left limit of the integral. The bound
`tsum_eNorm_integral_sub_leftLimProcess_sq_le` is a step in the proof of
`IsLocallySquareIntegrable.isControlProcess` in
`BrownianMotion/SemimartingaleIntegral/MartingaleControl.lean`, for the times strictly before a
random time. Here it is stated for an arbitrary set of times, with the same argument.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §23.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {ω : Ω}

/-- **The jumps of the elementary integral.** If the path of `X` at `ω` has a left limit at `t`, the
jump of `V ●[B] X` at `t` is the height of `V` at `t` paired with the jump of `X`. -/
theorem integral_sub_leftLimProcess_integral (V : SimpleProcess E 𝓕) {t : ι}
    (hX : ∃ l, Tendsto (X · ω) (𝓝[<] t) (𝓝 l)) :
    (V ●[B] X) t ω - leftLimProcess (V ●[B] X) t ω =
      B (V t ω) (X t ω - leftLimProcess X t ω) := by
  by_cases ht : IsMin t
  · simp [leftLimProcess_of_isMin ht]
  rw [leftLimProcess_eq_of_tendsto ht
    (V.tendsto_coe_Iio_atTop_integral (B := B) (tendsto_coe_Iio_leftLimProcess hX)),
    sub_sub_cancel]

variable [CompactIccSpace ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]

/-- **The squared jumps of the elementary integral** over a set `S` of times are bounded by the
integral of `‖B‖² ‖V‖²` over `S` against the sum of the squared jumps of the integrator. Here the
path of `X` at `ω` has a left limit at the times of `S` and its sums of squared jumps are finite at
all times. -/
theorem tsum_eNorm_integral_sub_leftLimProcess_sq_le (V : SimpleProcess E 𝓕) {S : Set ι}
    (hX : ∀ s ∈ S, ∃ l, Tendsto (X · ω) (𝓝[<] s) (𝓝 l)) (h : ∀ u, jumpSqSum X u ω ≠ ∞) :
    ∑' s : S, ‖(V ●[B] X) s ω - leftLimProcess (V ●[B] X) s ω‖ₑ ^ 2 ≤
      ‖B‖ₑ ^ 2 * ∫⁻ s in S, ‖V s ω‖ₑ ^ 2 ∂stieltjesMeasureOfMono (jumpSqSumReal X · ω) := by
  rw [setLIntegral_stieltjesMeasureOfMono_jumpSqSumReal h, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun s ↦ ?_
  rw [V.integral_sub_leftLimProcess_integral (hX s s.property), ← mul_pow, ← mul_pow]
  gcongr
  rw [mul_comm ‖X s ω - leftLimProcess X s ω‖ₑ, ← mul_assoc]
  exact B.le_opENorm₂ _ _

end TauCeti.SimpleProcess
