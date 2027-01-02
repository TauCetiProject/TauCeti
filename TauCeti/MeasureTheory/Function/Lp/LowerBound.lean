/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Lower bounds for norms in `Lᵖ`

Let `μ` be a nonzero finite measure and `p ≠ 0`. A function whose norm is almost everywhere at least
`c` has `Lᵖ` norm at least `μ(Ω)^{1/p} c` (`MeasureTheory.Lp.le_norm_of_ae_le_norm`). This is the
counterpart of Mathlib's upper bound `MeasureTheory.Lp.norm_le_of_ae_bound`.

Postcomposition by a bounded-below semilinear map is bounded below on `Lᵖ` as well
(`ContinuousLinearMap.norm_le_mul_norm_compLp_of_antilipschitzWith`). If postcomposition
intertwines two functions with a bounded operator, this transfers its norm estimate to the
original functions (`ContinuousLinearMap.norm_le_mul_norm_of_compLp_eq`).
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory.Lp

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ≥0∞}

/-- **An almost everywhere lower bound of the norm bounds the `Lᵖ` norm from below.** If `c ≤ ‖f ω‖`
for almost every `ω`, and `μ` is a nonzero finite measure, then `μ(Ω)^{1/p} c ≤ ‖f‖` for every
`p ≠ 0`. For `p = ∞` the factor `μ(Ω)^{1/p}` is one, as it is on a probability space. -/
theorem le_norm_of_ae_le_norm [IsFiniteMeasure μ] [NeZero μ] (hp : p ≠ 0) {f : Lp E p μ} {c : ℝ}
    (hc : ∀ᵐ ω ∂μ, c ≤ ‖f ω‖) : measureUnivNNReal μ ^ p.toReal⁻¹ * c ≤ ‖f‖ := by
  have hle := TauCeti.mul_rpow_le_eLpNorm_of_ae_le hp .univ (NeZero.ne (μ Set.univ))
    (hc.mono fun ω hω _ ↦ (ENNReal.ofReal_le_ofReal hω).trans_eq (ofReal_norm (f ω)))
  have hμ : ENNReal.ofReal (measureUnivNNReal μ ^ p.toReal⁻¹) = μ Set.univ ^ (1 / p.toReal) := by
    simp [← ENNReal.ofReal_rpow_of_nonneg]
  rwa [Lp.norm_def, ← ENNReal.ofReal_le_iff_le_toReal (Lp.eLpNorm_ne_top f), mul_comm,
    ENNReal.ofReal_mul' (by positivity), hμ]

end MeasureTheory.Lp

namespace ContinuousLinearMap

open MeasureTheory

variable {Ω 𝕜 𝕜' E F : Type*} [MeasurableSpace Ω] [NontriviallyNormedField 𝕜]
  [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜' F]
  {μ : Measure Ω} {p : ℝ≥0∞}

/-- Postcomposition by an antilipschitz bounded semilinear map has the same lower norm bound
on Bochner spaces. -/
theorem norm_le_mul_norm_compLp_of_antilipschitzWith (J : E →SL[σ] F) {K : ℝ≥0}
    (hJ : AntilipschitzWith K J) (f : Lp E p μ) : ‖f‖ ≤ K * ‖J.compLp f‖ :=
  Lp.norm_le_mul_norm_of_ae_le_mul <| (J.coeFn_compLp f).mono fun ω hω ↦ by
    rw [hω]
    exact J.bound_of_antilipschitz hJ _

/-- If postcomposition by an antilipschitz semilinear map `J` sends `g` to `S (J.compLp f)`, then
the bound for `S` transfers to `g`, with the distortion factor `K * ‖J‖`. -/
theorem norm_le_mul_norm_of_compLp_eq {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (J : E →SL[σ] F) {K : ℝ≥0}
    (hJ : AntilipschitzWith K J) (S : Lp F p μ →L[𝕜'] Lp F q ν)
    {f : Lp E p μ} {g : Lp E q ν} (h : J.compLp g = S (J.compLp f)) :
    ‖g‖ ≤ K * ‖S‖ * ‖J‖ * ‖f‖ := by
  calc ‖g‖ ≤ K * ‖J.compLp g‖ := J.norm_le_mul_norm_compLp_of_antilipschitzWith hJ g
    _ = K * ‖S (J.compLp f)‖ := by rw [h]
    _ ≤ K * (‖S‖ * (‖J‖ * ‖f‖)) := by
      gcongr
      exact S.le_opNorm_of_le (J.norm_compLp_le f)
    _ = K * ‖S‖ * ‖J‖ * ‖f‖ := by ring

end ContinuousLinearMap
