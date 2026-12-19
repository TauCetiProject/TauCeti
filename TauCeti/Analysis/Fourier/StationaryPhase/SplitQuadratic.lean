/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Slice
import TauCeti.MeasureTheory.Integral.CompactlySupported

/-!
# Stationary phase for the split quadratic form

`TauCeti.exists_norm_integral_splitQuadratic_sub_le` is the leading-term stationary-phase
estimate for the split pairing `⟪y, x⟫` on `E × E`: for a Banach-valued amplitude `a` supported in
`closedBall 0 R`, with derivatives of order at most `dim E + 3` bounded by `S`,
`‖∫ 𝐞(-⟪y, x / s⟫) • a (x, y) - |s| ^ dim E • a (0, 0)‖ ≤ C * S * |s| ^ (dim E + 1)` for every
`s ≠ 0`, with `C` depending only on `R` (and `E`). The proof is partial Fourier inversion in the
second variable.

It feeds the complex quadratic model `TauCeti.exists_norm_integral_sum_sq_sub_le`, which reduces
the phase `∑ zᵢ²` on `ℂⁿ` to this split pairing.
-/

public section

open MeasureTheory Set
open scoped ContDiff FourierTransform Real RealInnerProductSpace

namespace TauCeti

universe u

variable {E : Type*} {V : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Leading-term stationary phase for the split pairing: for an amplitude `a` supported in
`closedBall 0 R` whose derivatives of order at most `dim E + 3` are bounded by `S`,
`∫ 𝐞(-⟪y, x / s⟫) • a (x, y)` differs from `|s| ^ dim E • a (0, 0)` by at most
`C * S * |s| ^ (dim E + 1)`, with `C` depending only on `R`. -/
theorem exists_norm_integral_splitQuadratic_sub_le (R : ℝ) :
    ∃ C : ℝ, ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
      [CompleteSpace V] (a : E × E → V) (S : ℝ),
      ContDiff ℝ (Module.finrank ℝ E + 3 : ℕ) a →
      tsupport a ⊆ Metric.closedBall 0 R →
      (∀ j ≤ Module.finrank ℝ E + 3, ∀ p, ‖iteratedFDeriv ℝ j a p‖ ≤ S) →
      ∀ s : ℝ, s ≠ 0 →
        ‖(∫ p, 𝐞 (-⟪p.2, s⁻¹ • p.1⟫) • a p) -
            |s| ^ Module.finrank ℝ E • a (0, 0)‖ ≤ C * S * |s| ^ (Module.finrank ℝ E + 1) := by
  let d := Module.finrank ℝ E
  let N := d + 2
  let weight (w : E) : ℝ := (1 + ‖w‖) ^ (-(d + 1 : ℝ))
  have hw : Integrable weight := integrable_one_add_norm (by dsimp [d]; linarith)
  let K := 2 ^ N * volume.real (Metric.closedBall (0 : E) R)
  refine ⟨K * ∫ w, weight w, ?_⟩
  intro V _ _ _ a S ha hc hS s hs
  have ha' : ContDiff ℝ N a := ha.of_le (by exact_mod_cast (show N ≤ d + 3 by omega))
  -- Fourier inversion in the second variable: the integral is `|s| ^ d ∫ g (s • w)`, compared
  -- with `∫ f = a (0, 0)` through the slice estimate `norm_fourier_slice_scaled_sub_le`.
  let f (w : E) : V := 𝓕 (fun y ↦ a (0, y)) w
  let g (x : E) : V := 𝓕 (fun y ↦ a (x, y)) (s⁻¹ • x)
  have hfi : Integrable f := integrable_fourier_slice_zero
    (show d < N by omega) ha' hc (fun j hj ↦ hS j (by omega))
  have hf : ∫ w, f w = a (0, 0) := by
    have hfcont : Continuous (fun y ↦ a (0, y)) :=
      ha.continuous.comp (continuous_const.prodMk continuous_id)
    have h := congrFun (hfcont.fourierInv_fourier_eq (integrable_slice ha.continuous hc 0) hfi) 0
    simpa [Real.fourierInv_eq, f] using h
  have hai : Integrable (fun p ↦ 𝐞 (-⟪p.2, s⁻¹ • p.1⟫) • a p) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (Real.continuous_fourierChar.comp (by fun_prop)).smul ha.continuous
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ?_
      exact (Function.support_smul_subset_right _ _).trans ((subset_tsupport a).trans hc)
  have hg : Integrable g := by
    simpa only [g, Real.fourier_eq] using hai.integral_prod_left
  have heq (w : E) : g (s • w) = 𝓕 (fun y ↦ a (s • w, y)) w := by
    -- Restate the goal with the local definitions unfolded.
    change 𝓕 (fun y ↦ a (s • w, y)) (s⁻¹ • s • w) = _
    rw [inv_smul_smul₀ hs]
  have hb (w : E) : ‖g (s • w) - f w‖ ≤ K * S * |s| * weight w := by
    rw [heq]
    exact norm_fourier_slice_scaled_sub_le ha hc hS s w
  calc
    _ = |s| ^ d * ‖∫ w, g (s • w) - f w‖ := by
      rw [Measure.volume_eq_prod, integral_prod _ hai]
      -- Restate the goal with the local definitions unfolded.
      change ‖(∫ x, g x) - |s| ^ d • a (0, 0)‖ = _
      rw [← hf, integral_sub (hg.comp_smul hs) hfi, Measure.integral_comp_smul, abs_inv, abs_pow]
      conv_rhs =>
        rw [← Real.norm_of_nonneg (show 0 ≤ |s| ^ d by positivity), ← norm_smul]
      rw [smul_sub, Real.norm_of_nonneg (show 0 ≤ |s| ^ d by positivity),
        smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr hs)), one_smul]
    _ ≤ |s| ^ d * (K * S * |s| * ∫ w, weight w) := by
      gcongr
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      exact integral_mono ((hg.comp_smul hs).sub hfi).norm (hw.const_mul _) hb
    _ = _ := by rw [pow_succ]; ring

end TauCeti
