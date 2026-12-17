/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# `L¹` convergence from uniform convergence on a set carrying the differences

Let `f i → g` uniformly on a measurable set `K` of finite measure, and suppose that eventually
`f i = g` off `K`. Then `∫_{s i} ‖f i - g‖ → 0` for every family of sets `s i`
(`TendstoUniformlyOn.tendsto_setIntegral_norm_sub_of_eqOn_compl`): the integrand is at most
`sup_K ‖f i - g‖` on `K` and vanishes off it, so the integral is at most
`μ(K) sup_K ‖f i - g‖`, whatever the domain of integration.

The sets `s i` may vary with `i`. This is the form needed when the domain of integration is
rescaled with the index, as for dilated slices of currents, whose disc of integration, read in
undilated coordinates, grows while the integrand stays carried by a fixed compact set.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
  {l : Filter ι} {f : ι → X → F} {g : X → F} {K : Set X}

/-- **`L¹` convergence from uniform convergence on a set carrying the differences.** If `f i → g`
uniformly on a measurable set `K` of finite measure and eventually `f i = g` off `K`, then
`∫_{s i} ‖f i - g‖ → 0` for every family of sets `s i`. -/
theorem TendstoUniformlyOn.tendsto_setIntegral_norm_sub_of_eqOn_compl
    (h : TendstoUniformlyOn f g l K) (hK : MeasurableSet K) (hμK : μ K ≠ ∞)
    (hf : ∀ᶠ i in l, EqOn (f i) g Kᶜ) (s : ι → Set X) :
    Tendsto (fun i ↦ ∫ x in s i, ‖f i x - g x‖ ∂μ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set δ := ε / (2 * (μ.real K + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h δ hδ, hf] with i hi hfi
  -- The integrand is at most `δ` on `K` and vanishes off `K`.
  have hle (x : X) : ‖f i x - g x‖ ≤ K.indicator (fun _ ↦ δ) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, ← dist_eq_norm, dist_comm]
      exact (hi x hx).le
    · rw [indicator_of_notMem hx, hfi hx, sub_self, norm_zero]
  have hint : Integrable (K.indicator fun _ ↦ δ) μ :=
    (integrable_indicator_iff hK).2 (integrableOn_const hμK)
  have hbound : ∫ x in s i, ‖f i x - g x‖ ∂μ ≤ μ.real K * δ := calc
    ∫ x in s i, ‖f i x - g x‖ ∂μ ≤ ∫ x in s i, K.indicator (fun _ ↦ δ) x ∂μ :=
      integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint.integrableOn
        (.of_forall hle)
    _ ≤ ∫ x, K.indicator (fun _ ↦ δ) x ∂μ :=
      setIntegral_le_integral hint (.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ hδ.le) _)
    _ = μ.real K * δ := by rw [integral_indicator_const _ hK, smul_eq_mul]
  have hlt : μ.real K * δ < ε := by
    have hK₀ : 0 ≤ μ.real K := measureReal_nonneg
    rw [show μ.real K * δ = ε * (μ.real K / (2 * (μ.real K + 1))) by ring]
    exact mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).2 (by linarith))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hbound.trans_lt hlt
