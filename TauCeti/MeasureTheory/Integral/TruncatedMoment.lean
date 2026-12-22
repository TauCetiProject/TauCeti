/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Lebesgue.Truncation

/-!
# Truncated moments

Multiplying a squared norm by `min (c * ‖f x‖) 1` gives an integrable weight when `f` has a
finite second moment and `c ≥ 0`. Its integral tends to zero as `c` tends to zero from above.

For a real integrable function `g`, the excess `∫ (|g| - K)⁺` of `|g|` over a level `K` tends to
zero as `K → ∞`. Since `|g| ≤ (|g| - K)⁺ + K`, it controls the integral of `|g ∘ φ|` over a set
`B` by `∫ (|g| - K)⁺ + K P(B)` when `φ` carries `P` to the law of `g`: the integrals of a fixed
law over sets of vanishing mass are uniformly small.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory.Integrable

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E] {μ : Measure α}
  {f : α → E}

private theorem norm_sq_mul_min_mul_one_le {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    ‖r ^ 2 * min (c * r) 1‖ ≤ r ^ 2 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _) (min_le_right _ _)

/-- For a nonnegative scale, the truncated squared norm is integrable when the squared norm is
integrable. -/
theorem norm_sq_mul_min_mul_one (h : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 * min (c * ‖f x‖) 1) μ := by
  have hm : AEMeasurable (fun x ↦ ‖f x‖) μ := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using h.aemeasurable.sqrt
  exact h.mono' (h.aestronglyMeasurable.mul
    ((aemeasurable_const.mul hm).min aemeasurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ norm_sq_mul_min_mul_one_le (norm_nonneg (f x)) hc)

/-- The integral of the truncated squared norm tends to zero as the nonnegative scale tends
to zero. Integrability of the squared norm suffices. -/
theorem tendsto_integral_norm_sq_mul_min_mul_one (h : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    Tendsto (fun c : ℝ ↦ ∫ x, ‖f x‖ ^ 2 * min (c * ‖f x‖) 1 ∂μ)
      (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  have hc : ∀ᶠ c : ℝ in 𝓝[Set.Ici 0] 0, 0 ≤ c := self_mem_nhdsWithin
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (f := fun _ ↦ (0 : ℝ))
    (fun x ↦ ‖f x‖ ^ 2)
    (hc.mono fun _ hc' ↦ (h.norm_sq_mul_min_mul_one hc').aestronglyMeasurable)
    (hc.mono fun _ hc' ↦ Eventually.of_forall fun x ↦
      norm_sq_mul_min_mul_one_le (norm_nonneg (f x)) hc') h
    (Eventually.of_forall fun x ↦ by
      have ht := (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun c : ℝ ↦ c) (𝓝[Set.Ici 0] 0) (𝓝 0))
      simpa using ((ht.mul_const ‖f x‖).min (tendsto_const_nhds (x := (1 : ℝ)))).const_mul
        (‖f x‖ ^ 2))
  simpa using hlim

end MeasureTheory.Integrable

namespace MeasureTheory

/-- **Excess over a level.** The excess `∫ (|g| - K)⁺` of an integrable real function `g` over
the level `K` tends to zero as `K → ∞`. -/
theorem Integrable.tendsto_integral_max_abs_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) :
    Tendsto (fun K : ℝ ↦ ∫ x, max (|g x| - K) 0 ∂μ) atTop (𝓝 0) := by
  -- For `K ≥ 0` this is the real form of the Lebesgue excess of `|g|` over the level `K`.
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    ((TauCeti.tendsto_lintegral_tsub_atTop hg.abs.lintegral_lt_top.ne).comp
      Real.tendsto_toNNReal_atTop)
  rw [ENNReal.toReal_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with K hK
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ max (|g x| - K) 0)
    (.of_forall fun _ ↦ le_max_right _ _)
    ((hg.abs.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)]
  refine congrArg ENNReal.toReal (lintegral_congr fun x ↦ ?_)
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, ENNReal.ofReal_sub _ hK,
    ENNReal.ofNNReal_toNNReal]

/-- **Integral over a set, bounded by the excess over a level.** If `φ` carries a finite measure
`P` to `ν` and `g` is `ν`-integrable, then the integral of `|g ∘ φ|` over a set `B` is at most
the excess `∫ (|g| - K)⁺ dν` of `|g|` over the level `K` plus `K` times the mass of `B`. -/
theorem MeasurePreserving.setIntegral_abs_comp_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure α} {φ : Ω → α}
    (hφ : MeasurePreserving φ P ν) {g : α → ℝ} (hg : Integrable g ν) (B : Set Ω) (K : ℝ) :
    ∫ x in B, |g (φ x)| ∂P ≤ ∫ y, max (|g y| - K) 0 ∂ν + K * P.real B := by
  have : IsFiniteMeasure ν := hφ.map_eq ▸ inferInstance
  have hgφ : Integrable (fun x ↦ g (φ x)) P := hφ.integrable_comp_of_integrable hg
  have hex : Integrable (fun y ↦ max (|g y| - K) 0) ν :=
    (hg.abs.sub (integrable_const K)).sup (integrable_zero _ _ _)
  have hexφ : Integrable (fun x ↦ max (|g (φ x)| - K) 0) P :=
    hφ.integrable_comp_of_integrable hex
  calc ∫ x in B, |g (φ x)| ∂P
      ≤ ∫ x in B, (max (|g (φ x)| - K) 0 + K) ∂P :=
        setIntegral_mono hgφ.abs.integrableOn (hexφ.add (integrable_const K)).integrableOn
          fun x ↦ by linarith [le_max_left (|g (φ x)| - K) 0]
    _ = ∫ x in B, max (|g (φ x)| - K) 0 ∂P + K * P.real B := by
        rw [integral_add hexφ.integrableOn (integrable_const K), setIntegral_const, smul_eq_mul,
          mul_comm]
    _ ≤ ∫ x, max (|g (φ x)| - K) 0 ∂P + K * P.real B :=
        add_le_add_left (setIntegral_le_integral hexφ (.of_forall fun x ↦ le_max_right _ _)) _
    _ = ∫ y, max (|g y| - K) 0 ∂ν + K * P.real B := by
        rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable
          (by rw [hφ.map_eq]; exact hex.aestronglyMeasurable)]

end MeasureTheory
