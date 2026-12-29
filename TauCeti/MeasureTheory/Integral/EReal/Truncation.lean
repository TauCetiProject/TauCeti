/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Data.EReal.Operations

/-!
# Truncated integrals of extended-real functions

For a function `K : γ → EReal`, a probability measure `μ` and a real level `a`, the integral of the
lower truncation `max K a` is written `↑(∫⁻ z, (K z - a).toENNReal ∂μ) + a`: the lower integral of
the part of `K` above `a`, plus `a`. This needs no integrability. It is monotone in `a`, it does not
depend on `a` below an almost sure lower bound of `K`, and when `K` is almost everywhere an
integrable real function `k`, its infimum over all levels is `∫ z, k z ∂μ`.
For finite measures the offset is `a * (μ Set.univ).toReal`; the corresponding evaluation
theorems use this mass correction, and the probability formulas are their special cases.

## Main statements

* `MeasureTheory.monotone_coe_lintegral_toENNReal_sub_add`: the truncated integral is monotone in
  the level.
* `MeasureTheory.coe_lintegral_toENNReal_sub_add_eq_of_ae_le`: below an almost sure lower bound,
  the truncated integral does not depend on the level.
* `MeasureTheory.iInf_coe_lintegral_toENNReal_sub_add_eq_of_ae_le`: the infimum over levels
  collapses to any level below an almost sure lower bound of `K`.
* `MeasureTheory.le_iInf_coe_lintegral_toENNReal_sub_add_of_ae_le`: an almost sure lower bound of
  `K` bounds the infimum of the truncated integrals from below.
* `MeasureTheory.iInf_coe_lintegral_toENNReal_sub_add_eq_top_of_atom`: an atom where `K = ⊤`
  forces the infimum to be `⊤`.
* `MeasureTheory.coe_lintegral_toENNReal_sub_add_mul_eq_integral_max`: for a finite measure and
  an integrable real function, the mass-corrected truncated integral is the integral of `max k a`.
* `MeasureTheory.iInf_coe_lintegral_toENNReal_sub_add_mul_eq_integral`: for a finite measure and
  an integrable real function, the infimum over the levels is the integral.
* `MeasureTheory.coe_lintegral_toENNReal_sub_add_eq_integral_max` and
  `MeasureTheory.iInf_coe_lintegral_toENNReal_sub_add_eq_integral` give the probability formulas.

## Implementation notes

These truncated integrals define both the weighted logarithmic energy
`TauCeti.Probability.logarithmicEnergy` of a confining potential on the real line, whose kernel is
bounded below, and the unweighted logarithmic energy
`MeasureTheory.ProbabilityMeasure.logarithmicEnergy`, whose kernel is not.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {γ : Type*} [MeasurableSpace γ] {μ : Measure γ}

/-- An atom `z₀` where `K z₀ = ⊤` forces the infimum of the truncated integrals to be `⊤`. -/
theorem iInf_coe_lintegral_toENNReal_sub_add_eq_top_of_atom [MeasurableSingletonClass γ]
    {K : γ → EReal} {z₀ : γ} (hz₀ : μ {z₀} ≠ 0) (hK : K z₀ = ⊤) :
    ⨅ a : ℝ, ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) + a = ⊤ := by
  refine iInf_eq_top.mpr fun a ↦ ?_
  have hint : ∫⁻ z, (K z - a).toENNReal ∂μ = ∞ := by
    refine top_unique ?_
    calc
      ∞ = ∫⁻ z in {z₀}, (K z - a).toENNReal ∂μ := by
        rw [lintegral_singleton, hK]
        simp [hz₀]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [hint, EReal.coe_ennreal_top, EReal.top_add_coe]

section Probability

variable [IsProbabilityMeasure μ]

variable (μ) in
/-- The truncated integral `↑(∫⁻ z, (K z - a).toENNReal ∂μ) + a` is monotone in the level `a`. -/
theorem monotone_coe_lintegral_toENNReal_sub_add (K : γ → EReal) :
    Monotone fun a : ℝ ↦ ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) + a := by
  intro a b hab
  dsimp only
  have hint : ∫⁻ z, (K z - a).toENNReal ∂μ ≤
      ∫⁻ z, (K z - b).toENNReal ∂μ + ENNReal.ofReal (b - a) := by
    refine (lintegral_mono fun z ↦ ?_).trans_eq (b := ∫⁻ z, (K z - b).toENNReal +
      ENNReal.ofReal (b - a) ∂μ) ?_
    · rw [EReal.sub_coe_eq_sub_coe_add (K z) a b, ← EReal.real_coe_toENNReal]
      exact EReal.toENNReal_add_le
    · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  calc
    _ ≤ (((∫⁻ z, (K z - b).toENNReal ∂μ) + ENNReal.ofReal (b - a) : ℝ≥0∞) : EReal) + a := by
      gcongr
      exact_mod_cast hint
    _ = _ := EReal.coe_ennreal_add_ofReal_sub_add _ hab

/-- Below an almost sure lower bound `b` of `K`, the truncated integral
`↑(∫⁻ z, (K z - a).toENNReal ∂μ) + a` does not depend on the level `a`. -/
theorem coe_lintegral_toENNReal_sub_add_eq_of_ae_le {K : γ → EReal} {a b : ℝ} (hab : a ≤ b)
    (hb : ∀ᵐ z ∂μ, (b : EReal) ≤ K z) :
    ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) + a =
      ((∫⁻ z, (K z - b).toENNReal ∂μ : ℝ≥0∞) : EReal) + b := by
  have hsub : ∀ᵐ z ∂μ, (K z - a).toENNReal = (K z - b).toENNReal + ENNReal.ofReal (b - a) := by
    filter_upwards [hb] with z hz
    rw [EReal.sub_coe_eq_sub_coe_add (K z) a b, EReal.toENNReal_add (EReal.sub_nonneg
      (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)) |>.mpr hz)
      (EReal.coe_nonneg.mpr (sub_nonneg.mpr hab)), EReal.real_coe_toENNReal]
  rw [lintegral_congr_ae hsub, lintegral_add_right _ measurable_const, lintegral_const,
    measure_univ, mul_one, EReal.coe_ennreal_add_ofReal_sub_add _ hab]

/-- When `K` is almost surely at least `a`, the infimum over all levels of the truncated integrals
`↑(∫⁻ z, (K z - b).toENNReal ∂μ) + b` collapses to the single level `a`. -/
theorem iInf_coe_lintegral_toENNReal_sub_add_eq_of_ae_le {K : γ → EReal} {a : ℝ}
    (ha : ∀ᵐ z ∂μ, (a : EReal) ≤ K z) :
    ⨅ b : ℝ, ((∫⁻ z, (K z - b).toENNReal ∂μ : ℝ≥0∞) : EReal) + b =
      ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) + a := by
  refine le_antisymm (iInf_le _ a) (le_iInf fun b ↦ ?_)
  rcases le_total b a with hba | hab
  · exact (coe_lintegral_toENNReal_sub_add_eq_of_ae_le hba ha).ge
  · exact monotone_coe_lintegral_toENNReal_sub_add _ _ hab

/-- An almost sure lower bound of `K` bounds the infimum of the truncated integrals from below. -/
theorem le_iInf_coe_lintegral_toENNReal_sub_add_of_ae_le {K : γ → EReal} {c : EReal}
    (hc : ∀ᵐ z ∂μ, c ≤ K z) :
    c ≤ ⨅ a : ℝ, ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) + a := by
  refine le_iInf fun a ↦ ?_
  rcases le_or_gt c a with hca | hac
  · exact hca.trans (le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _))
  · have hca : 0 ≤ c - a :=
      (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).mpr hac.le
    have hint : (c - a).toENNReal ≤ ∫⁻ z, (K z - a).toENNReal ∂μ := by
      calc
        (c - a).toENNReal = ∫⁻ _, (c - a).toENNReal ∂μ := by simp
        _ ≤ _ := lintegral_mono_ae <| hc.mono fun z hz ↦
          EReal.toENNReal_le_toENNReal (EReal.sub_le_sub hz le_rfl)
    calc
      c = ((c - a).toENNReal : EReal) + a := by rw [EReal.coe_toENNReal hca, EReal.sub_add_cancel]
      _ ≤ _ := by
        gcongr
        exact_mod_cast hint

end Probability

section Finite

variable [IsFiniteMeasure μ]

/-- When `K` is almost everywhere an integrable real function `k`, the truncated integral at the
level `a`, including the mass correction `a * (μ Set.univ).toReal`, is the integral of `max k a`. -/
theorem coe_lintegral_toENNReal_sub_add_mul_eq_integral_max {K : γ → EReal} {k : γ → ℝ}
    (hk : Integrable k μ) (hK : ∀ᵐ z ∂μ, K z = k z) (a : ℝ) :
    ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) +
      ((a * (μ Set.univ).toReal : ℝ) : EReal) = ((∫ z, max (k z) a ∂μ : ℝ) : EReal) := by
  have hmax : Integrable (fun z ↦ max (k z) a) μ := hk.sup (integrable_const a)
  have hsub : Integrable (fun z ↦ max (k z) a - a) μ := hmax.sub (integrable_const a)
  have hpt : ∀ᵐ z ∂μ, (K z - a).toENNReal = ENNReal.ofReal (max (k z) a - a) := by
    filter_upwards [hK] with z hz
    rw [hz, ← EReal.coe_sub, EReal.real_coe_toENNReal]
    rcases le_total (k z) a with h | h
    · rw [max_eq_right h, sub_self, ENNReal.ofReal_zero,
        ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h)]
    · rw [max_eq_left h]
  have hnn : 0 ≤ ∫ z, (max (k z) a - a) ∂μ :=
    integral_nonneg fun z ↦ sub_nonneg.mpr (le_max_right _ _)
  rw [lintegral_congr_ae hpt, ← ofReal_integral_eq_lintegral_ofReal hsub
    (.of_forall fun z ↦ sub_nonneg.mpr (le_max_right _ _)), EReal.coe_ennreal_ofReal,
    max_eq_left hnn, ← EReal.coe_add, integral_sub hmax (integrable_const a), integral_const,
    smul_eq_mul, measureReal_def, mul_comm, sub_add_cancel]

/-- When `K` is almost everywhere an integrable real function `k`, the infimum over all levels
`a` of the truncated integrals with mass correction `a * (μ Set.univ).toReal` is `∫ z, k z ∂μ`. -/
theorem iInf_coe_lintegral_toENNReal_sub_add_mul_eq_integral {K : γ → EReal} {k : γ → ℝ}
    (hk : Integrable k μ) (hK : ∀ᵐ z ∂μ, K z = k z) :
    ⨅ a : ℝ, ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) +
      ((a * (μ Set.univ).toReal : ℝ) : EReal) = ((∫ z, k z ∂μ : ℝ) : EReal) := by
  simp_rw [coe_lintegral_toENNReal_sub_add_mul_eq_integral_max hk hK]
  -- As `a → -∞`, `max k a` decreases to `k`, dominated by `|k|` once `a ≤ 0`.
  have hlim : Tendsto (fun a : ℝ ↦ ∫ z, max (k z) a ∂μ) atBot (𝓝 (∫ z, k z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖k z‖)
      (.of_forall fun a ↦ (hk.sup (integrable_const a)).aestronglyMeasurable)
      ((eventually_le_atBot 0).mono fun a ha ↦ .of_forall fun z ↦ ?_) hk.norm
      (.of_forall fun z ↦ tendsto_const_nhds.congr'
        ((eventually_le_atBot (k z)).mono fun a ha ↦ (max_eq_left ha).symm))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨(neg_abs_le _).trans (le_max_left _ _), max_le (le_abs_self _) (ha.trans (abs_nonneg _))⟩
  refine le_antisymm (ge_of_tendsto' ((continuous_coe_real_ereal.tendsto _).comp hlim)
    fun a ↦ iInf_le _ a) (le_iInf fun a ↦ EReal.coe_le_coe_iff.mpr ?_)
  exact integral_mono hk (hk.sup (integrable_const a)) fun z ↦ le_max_left _ _

end Finite

/-- For a probability measure, the truncated integral at level `a` is the integral of `max k a`. -/
theorem coe_lintegral_toENNReal_sub_add_eq_integral_max [IsProbabilityMeasure μ]
    {K : γ → EReal} {k : γ → ℝ} (hk : Integrable k μ) (hK : ∀ᵐ z ∂μ, K z = k z) (a : ℝ) :
    ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) + a =
      ((∫ z, max (k z) a ∂μ : ℝ) : EReal) := by
  simpa using coe_lintegral_toENNReal_sub_add_mul_eq_integral_max hk hK a

/-- For a probability measure and an almost everywhere integrable real kernel, the infimum of
lower-truncated integrals is the Bochner integral. -/
theorem iInf_coe_lintegral_toENNReal_sub_add_eq_integral [IsProbabilityMeasure μ]
    {K : γ → EReal} {k : γ → ℝ} (hk : Integrable k μ) (hK : ∀ᵐ z ∂μ, K z = k z) :
    ⨅ a : ℝ, ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) + a =
      ((∫ z, k z ∂μ : ℝ) : EReal) := by
  simpa using iInf_coe_lintegral_toENNReal_sub_add_mul_eq_integral hk hK

end MeasureTheory
