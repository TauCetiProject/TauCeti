/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Data.EReal.Operations

/-!
# Truncated integrals of extended-real functions

For a function `K : γ → EReal`, a measure `μ` and a real level `a`, the truncated integral uses
`↑(∫⁻ z, (K z - a).toENNReal ∂μ) + a * μ.univ.toReal`: the lower integral of the part of `K`
above `a`, plus `a` weighted by the total mass. For finite `μ` and an integrable real function
agreeing with `K` almost everywhere, this is the integral of `max K a`.
The infimum over all levels needs no integrability, vanishes for the zero measure, and scales
linearly with the measure. For a probability measure, it is monotone in `a`, does not depend on `a`
below an almost sure lower bound of `K`, and when `K` is almost everywhere an integrable real
function `k`, its infimum over all levels is `∫ z, k z ∂μ`.

## Main definitions

* `MeasureTheory.truncatedIntegral K μ`: the infimum over levels of the lower-truncated integrals.

## Main statements

* `MeasureTheory.truncatedIntegral_dirac`: the truncated integral against a point mass is the
  value of the kernel at that point.
* `MeasureTheory.truncatedIntegral_smul_measure`: scaling the measure scales the truncated
  integral, with the zero measure giving zero.
* `MeasureTheory.truncatedIntegral_eq_integral`: for a finite measure and an integrable real
  representative, the truncated integral agrees with the Bochner integral.
* `MeasureTheory.truncatedIntegral_eq_lintegral`: for a finite measure and an almost everywhere
  nonnegative kernel, the truncated integral agrees with the lower integral.
* `MeasureTheory.truncatedIntegral_eq_top_of_atom`: an atom where `K = ⊤` forces the truncated
  integral to be `⊤`.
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
* `MeasureTheory.coe_lintegral_toENNReal_sub_add_eq_integral_max`: for an integrable real
  function, the truncated integral at a level `a` is the integral of `max k a`.
* `MeasureTheory.iInf_coe_lintegral_toENNReal_sub_add_eq_integral`: for an integrable real
  function, the infimum over the levels is the integral.

## Implementation notes

These truncated integrals define both the weighted logarithmic energy
`TauCeti.Probability.logarithmicEnergy` of a confining potential on the real line, whose kernel is
bounded below, and the unweighted logarithmic energy
`MeasureTheory.ProbabilityMeasure.logarithmicEnergy`, whose kernel is not.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {γ : Type*} [MeasurableSpace γ] {μ : Measure γ}

/-- The mass-weighted integral of an extended-real kernel, defined through its lower truncations.
For a finite measure and an integrable real function agreeing with the kernel almost everywhere,
this agrees with the Bochner integral.
For an infinite measure, the total-mass offset vanishes because `(μ Set.univ).toReal = 0`, so this
construction need not agree with an ordinary integral. The mass weighting makes the zero measure
have integral zero and makes scaling the measure scale the integral. -/
def truncatedIntegral (K : γ → EReal) (μ : Measure γ) : EReal :=
  ⨅ a : ℝ, ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) +
    ((a * (μ Set.univ).toReal : ℝ) : EReal)

/-- The defining formula of `MeasureTheory.truncatedIntegral`. -/
theorem truncatedIntegral_def (K : γ → EReal) (μ : Measure γ) :
    truncatedIntegral K μ = ⨅ a : ℝ, ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) +
      ((a * (μ Set.univ).toReal : ℝ) : EReal) := (rfl)

/-- The truncated integral against the zero measure is zero. -/
@[simp]
theorem truncatedIntegral_zero_measure (K : γ → EReal) :
    truncatedIntegral K (0 : Measure γ) = 0 := by
  simp [truncatedIntegral_def]

/-- Scaling a measure by a nonnegative real scales its truncated integral. -/
@[simp]
theorem truncatedIntegral_smul_measure (K : γ → EReal) (μ : Measure γ) (c : ℝ≥0) :
    truncatedIntegral K (c • μ) = ((c : ℝ) : EReal) * truncatedIntegral K μ := by
  by_cases hc0 : c = 0
  · simp [hc0, truncatedIntegral_def]
  have hc : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
  have hlint (a : ℝ) : (∫⁻ z, (K z - a).toENNReal ∂c • μ) =
      (c : ℝ≥0∞) * ∫⁻ z, (K z - a).toENNReal ∂μ := by
    rw [lintegral_smul_measure]
    exact ENNReal.smul_def _ _
  have hmass : ((c • μ) Set.univ).toReal = (c : ℝ) * (μ Set.univ).toReal := by
    exact measureReal_nnreal_smul_apply (μ := μ) (s := Set.univ) c
  simp only [truncatedIntegral_def, hlint, hmass, EReal.coe_ennreal_mul,
    EReal.coe_nnreal_eq_coe_real]
  rw [EReal.mul_iInf (EReal.coe_pos.mpr hc) (EReal.coe_ne_top _)]
  apply iInf_congr
  intro a
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc.le)
    (EReal.coe_ne_top _)]
  congr 1
  rw [← EReal.coe_mul]
  congr 1
  ring

/-- An atom `z₀` where `K z₀ = ⊤` makes the lower integral of `K` above every level infinite. -/
private theorem lintegral_toENNReal_sub_eq_top_of_atom [MeasurableSingletonClass γ]
    {K : γ → EReal} {z₀ : γ} (hz₀ : μ {z₀} ≠ 0) (hK : K z₀ = ⊤) (a : ℝ) :
    ∫⁻ z, (K z - a).toENNReal ∂μ = ∞ := by
  refine top_unique ?_
  calc
    ∞ = ∫⁻ z in {z₀}, (K z - a).toENNReal ∂μ := by
      rw [lintegral_singleton, hK]
      simp [hz₀]
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- An atom `z₀` where `K z₀ = ⊤` forces the truncated integral to be `⊤`. -/
theorem truncatedIntegral_eq_top_of_atom [MeasurableSingletonClass γ]
    {K : γ → EReal} {z₀ : γ} (hz₀ : μ {z₀} ≠ 0) (hK : K z₀ = ⊤) :
    truncatedIntegral K μ = ⊤ := by
  rw [truncatedIntegral_def]
  refine iInf_eq_top.mpr fun a ↦ ?_
  rw [lintegral_toENNReal_sub_eq_top_of_atom hz₀ hK, EReal.coe_ennreal_top, EReal.top_add_coe]

/-- An atom `z₀` where `K z₀ = ⊤` forces the infimum of the truncated integrals to be `⊤`. -/
theorem iInf_coe_lintegral_toENNReal_sub_add_eq_top_of_atom [MeasurableSingletonClass γ]
    {K : γ → EReal} {z₀ : γ} (hz₀ : μ {z₀} ≠ 0) (hK : K z₀ = ⊤) :
    ⨅ a : ℝ, ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) + a = ⊤ := by
  refine iInf_eq_top.mpr fun a ↦ ?_
  rw [lintegral_toENNReal_sub_eq_top_of_atom hz₀ hK, EReal.coe_ennreal_top, EReal.top_add_coe]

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

/-- The truncated integral against a point mass is the kernel value at that point. -/
@[simp]
theorem truncatedIntegral_dirac [MeasurableSingletonClass γ] (K : γ → EReal) (z : γ) :
    truncatedIntegral K (Measure.dirac z) = K z := by
  simp only [truncatedIntegral_def, measure_univ, ENNReal.toReal_one, mul_one]
  induction h : K z using EReal.rec with
  | bot =>
      simp only [lintegral_dirac, h, EReal.bot_sub, EReal.toENNReal_bot, EReal.coe_ennreal_zero,
        zero_add]
      rw [iInf, EReal.range_coe_eq_Ioo, csInf_Ioo bot_lt_top]
  | coe r =>
      rw [iInf_coe_lintegral_toENNReal_sub_add_eq_of_ae_le (a := r)
        (by rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr h.ge), lintegral_dirac, h]
      simp
  | top => simp [lintegral_dirac, h]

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

/-- When `K` is almost everywhere an integrable real function `k`, the truncated integral at the
level `a` is the integral of `max k a`. -/
theorem coe_lintegral_toENNReal_sub_add_eq_integral_max {K : γ → EReal} {k : γ → ℝ}
    (hk : Integrable k μ) (hK : ∀ᵐ z ∂μ, K z = k z) (a : ℝ) :
    ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) + a = ((∫ z, max (k z) a ∂μ : ℝ) : EReal) := by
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
    probReal_univ, one_smul, sub_add_cancel]

/-- When `K` is almost everywhere an integrable real function `k`, the infimum over all levels
`a` of the truncated integrals `↑(∫⁻ z, (K z - a).toENNReal ∂μ) + a` is `∫ z, k z ∂μ`. -/
theorem iInf_coe_lintegral_toENNReal_sub_add_eq_integral {K : γ → EReal} {k : γ → ℝ}
    (hk : Integrable k μ) (hK : ∀ᵐ z ∂μ, K z = k z) :
    ⨅ a : ℝ, ((∫⁻ z, (K z - a).toENNReal ∂μ : ℝ≥0∞) : EReal) + a = ((∫ z, k z ∂μ : ℝ) : EReal) := by
  simp_rw [coe_lintegral_toENNReal_sub_add_eq_integral_max hk hK]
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

end Probability

/-- A nonzero finite measure and some probability measure are multiples of each other. -/
private theorem exists_isProbabilityMeasure_eq_smul (μ : Measure γ) [IsFiniteMeasure μ]
    [NeZero μ] : ∃ (c : ℝ≥0) (ν : Measure γ), IsProbabilityMeasure ν ∧ μ = c • ν ∧ ν = c⁻¹ • μ := by
  have := Measure.nonempty_of_neZero μ
  let ν : FiniteMeasure γ := ⟨μ, inferInstance⟩
  have hν : ν ≠ 0 := by
    intro hν
    apply NeZero.ne μ
    simpa [ν] using congrArg FiniteMeasure.toMeasure hν
  refine ⟨ν.mass, ν.normalize, ν.normalize.property, ?_, ?_⟩
  · simpa [ν] using congrArg FiniteMeasure.toMeasure ν.self_eq_mass_smul_normalize
  · simpa [ν] using ν.toMeasure_normalize_eq_of_ne_zero hν

/-- For a finite measure, the truncated integral of an extended-real function with an integrable
real representative almost everywhere is the Bochner integral of that representative. -/
theorem truncatedIntegral_eq_integral [IsFiniteMeasure μ] {K : γ → EReal} {k : γ → ℝ}
    (hk : Integrable k μ) (hK : ∀ᵐ z ∂μ, K z = k z) :
    truncatedIntegral K μ = ((∫ z, k z ∂μ : ℝ) : EReal) := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · simp
  obtain ⟨c, ν, _, hμν, hνμ⟩ := exists_isProbabilityMeasure_eq_smul μ
  have hkν : Integrable k ν := by
    rw [hνμ]
    exact hk.smul_measure_nnreal
  have hKν : ∀ᵐ z ∂ν, K z = k z := by
    rw [hνμ]
    exact Measure.ae_smul_measure hK _
  have htrunc : truncatedIntegral K ν = ((∫ z, k z ∂ν : ℝ) : EReal) := by
    simpa [truncatedIntegral_def] using
      iInf_coe_lintegral_toENNReal_sub_add_eq_integral hkν hKν
  rw [hμν, truncatedIntegral_smul_measure, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul, EReal.coe_mul, htrunc]

/-- For a finite measure, the truncated integral of an almost everywhere nonnegative
extended-real function is its lower integral. -/
theorem truncatedIntegral_eq_lintegral [IsFiniteMeasure μ] {K : γ → EReal}
    (hK : ∀ᵐ z ∂μ, 0 ≤ K z) :
    truncatedIntegral K μ = ((∫⁻ z, (K z).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · simp
  obtain ⟨c, ν, _, hμν, hνμ⟩ := exists_isProbabilityMeasure_eq_smul μ
  have hKν : ∀ᵐ z ∂ν, ((0 : ℝ) : EReal) ≤ K z := by
    rw [hνμ]
    exact Measure.ae_smul_measure (by simpa using hK) _
  have htrunc : truncatedIntegral K ν = ((∫⁻ z, (K z).toENNReal ∂ν : ℝ≥0∞) : EReal) := by
    simpa [truncatedIntegral_def] using iInf_coe_lintegral_toENNReal_sub_add_eq_of_ae_le hKν
  rw [hμν, truncatedIntegral_smul_measure, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    EReal.coe_ennreal_mul, EReal.coe_nnreal_eq_coe_real, htrunc]

end MeasureTheory
