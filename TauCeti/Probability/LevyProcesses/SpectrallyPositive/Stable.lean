/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.LogLaplace
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.IntegrableExpMul
import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.InfinitelyDivisible.Stable
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.PathLaw
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet
import TauCeti.Probability.LevyProcesses.Triplet

/-!
# The spectrally positive stable Lévy process

For `1 < α ≤ 2`, the **spectrally positive `α`-stable Lévy process** is the spectrally positive Lévy
process `X` with Laplace exponent `ψ(s) = s ^ α`, that is `E e^{-s X_t} = e^{t s ^ α}` for
`s, t ≥ 0` (`TauCeti.IsStableSpectrallyPositive`). For `α = 2`, `X 1` has the normal law `N(0, 2)`,
so `X` has the law of `√2` times a standard Brownian motion. Through its height process, it codes
the genealogy of the `α`-stable continuous-state branching process (Duquesne and Le Gall).

This file proves:

* `TauCeti.isStableSpectrallyPositive_iff`: for `1 < α ≤ 2`, a Lévy process is spectrally positive
  `α`-stable if and only if `X 1` has Nolan's stable law `S₀(α, 1, s_α, m_α)`, with the scale
  `s_α = (-cos (π α / 2)) ^ (1 / α)` (`TauCeti.Probability.stableScale`) and the location
  `m_α = s_α tan (π α / 2)` (`TauCeti.Probability.stableLocation`);
* `TauCeti.IsStableSpectrallyPositive.logLaplaceRightInv_eq`: the right inverse of the Laplace
  exponent is `Φ(q) = q ^ (1 / α)`;
* `TauCeti.IsStableSpectrallyPositive.map_eq_stableMeasure`: `X t` has the law of
  `t ^ (1 / α) X 1`;
* `TauCeti.IsStableSpectrallyPositive.map_eq_withDensity`: for `t > 0`, `X t` has the density
  `p_t(y) = t ^ (-1 / α) p_1(t ^ (-1 / α) y)` (`TauCeti.Probability.stableDensity`);
* `TauCeti.IsStableSpectrallyPositive.map_scale`: **self-similarity**, for `c > 0` the process
  `t ↦ c ^ (-1 / α) X (c t)` has the law of `X`;
* `TauCeti.existsUnique_isStableSpectrallyPositive`: there is exactly one law on the Skorokhod space
  `D([0, ∞); ℝ)` under which the coordinate process is spectrally positive `α`-stable.

A law on `ℝ` is determined by its Laplace exponent on `(0, ∞)`
(`TauCeti.Measure.ext_of_eqOn_logLaplace`), and the law of a Lévy process by the law of `X 1`
(`TauCeti.IsLevyProcessInLaw.map_path_eq`), so the exponent `s ^ α` determines the law of `X`.
Conversely, the Lévy measure of `S₀(α, 1, s_α, m_α)` is carried by `(0, ∞)`, and for `α > 1` its
small jumps are not summable, so a Lévy process with this law at time `1` has no negative jumps and
is not a subordinator.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV, Lecture Notes in Math. 2078, Springer,
  2013, (6)–(7), p. 546.
* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer, 2020,
  chapter 1.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, §1.1.
* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, chapters VII and VIII (for the dual process `-X`).
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {α : ℝ}

/-- A real process `X` on `(Ω, P)` is a **spectrally positive `α`-stable Lévy process** when it is
a spectrally positive Lévy process with Laplace exponent `ψ(s) = s ^ α`: `E e^{-s X 1} = e^{s ^ α}`
for every `s ≥ 0`. For `1 < α ≤ 2` these are the Lévy processes with `X 1 ∼ S₀(α, 1, s_α, m_α)`
(`TauCeti.isStableSpectrallyPositive_iff`). -/
structure IsStableSpectrallyPositive (α : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- The process is a spectrally positive Lévy process. -/
  isSpectrallyPositive : IsSpectrallyPositive X P
  /-- Its Laplace exponent is `s ↦ s ^ α` on `[0, ∞)`. -/
  logLaplace_eq : ∀ s, 0 ≤ s → logLaplace (P.map (X 1)) s = s ^ α

namespace IsStableSpectrallyPositive

variable (hX : IsStableSpectrallyPositive α X P)
include hX

/-- A spectrally positive stable process is a Lévy process. -/
theorem isLevyProcess : IsLevyProcess X P :=
  hX.isSpectrallyPositive.isLevyProcess

/-- **The Laplace exponent at time `t`**: `E e^{-s X t} = e^{t s ^ α}` for `s, t ≥ 0`. -/
theorem logLaplace_map (t : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    logLaplace (P.map (X t)) s = t * s ^ α := by
  obtain ⟨T, hT⟩ := hX.isLevyProcess.exists_hasLevyTriplet
  have h1 := (hX.isSpectrallyPositive.logLaplace_map_eq hT 1 hs).2
  rw [(hX.isSpectrallyPositive.logLaplace_map_eq hT t hs).2, ← hX.logLaplace_eq s hs, h1,
    NNReal.coe_one, one_mul]

/-- The index of a spectrally positive stable process is nonzero: `ψ(0) = 0`, while `0 ^ 0 = 1`. -/
private theorem ne_zero : α ≠ 0 := by
  rintro rfl
  have := hX.isLevyProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X 1)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.isLevyProcess.aemeasurable 1)).2 ‹_›
  simpa using hX.logLaplace_eq 0 le_rfl

/-- **The right inverse of the Laplace exponent** is `Φ(q) = q ^ (1 / α)` for `q ≥ 0`. -/
theorem logLaplaceRightInv_eq {q : ℝ} (hq : 0 ≤ q) :
    logLaplaceRightInv (P.map (X 1)) q = q ^ α⁻¹ := by
  have hset : {s | 0 ≤ s ∧ logLaplace (P.map (X 1)) s = q} = {q ^ α⁻¹} := by
    ext s
    refine ⟨fun ⟨hs, hsq⟩ ↦ ?_, fun hs ↦ ?_⟩
    · rw [hX.logLaplace_eq s hs] at hsq
      exact Real.rpow_left_injOn hX.ne_zero hs (Real.rpow_nonneg hq _)
        (by dsimp only; rw [hsq, Real.rpow_inv_rpow hq hX.ne_zero])
    · rw [mem_singleton_iff.1 hs]
      exact ⟨Real.rpow_nonneg hq _, by
        rw [hX.logLaplace_eq _ (Real.rpow_nonneg hq _), Real.rpow_inv_rpow hq hX.ne_zero]⟩
  rw [logLaplaceRightInv_def, hset, csSup_singleton]

/-- **The law at time `t`.** For `1 < α ≤ 2`, `X t` has the law `S₀(α, 1, t^{1/α} s_α, t^{1/α} m_α)`
of `t ^ (1 / α) X 1`. At `t = 0` this is the point mass at `0`. -/
theorem map_eq_stableMeasure (hα : α ∈ Ioc 1 2) (t : ℝ≥0) :
    P.map (X t) = stableMeasure α 1 (Real.toNNReal ((t : ℝ) ^ α⁻¹) * stableScale α)
      ((t : ℝ) ^ α⁻¹ * stableLocation α) := by
  have := hX.isLevyProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.isLevyProcess.aemeasurable t)).2 ‹_›
  have := isProbabilityMeasure_stableMeasure (β := 1) ⟨zero_lt_one.trans hα.1, hα.2⟩
    (by simp) (Real.toNNReal ((t : ℝ) ^ α⁻¹) * stableScale α) ((t : ℝ) ^ α⁻¹ * stableLocation α)
  refine Measure.ext_of_eqOn_logLaplace
    (fun s hs ↦ hX.isSpectrallyPositive.integrable_exp_neg_mul_map t hs.le)
    (fun s hs ↦ integrable_exp_mul_stableMeasure abs_one _ _ (by linarith)) fun s hs ↦ ?_
  have hS1 := stableS1Location_rpow_inv_mul_stableScale t.coe_nonneg α 0
  rw [zero_add] at hS1
  have hscale : ((Real.toNNReal ((t : ℝ) ^ α⁻¹) * stableScale α : ℝ≥0) / stableScale α : ℝ) ^ α =
      t := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
      mul_div_cancel_right₀ _ (coe_stableScale_pos hα).ne',
      Real.rpow_inv_rpow t.coe_nonneg (zero_lt_one.trans hα.1).ne']
  rw [hX.logLaplace_map t (le_of_lt hs), logLaplace_def,
    cgf_id_stableMeasure_one_skew hα _ _ (le_of_lt hs), hscale, hS1, mul_zero, sub_zero]

/-- **The density at time `t`.** For `1 < α ≤ 2` and `t > 0`, `X t` has the density
`p_t(y) = t ^ (-1 / α) p_1(t ^ (-1 / α) y)`, where `p_1` is the density of `S₀(α, 1, s_α, m_α)`. -/
theorem map_eq_withDensity (hα : α ∈ Ioc 1 2) {t : ℝ≥0} (ht : 0 < t) :
    P.map (X t) = volume.withDensity fun y ↦ ENNReal.ofReal (stableDensity α t y) := by
  have hs : 0 < Real.toNNReal ((t : ℝ) ^ α⁻¹) * stableScale α :=
    mul_pos (Real.toNNReal_pos.2 (Real.rpow_pos_of_pos ht _)) (stableScale_pos hα)
  rw [hX.map_eq_stableMeasure hα t, stableMeasure_eq_withDensity_ofReal α 1 hs]
  congr with y
  rw [← zero_add ((t : ℝ) ^ α⁻¹ * stableLocation α),
    stablePDFReal_rpow_inv_mul_stableScale t.coe_nonneg α 0 y, sub_zero]

/-- **Self-similarity.** For `c > 0`, the process `t ↦ c ^ (-1 / α) X (c t)` has the law of `X`. -/
theorem map_scale {c : ℝ≥0} (hc : 0 < c) :
    P.map (fun ω t ↦ (c : ℝ) ^ (-1 / α) * X (c * t) ω) = P.map (fun ω t ↦ X t ω) := by
  have hL := hX.isLevyProcess.toIsLevyProcessInLaw
  have := hL.isProbabilityMeasure
  set b : ℝ := (c : ℝ) ^ (-1 / α)
  have hb : 0 ≤ b := by positivity
  have hbα : b ^ α = (c : ℝ)⁻¹ := by
    rw [← Real.rpow_mul c.coe_nonneg, div_mul_cancel₀ _ hX.ne_zero, Real.rpow_neg_one]
  have hY : IsLevyProcessInLaw (fun t ω ↦ b * X (c * t) ω) P := by
    simpa using (hL.comp_mul_left c).affine 0 b
  refine hY.map_path_eq hL ?_
  -- The value at time `1` is `b X c`, whose Laplace exponent is `c (b s) ^ α = s ^ α`.
  have hmeas : AEMeasurable (fun ω ↦ b * X (c * 1) ω) P := (hL.aemeasurable _).const_mul b
  have : IsProbabilityMeasure (P.map (fun ω ↦ b * X (c * 1) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas).2 ‹_›
  have : IsProbabilityMeasure (P.map (X 1)) :=
    (Measure.isProbabilityMeasure_map_iff (hL.aemeasurable 1)).2 ‹_›
  refine Measure.ext_of_eqOn_logLaplace (fun s hs ↦ ?_)
    (fun s hs ↦ hX.isSpectrallyPositive.integrable_exp_neg_mul_map 1 hs.le) fun s hs ↦ ?_
  · rw [integrable_map_measure (by fun_prop) hmeas]
    simpa [Function.comp_def, mul_assoc] using
      hX.isSpectrallyPositive.integrable_exp_neg_mul c (mul_nonneg hs.le hb)
  · have hbs := hX.logLaplace_map c (mul_nonneg hb hs.le)
    rw [logLaplace_eq_log_mgf, mgf_id_map (hL.aemeasurable _)] at hbs
    rw [logLaplace_eq_log_mgf, mgf_id_map hmeas, mgf_const_mul, mul_one, ← neg_mul_eq_mul_neg, hbs,
      hX.logLaplace_eq s hs.le, Real.mul_rpow hb hs.le, hbα, ← mul_assoc,
      mul_inv_cancel₀ (NNReal.coe_pos.2 hc).ne', one_mul]

end IsStableSpectrallyPositive

/-- **The spectrally positive stable process through its law at time one.** For `1 < α ≤ 2`, a
Lévy process `X` is spectrally positive `α`-stable if and only if `X 1` has the stable law
`S₀(α, 1, s_α, m_α)`. -/
theorem isStableSpectrallyPositive_iff (hα : α ∈ Ioc 1 2) (hX : IsLevyProcess X P) :
    IsStableSpectrallyPositive α X P ↔
      P.map (X 1) = stableMeasure α 1 (stableScale α) (stableLocation α) := by
  refine ⟨fun h ↦ by simpa using h.map_eq_stableMeasure hα 1, fun h ↦ ⟨?_, fun s hs ↦ ?_⟩⟩
  · obtain ⟨T, hT⟩ := hX.exists_hasLevyTriplet
    have hT' := h ▸ hT
    -- The Lévy measure of `S₀(α, 1, s_α, m_α)` is carried by `[0, ∞)`.
    have hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x := by
      rw [hT'.levyMeasure_of_stableMeasure]
      refine Measure.ae_smul_measure ?_ _
      filter_upwards [ae_mul_nonpos_stableLevyMeasure (α := α) (t := -1) abs_one (by norm_num)]
        with x hx
      linarith
    refine (isSpectrallyPositive_iff hX hT).2 ⟨by simpa [ae_iff, Iio_def] using hν, ?_⟩
    rintro ⟨hσ, hint, -⟩
    -- For `α > 1` the small jumps are not summable, so `X` is not a subordinator.
    refine not_lt.2 hα.1.le ((hT'.gaussVar_eq_zero_and_lintegral_lt_top_iff_of_stableMeasure
      (stableScale_pos hα).ne').1 ⟨hσ, lt_of_eq_of_lt (lintegral_congr_ae ?_) hint.2⟩)
    filter_upwards [hν] with x hx
    rw [abs_of_nonneg hx, Real.eNorm_of_nonneg (le_min zero_le_one hx)]
  · rw [h, logLaplace_def, cgf_id_stableMeasure_stableScale hα hs]

/-- **The law of the spectrally positive stable process on the Skorokhod space.** For
`1 < α ≤ 2`, there is exactly one measure on `D([0, ∞); ℝ)` under which the coordinate process is
spectrally positive `α`-stable. -/
theorem existsUnique_isStableSpectrallyPositive (hα : α ∈ Ioc 1 2) :
    ∃! Q : Measure (Cadlag ℝ), IsStableSpectrallyPositive α (fun t x ↦ x t) Q := by
  have hID := (isStableLawWithIndex_stableMeasure ⟨zero_lt_one.trans hα.1, hα.2⟩ (β := 1)
    (by simp) (stableScale_pos hα) (stableLocation α)).isStableLaw.isInfinitelyDivisible
  obtain ⟨Q, hQ, huniq⟩ := hID.existsUnique_levyLaw
  exact ⟨Q, (isStableSpectrallyPositive_iff hα hQ.1).2 hQ.2, fun Q' hQ' ↦
    huniq Q' ⟨hQ'.isLevyProcess, (isStableSpectrallyPositive_iff hα hQ'.isLevyProcess).1 hQ'⟩⟩

end TauCeti
