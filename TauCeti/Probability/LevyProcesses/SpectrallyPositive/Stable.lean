/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.LogLaplace
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.LogLaplace
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Support
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.PathLaw
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet
import TauCeti.Probability.LevyProcesses.Subordinator
import TauCeti.Probability.Moments.LaplaceDeterminacy.Interior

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
* `TauCeti.IsStableSpectrallyPositive.gaussVar_eq_zero`: below index two the Gaussian variance
  vanishes;
* `TauCeti.IsStableSpectrallyPositive.levyMeasure_eq`: the Lévy density on the positive half-line
  is `x ^ (-(α + 1)) / Γ(-α)`, vanishing at index two;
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
Conversely, the Lévy measure of `S₀(α, 1, s_α, m_α)` is carried by `(0, ∞)`, and the law
itself has full support. Thus a Lévy process with this marginal has no negative jumps and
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

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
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
  rw [hX.isSpectrallyPositive.logLaplace_map t hs, hX.logLaplace_eq s hs]

/-- The index of a spectrally positive stable process is nonzero: `ψ(0) = 0`, while `0 ^ 0 = 1`. -/
private theorem ne_zero : α ≠ 0 := by
  rintro rfl
  have := hX.isLevyProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X 1)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.isLevyProcess.aemeasurable 1)).2 ‹_›
  simpa using hX.logLaplace_eq 0 le_rfl

/-- **The right inverse of the Laplace exponent** is `Φ(q) = q ^ (1 / α)` for `q ≥ 0`. -/
theorem logLaplaceRightInv_eq {q : ℝ} (hq : 0 ≤ q) :
    logLaplaceRightInv (P.map (X 1)) q = q ^ α⁻¹ :=
  logLaplaceRightInv_of_eq_rpow hX.ne_zero hX.logLaplace_eq hq

/-- At positive times the rescaled marginal `t ^ (-1 / α) X_t` has the law of `X₁`. -/
theorem map_const_mul {t : ℝ≥0} (ht : 0 < t) :
    P.map (fun ω ↦ (t : ℝ) ^ (-1 / α) * X t ω) = P.map (X 1) := by
  have hL := hX.isLevyProcess
  have := hL.isProbabilityMeasure
  have hmgf (u : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) : mgf (X u) P (-s) = Real.exp (u * s ^ α) := by
    rw [← hX.logLaplace_map u hs, logLaplace_eq_log_mgf, mgf_id_map (hL.aemeasurable u),
      Real.exp_log (mgf_pos (hX.isSpectrallyPositive.integrable_exp_neg_mul u hs))]
  symm
  apply Measure.ext_of_mgf_of_mem_interior (c := -1)
  · refine interior_maximal ?_ isOpen_Iio (mem_Iio.mpr (neg_one_lt_zero : (-1 : ℝ) < 0))
    intro s hs
    simpa only [integrableExpSet, mem_ofPred_eq, neg_neg, id_eq] using
      hX.isSpectrallyPositive.integrable_exp_neg_mul_map 1 (neg_nonneg.mpr (mem_Iio.mp hs).le)
  filter_upwards [gt_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0)] with s hs
  have hs' := neg_nonneg.mpr hs.le
  have ht' := NNReal.coe_pos.2 ht
  have hm := (hL.measurable t).const_mul ((t : ℝ) ^ (-1 / α))
  have hpow : ((t : ℝ) ^ (-1 / α)) ^ α = (t : ℝ)⁻¹ := by
    rw [neg_div, one_div, Real.rpow_neg_eq_inv_rpow, Real.rpow_inv_rpow (by positivity) hX.ne_zero]
  rw [mgf_id_map (hL.aemeasurable 1), mgf_id_map hm.aemeasurable, mgf_const_mul,
    ← neg_neg s, mul_neg, hmgf 1 hs', hmgf t (by positivity),
    Real.mul_rpow (by positivity) hs', hpow, mul_inv_cancel_left₀ ht'.ne',
    NNReal.coe_one, one_mul]

/-- **Self-similarity.** For `c > 0`, the process `t ↦ c ^ (-1 / α) X (c t)` has the law of `X`. -/
theorem map_scale {c : ℝ≥0} (hc : 0 < c) :
    P.map (fun ω t ↦ (c : ℝ) ^ (-1 / α) * X (c * t) ω) = P.map (fun ω t ↦ X t ω) :=
  hX.isLevyProcess.map_path_scale (hX.map_const_mul hc)

end IsStableSpectrallyPositive

/-- A Lévy process whose marginal at time one has full positive skewness, positive scale and
index at least one is spectrally positive, for any location parameter. -/
theorem IsLevyProcess.isSpectrallyPositive_of_map_one_eq_stableMeasure
    (hX : IsLevyProcess X P) (hα : 1 ≤ α) {s : ℝ≥0} (hs : 0 < s) {m : ℝ}
    (h : P.map (X 1) = stableMeasure α 1 s m) : IsSpectrallyPositive X P where
  isLevyProcess := hX
  ae_leftLim_le := by
    obtain ⟨T, hT⟩ := hX.exists_hasLevyTriplet
    rw [hX.ae_forall_leftLim_le_iff hT]
    rw [h] at hT
    have hpos : ∀ᵐ x ∂stableLevyMeasure α 1, 0 ≤ x := by
      simpa using ae_mul_nonpos_stableLevyMeasure (α := α) (t := -1) abs_one (by norm_num)
    have hzero : stableLevyMeasure α 1 (Iio 0) = 0 := by simpa [ae_iff, Iio_def] using hpos
    rw [hT.levyMeasure_of_stableMeasure, smul_apply, hzero, smul_zero]
  not_ae_monotone := by
    rw [hX.ae_monotone_iff_map_eval_Iio_zero_eq_zero one_ne_zero, h]
    have hprob : IsProbabilityMeasure (stableMeasure α 1 s m) := by
      rw [← h]
      exact (Measure.isProbabilityMeasure_map_iff (hX.aemeasurable 1)).2 hX.isProbabilityMeasure
    have hα2 := (isProbabilityMeasure_stableMeasure_iff.1 hprob).1.2
    have hmem : (-1 : ℝ) ∈ (stableMeasure α 1 s m).support := by
      rw [support_stableMeasure_of_one_le ⟨hα, hα2⟩ (by simp) hs]
      exact mem_univ _
    exact ((Measure.mem_support_iff_forall _).mp hmem _ (Iio_mem_nhds neg_one_lt_zero)).ne'

/-- **The spectrally positive stable process through its law at time one.** For `1 < α ≤ 2`, a
Lévy process `X` is spectrally positive `α`-stable if and only if `X 1` has the stable law
`S₀(α, 1, s_α, m_α)`. -/
theorem isStableSpectrallyPositive_iff (hα : α ∈ Ioc 1 2) (hX : IsLevyProcess X P) :
    IsStableSpectrallyPositive α X P ↔
      P.map (X 1) = stableMeasure α 1 (stableScale α) (stableLocation α) := by
  refine ⟨fun h ↦ (eq_stableMeasure_iff_logLaplace hα).2 fun s hs ↦ h.logLaplace_eq s hs.le,
    fun h ↦ ⟨hX.isSpectrallyPositive_of_map_one_eq_stableMeasure
      hα.1.le (stableScale_pos hα) h, ?_⟩⟩
  intro s hs
  rw [h, logLaplace_def, cgf_id_stableMeasure_stableScale hα hs]

namespace IsStableSpectrallyPositive

/-- Below index two the triplet of the time-one law has no Gaussian component. -/
theorem gaussVar_eq_zero (hX : IsStableSpectrallyPositive α X P) (hα : α ∈ Ioo 1 2)
    {T : LevyTriplet}
    (hT : HasLevyTriplet (P.map (X 1)) T) : T.gaussVar = 0 := by
  have h := Ioo_subset_Ioc_self hα
  rw [(isStableSpectrallyPositive_iff h hX.isLevyProcess).1 hX] at hT
  exact hT.gaussVar_eq_zero_of_stableMeasure hα.2

/-- The time-one Lévy measure has density `x ^ (-(α + 1)) / Γ(-α)` on the positive half-line
and zero elsewhere. At `α = 2` it vanishes since `Real.Gamma (-2) = 0`. -/
theorem levyMeasure_eq (hX : IsStableSpectrallyPositive α X P) (hα : α ∈ Ioc 1 2)
    {T : LevyTriplet} (hT : HasLevyTriplet (P.map (X 1)) T) :
    T.levyMeasure = volume.withDensity (fun x : ℝ ↦
      if 0 < x then ENNReal.ofReal (x ^ (-(α + 1)) / Real.Gamma (-α)) else 0) := by
  rw [(isStableSpectrallyPositive_iff hα hX.isLevyProcess).1 hX] at hT
  exact hT.levyMeasure_of_stableMeasure_stableScale hα.1

variable (hX : IsStableSpectrallyPositive α X P)
include hX

/-- **The law at time `t`.** For `1 < α ≤ 2`, `X t` has the law `S₀(α, 1, t^{1/α} s_α, t^{1/α} m_α)`
of `t ^ (1 / α) X 1`. At `t = 0` this is the point mass at `0`. -/
theorem map_eq_stableMeasure (hα : α ∈ Ioc 1 2) (t : ℝ≥0) :
    P.map (X t) = stableMeasure α 1 (Real.toNNReal ((t : ℝ) ^ α⁻¹) * stableScale α)
      ((t : ℝ) ^ α⁻¹ * stableLocation α) := by
  have hL := hX.isLevyProcess
  rcases eq_zero_or_pos t with rfl | ht
  · have hα0 := zero_lt_one.trans hα.1
    simp [hL.map_eval_zero, Real.zero_rpow (inv_ne_zero hα0.ne'),
      stableMeasure_zero_scale ⟨hα0, hα.2⟩]
  have ht' := Real.rpow_pos_of_pos (NNReal.coe_pos.2 ht) α⁻¹
  have h := congrArg (Measure.map (fun x ↦ 0 + (t : ℝ) ^ α⁻¹ * x))
    ((hX.map_const_mul ht).trans ((isStableSpectrallyPositive_iff hα hL).1 hX))
  rw [Measure.map_map (by fun_prop) ((hL.measurable t).const_mul _),
    stableMeasure_map_affine (.inl ht'.ne'), Real.sign_of_pos ht',
    ← Real.toNNReal_eq_nnNorm_of_nonneg ht'.le] at h
  simpa only [Function.comp_def, zero_add, one_mul, neg_div, one_div, Real.rpow_neg t.coe_nonneg,
    mul_inv_cancel_left₀ ht'.ne'] using h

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

end IsStableSpectrallyPositive

/-- **The law of the spectrally positive stable process on the Skorokhod space.** For
`1 < α ≤ 2`, there is exactly one measure on `D([0, ∞); ℝ)` under which the coordinate process is
spectrally positive `α`-stable. -/
theorem existsUnique_isStableSpectrallyPositive (hα : α ∈ Ioc 1 2) :
    ∃! Q : Measure (Cadlag ℝ), IsStableSpectrallyPositive α Cadlag.coord Q := by
  have hID := (isStableLawWithIndex_stableMeasure ⟨zero_lt_one.trans hα.1, hα.2⟩ (β := 1)
    (by simp) (stableScale_pos hα) (stableLocation α)).isStableLaw.isInfinitelyDivisible
  obtain ⟨Q, hQ, huniq⟩ := hID.existsUnique_levyLaw
  exact ⟨Q, (isStableSpectrallyPositive_iff hα hQ.1).2 hQ.2, fun Q' hQ' ↦
    huniq Q' ⟨hQ'.isLevyProcess, (isStableSpectrallyPositive_iff hα hQ'.isLevyProcess).1 hQ'⟩⟩

end TauCeti
