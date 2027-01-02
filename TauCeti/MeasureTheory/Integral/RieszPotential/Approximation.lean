/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Integral.RieszPotential.Positivity

import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Convolution.Density
import TauCeti.Analysis.Convolution.Measure
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity

/-!
# Approximation in Riesz energy

Let `E` be a real inner product space of finite dimension `n`, let `0 < α < n`, and let `μ` be a
positive measure on `E` of finite Riesz energy `I_α(μ)`. This file approximates `μ` by nicer
measures `ν` in the energy norm, that is, with `I_α(ν - μ) → 0`, where `I_α(ν - μ)` is
`TauCeti.rieszEnergyDiff α ν μ`:

* by the mollifications `μ ∗ m i`, for measures `m i` of mass at most `1` that concentrate at `0`,
  in particular for the uniform probability measures on balls shrinking to `0`;
* by the restrictions of `μ` to sets that exhaust the space, in particular to large balls;
* by measures with a smooth compactly supported density.

These are the approximations behind Cartan's theorem that the positive measures of finite energy
are complete for the energy norm. The measure `μ` need not be finite; a measure of finite energy is
locally finite (`TauCeti.isLocallyFiniteMeasure_of_energy_ne_top`).

## The argument

Landkof treats mollifications by dominated convergence in the Fourier form of the energy. That form
needs finite measures, and the following argument avoids it. By the Cauchy–Schwarz inequality two
translates of `μ` have mutual energy at most `I_α(μ)`, so that `I_α(μ ∗ m) ≤ I_α(μ)` when `m` has
mass at most `1` (`TauCeti.energy_conv_le`). On the other hand `I_α(μ ∗ m, μ)` is the integral
against `m` of the mutual energies of `μ` with its translates, which depend on the translation in a
lower semicontinuous way, so that its lower limit is at least `I_α(μ)` when `m` concentrates at
`0`. As in a Hilbert space, the two facts together give convergence in norm
(`TauCeti.tendsto_rieszEnergyDiff_of_limsup_le_of_le_liminf`).

## Main declarations

* `TauCeti.energy_conv_le`: convolution with `m` multiplies the energy by at most the squared mass
  of `m`.
* `TauCeti.tendsto_rieszEnergyDiff_of_limsup_le_of_le_liminf`: a criterion for convergence in
  energy.
* `TauCeti.tendsto_rieszEnergyDiff_conv`, `TauCeti.tendsto_rieszEnergyDiff_conv_cond_ball`:
  mollifications converge in energy.
* `TauCeti.tendsto_rieszEnergyDiff_restrict`, `TauCeti.tendsto_rieszEnergyDiff_restrict_ball`:
  restrictions converge in energy.
* `TauCeti.exists_contDiff_rieszEnergyDiff_lt`: measures with smooth compactly supported densities
  are dense in energy.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §4, Lemma 1.2, p. 82, for
  mollifications and restrictions.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Filter Topology Set
open scoped ENNReal MeasureTheory ProbabilityTheory

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E] {α : ℝ} {μ : Measure E} [SFinite μ]
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

/-- **Restrictions converge in energy.** If the sets `A i` exhaust the space up to a `μ`-null set,
in the sense of `MeasureTheory.AECover`, then the restrictions of a measure `μ` of finite energy to
`A i` converge to `μ` in energy. No condition on the order `α` is needed. -/
theorem tendsto_rieszEnergyDiff_restrict (h : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞)
    {A : ι → Set E} (hA : AECover μ l A) :
    Tendsto (fun i ↦ rieszEnergyDiff α (μ.restrict (A i)) μ) l (𝓝 0) := by
  have hU : Measurable (rieszPotential μ α fun _ : E ↦ (1 : ℝ)) :=
    measurable_rieszPotential aemeasurable_const
  have hI := h
  rw [← rieszMutualEnergy_self, rieszMutualEnergy_eq_lintegral_rieszPotential] at hI
  -- The energy of `μ` outside `A i` is at most the integral of its potential there.
  have hlim : Tendsto (fun i ↦ ∫⁻ x in (A i)ᶜ, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x ∂μ) l
      (𝓝 0) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds
      (hA.lintegral_tendsto_of_countably_generated hU.aemeasurable) (.inl hI)
    rw [tsub_self] at this
    exact this.congr fun i ↦ (setLIntegral_compl (hA.measurableSet i)
      (ne_top_of_le_ne_top hI (setLIntegral_le_lintegral _ _))).symm
  have hen : Tendsto (fun i ↦ energy ((finrank ℝ E : ℝ) - α) (μ.restrict (A i)ᶜ)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun i ↦ ?_
    dsimp only
    rw [← rieszMutualEnergy_self, ← rieszMutualEnergy_eq_lintegral_rieszPotential]
    exact rieszMutualEnergy_mono α le_rfl Measure.restrict_le_self
  rw [← ENNReal.toReal_zero]
  exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hen).congr fun i ↦
    (rieszEnergyDiff_restrict_left h (hA.measurableSet i)).symm

/-- The restrictions of a measure of finite energy to the balls `B(x, r)` converge to it in energy
as `r → ∞` (Landkof, Lemma 1.2, p. 82). -/
theorem tendsto_rieszEnergyDiff_restrict_ball (h : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞) (x : E) :
    Tendsto (fun r ↦ rieszEnergyDiff α (μ.restrict (Metric.ball x r)) μ) atTop (𝓝 0) :=
  tendsto_rieszEnergyDiff_restrict h (aecover_ball tendsto_id)

end Restrict

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {α : ℝ} {μ : Measure E} {ι : Type*} {l : Filter ι}

/-- A measure of finite Riesz energy of order `α ≤ n` is σ-finite. -/
private theorem sigmaFinite_of_energy_ne_top (hαn : α ≤ finrank ℝ E)
    (h : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞) : SigmaFinite μ :=
  have := isLocallyFiniteMeasure_of_energy_ne_top (sub_nonneg.2 hαn) h
  inferInstance

/-- Two translates of a measure of finite energy have mutual energy at most its energy. -/
private theorem rieszMutualEnergy_map_add_le [SFinite μ] (hα : 0 < α) (hαn : α < finrank ℝ E)
    (y z : E) :
    rieszMutualEnergy α (μ.map (· + y)) (μ.map (· + z)) ≤ energy ((finrank ℝ E : ℝ) - α) μ := by
  have h := rieszMutualEnergy_sq_le (μ := μ.map (· + y)) (ν := μ.map (· + z)) hα hαn
  rw [(isometry_add_right y).energy_map (measurableEmbedding_addRight y),
    (isometry_add_right z).energy_map (measurableEmbedding_addRight z), ← sq] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

/-- **Convolution does not increase the energy beyond the squared mass**: for `0 < α < n`,
`I_α(μ ∗ m) ≤ m(E) ^ 2 I_α(μ)`. In particular convolution with a probability measure does not
increase the energy. -/
theorem energy_conv_le (hα : 0 < α) (hαn : α < finrank ℝ E) (μ m : Measure E) [SFinite μ]
    [SFinite m] :
    energy ((finrank ℝ E : ℝ) - α) (μ ∗ m) ≤ m univ ^ 2 * energy ((finrank ℝ E : ℝ) - α) μ := by
  set e := energy ((finrank ℝ E : ℝ) - α) μ
  have h (y : E) : rieszMutualEnergy α (μ.map (· + y)) (μ ∗ m) ≤ e * m univ := by
    rw [rieszMutualEnergy_comm, rieszMutualEnergy_conv_left, ← lintegral_const]
    exact lintegral_mono fun z ↦ rieszMutualEnergy_map_add_le hα hαn z y
  calc energy ((finrank ℝ E : ℝ) - α) (μ ∗ m)
      = ∫⁻ y, rieszMutualEnergy α (μ.map (· + y)) (μ ∗ m) ∂m := by
        rw [← rieszMutualEnergy_self, rieszMutualEnergy_conv_left]
    _ ≤ ∫⁻ _, e * m univ ∂m := lintegral_mono h
    _ = m univ ^ 2 * e := by rw [lintegral_const]; ring

/-- **A criterion for convergence in energy**, the analogue of the fact that in a Hilbert space a
weakly convergent sequence converges in norm when the upper limit of its norms is at most the norm
of its limit. Let `0 < α < n` and let `μ` have finite energy. If `limsup I_α(ν i) ≤ I_α(μ)` and
`I_α(μ) ≤ liminf I_α(ν i, μ)`, then `I_α(ν i - μ) → 0`. -/
theorem tendsto_rieszEnergyDiff_of_limsup_le_of_le_liminf (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞) {ν : ι → Measure E}
    (hsup : limsup (fun i ↦ energy ((finrank ℝ E : ℝ) - α) (ν i)) l ≤
      energy ((finrank ℝ E : ℝ) - α) μ)
    (hinf : energy ((finrank ℝ E : ℝ) - α) μ ≤ liminf (fun i ↦ rieszMutualEnergy α (ν i) μ) l) :
    Tendsto (fun i ↦ rieszEnergyDiff α (ν i) μ) l (𝓝 0) := by
  have := sigmaFinite_of_energy_ne_top hαn.le h
  set e := energy ((finrank ℝ E : ℝ) - α) μ with he
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [eventually_lt_of_limsup_lt (hsup.trans_lt h.lt_top)] with i hi
    have := sigmaFinite_of_energy_ne_top hαn.le hi.ne
    exact hc.trans_le (rieszEnergyDiff_nonneg hα hαn hi.ne h)
  have hε : 0 < ENNReal.ofReal (c / 4) := ENNReal.ofReal_pos.2 (by positivity)
  have hlow : ∀ᶠ i in l, e ≤ rieszMutualEnergy α (ν i) μ + ENNReal.ofReal (c / 4) := by
    rcases eq_or_ne e 0 with h0 | h0
    · simp [h0]
    filter_upwards [eventually_lt_of_lt_liminf ((ENNReal.sub_lt_self h h0 hε.ne').trans_le hinf)]
      with i hi
    exact tsub_le_iff_right.1 hi.le
  filter_upwards [hlow, eventually_lt_of_limsup_lt (hsup.trans_lt (ENNReal.lt_add_right h hε.ne'))]
    with i hi₁ hi₂
  have hνi := (hi₂.trans (ENNReal.add_lt_top.2 ⟨h.lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have := sigmaFinite_of_energy_ne_top hαn.le hνi
  have hm := rieszMutualEnergy_ne_top hα hαn hνi h
  have h₁ := ENNReal.toReal_mono (by finiteness) hi₁
  have h₂ := ENNReal.toReal_mono (by finiteness) hi₂.le
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (by positivity)] at h₁ h₂
  rw [rieszEnergyDiff_def, rieszMutualEnergy_self, rieszMutualEnergy_self, ← he]
  linarith

/-- **Mollifications converge in energy** (Landkof, Lemma 1.2, p. 82). Let `0 < α < n`, let `μ` have
finite energy, and let the measures `m i`, of mass at most `1`, concentrate at `0`: the mass that
`m i` gives to each neighbourhood of `0` tends to `1`. For probability measures this is weak
convergence to the point mass at `0`. Then `μ ∗ m i` converges to `μ` in energy. -/
theorem tendsto_rieszEnergyDiff_conv (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞) {m : ι → Measure E}
    (hm : ∀ᶠ i in l, m i univ ≤ 1) (hm0 : ∀ U ∈ 𝓝 (0 : E), Tendsto (fun i ↦ m i U) l (𝓝 1)) :
    Tendsto (fun i ↦ rieszEnergyDiff α (μ ∗ m i) μ) l (𝓝 0) := by
  have := sigmaFinite_of_energy_ne_top hαn.le h
  have hU := μ.lowerSemicontinuous_rieszPotential α (f := fun _ : E ↦ (1 : ℝ)) aemeasurable_const
  have hfin {i : ι} (hi : m i univ ≤ 1) : IsFiniteMeasure (m i) :=
    ⟨hi.trans_lt ENNReal.one_lt_top⟩
  refine tendsto_rieszEnergyDiff_of_limsup_le_of_le_liminf hα hαn h ?_ ?_
  · refine limsup_le_of_le (by isBoundedDefault) (hm.mono fun i hi ↦ ?_)
    have := hfin hi
    exact (energy_conv_le hα hαn μ (m i)).trans (mul_le_of_le_one_left' (pow_le_one hi 2))
  -- The mutual energy of `μ` with its translate by `y` is lower semicontinuous at `y = 0`.
  have hmap (y : E) : rieszMutualEnergy α (μ.map (· + y)) μ =
      ∫⁻ x, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) (x + y) ∂μ := by
    rw [rieszMutualEnergy_eq_lintegral_rieszPotential,
      lintegral_map hU.measurable (measurable_add_const y)]
  have hgm : Measurable fun y ↦ rieszMutualEnergy α (μ.map (· + y)) μ := by
    simp only [hmap]
    exact (hU.measurable.comp (measurable_snd.add measurable_fst)).lintegral_prod_right'
  have hg : LowerSemicontinuousAt (fun y ↦ rieszMutualEnergy α (μ.map (· + y)) μ) 0 := by
    simp only [hmap]
    exact lowerSemicontinuousAt_lintegral
      (fun y ↦ (hU.measurable.comp (measurable_add_const y)).aemeasurable)
      (ae_of_all _ fun x ↦ (hU.comp (continuous_const_add x)).lowerSemicontinuousAt 0)
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  have hV : ∀ᶠ y in 𝓝 (0 : E), b < rieszMutualEnergy α (μ.map (· + y)) μ :=
    hg b (by simpa [rieszMutualEnergy_self] using hb)
  have hlim := ENNReal.Tendsto.const_mul (hm0 _ hV) (.inr hb.ne_top)
  rw [mul_one] at hlim
  obtain rfl | _ := l.eq_or_neBot
  · simp
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf (hm.mono fun i hi ↦ ?_)
  have := hfin hi
  rw [rieszMutualEnergy_conv_left]
  exact (mul_le_mul_right (measure_mono (ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)) b).trans
    (mul_meas_ge_le_lintegral hgm b)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Measures `m i` of mass at most `1` that give mass `1` to the closed balls of radius `r i`
centred at `0` concentrate at `0` when `r i → 0`. -/
private theorem tendsto_measure_of_mem_nhds_zero {m : ι → Measure E} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hm : ∀ᶠ i in l, m i univ ≤ 1)
    (hm1 : ∀ᶠ i in l, m i (Metric.closedBall 0 (r i)) = 1) {U : Set E} (hU : U ∈ 𝓝 0) :
    Tendsto (fun i ↦ m i U) l (𝓝 1) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hr.eventually_lt_const hδ, hm, hm1] with i hi hmi hmi1
  refine le_antisymm ?_ ((measure_mono (subset_univ U)).trans hmi)
  rw [← hmi1]
  exact measure_mono ((Metric.closedBall_subset_ball hi).trans hδU)

/-- **Ball mollifications converge in energy** (Landkof, Lemma 1.2, p. 82). For `0 < α < n` and `μ`
of finite energy, the convolutions of `μ` with the uniform probability measures on the balls
`B(0, r)` converge to `μ` in energy as `r → 0`. -/
theorem tendsto_rieszEnergyDiff_conv_cond_ball (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞) :
    Tendsto (fun r ↦ rieszEnergyDiff α (μ ∗ volume[|Metric.ball (0 : E) r]) μ) (𝓝[>] 0) (𝓝 0) := by
  have hm (r : ℝ) : volume[|Metric.ball (0 : E) r] univ ≤ 1 := prob_le_one
  refine tendsto_rieszEnergyDiff_conv hα hαn h (.of_forall hm) fun U hU ↦
    tendsto_measure_of_mem_nhds_zero (r := id) (tendsto_id.mono_left nhdsWithin_le_nhds)
      (.of_forall hm) ?_ hU
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine le_antisymm ((measure_mono (subset_univ _)).trans (hm r)) ?_
  rw [← ProbabilityTheory.cond_apply_self (Metric.measure_ball_pos volume (0 : E) hr).ne'
    measure_ball_lt_top.ne]
  exact measure_mono Metric.ball_subset_closedBall

/-- Mollification by normalized bump functions whose supports shrink to `0` converges in energy. -/
private theorem tendsto_rieszEnergyDiff_conv_normedMeasure (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞) {b : ι → ContDiffBump (0 : E)}
    (hb : Tendsto (fun i ↦ (b i).rOut) l (𝓝 0)) :
    Tendsto (fun i ↦ rieszEnergyDiff α (μ ∗ (b i).normedMeasure volume) μ) l (𝓝 0) := by
  exact tendsto_rieszEnergyDiff_conv hα hαn h (.of_forall fun i ↦ prob_le_one) fun U hU ↦
    tendsto_measure_of_mem_nhds_zero hb (.of_forall fun i ↦ prob_le_one)
      (.of_forall fun i ↦ (mem_ae_iff_prob_eq_one measurableSet_closedBall).1
        ((b i).ae_mem_closedBall_normedMeasure volume)) hU

/-- **Smooth compactly supported densities are dense in energy.** For `0 < α < n`, every measure
`μ` of finite energy is approximated in energy by measures of finite energy with a nonnegative,
smooth and compactly supported density. -/
theorem exists_contDiff_rieszEnergyDiff_lt (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ 0 ≤ ψ ∧
      energy ((finrank ℝ E : ℝ) - α) (volume.withDensity fun z ↦ ENNReal.ofReal (ψ z)) ≠ ∞ ∧
      rieszEnergyDiff α (volume.withDensity fun z ↦ ENNReal.ofReal (ψ z)) μ < ε := by
  have := isLocallyFiniteMeasure_of_energy_ne_top (sub_nonneg.2 hαn.le) h
  have hsqrt {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) : ∀ᶠ k in atTop, √(u k) < √ε / 2 :=
    ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hu).eventually_lt_const
      (half_pos (Real.sqrt_pos.2 hε))
  -- First restrict `μ` to a large ball, then mollify the restriction.
  obtain ⟨k, hk⟩ := (hsqrt ((tendsto_rieszEnergyDiff_restrict_ball h 0).comp
    tendsto_natCast_atTop_atTop)).exists
  set ν := μ.restrict (Metric.ball (0 : E) k)
  have hν : energy ((finrank ℝ E : ℝ) - α) ν ≠ ∞ :=
    ne_top_of_le_ne_top h (energy_mono Measure.restrict_le_self _)
  let b (j : ℕ) : ContDiffBump (0 : E) :=
    ⟨1 / ((j : ℝ) + 1) / 2, 1 / ((j : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  obtain ⟨j, hj⟩ := (hsqrt (tendsto_rieszEnergyDiff_conv_normedMeasure (b := b) hα hαn hν
    tendsto_one_div_add_atTop_nhds_zero_nat)).exists
  set φ := (b j).normed volume
  have hφc : HasCompactSupport φ := (b j).hasCompactSupport_normed
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := (b j).contDiff_normed
  let ψ (z : E) : ℝ := ∫ y, φ (z - y) ∂ν
  have hψν : ν ∗ (b j).normedMeasure volume = volume.withDensity fun z ↦ ENNReal.ofReal (ψ z) := by
    rw [ContDiffBump.normedMeasure_def]
    exact conv_withDensity_ofReal_eq_withDensity_integral ν hφ.continuous.measurable
      (b j).nonneg_normed (ae_of_all _ fun z ↦
        (hφ.continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
          (hφc.comp_homeomorph (Homeomorph.subLeft z)))
  have hψe : energy ((finrank ℝ E : ℝ) - α)
      (volume.withDensity fun z ↦ ENNReal.ofReal (ψ z)) ≠ ∞ := by
    rw [← hψν]
    refine ne_top_of_le_ne_top hν ((energy_conv_le hα hαn ν _).trans_eq ?_)
    rw [measure_univ, one_pow, one_mul]
  refine ⟨ψ, hφc.contDiff_integral_sub hφ ν, hφc.integral_sub_of_ae_mem
    (isCompact_closedBall 0 (k : ℝ)) ?_, fun z ↦ integral_nonneg fun y ↦ (b j).nonneg_normed _,
    hψe, ?_⟩
  · exact (ae_restrict_mem measurableSet_ball).mono fun y hy ↦ Metric.ball_subset_closedBall hy
  rw [hψν] at hj
  exact (Real.sqrt_lt_sqrt_iff_of_pos hε).1 <|
    (sqrt_rieszEnergyDiff_le_add hα hαn hψe hν h).trans_lt
      ((add_lt_add hj hk).trans_eq (add_halves _))

end TauCeti
