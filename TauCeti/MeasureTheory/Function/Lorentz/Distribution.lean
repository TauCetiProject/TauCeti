/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Distribution formula for the Lorentz gauge

For positive finite exponents `p` and `q`, the `q`-th power of the Lorentz gauge is
`p ∫₀^∞ t^(q-1) μ {‖f‖ > t}^(q/p) dt`. This identity expresses the rearrangement-based
gauge directly in terms of the distribution of the norm. It applies to arbitrary measures,
including when the integrals are infinite, and supplies the tail-integral description of
`L^(p,1)` used in domination estimates.

By dominated convergence in the distribution formula, the parts of a function of `L^(p,q)`
above height `n` tend to zero in the Lorentz gauge as `n → ∞`, for positive finite `p` and `q`
(`TauCeti.MemLorentz.tendsto_eLorentzNorm_indicator_lt`). Thus bounded functions are dense in
`L^(p,q)`.

For `0 < p < ∞` and `q ≠ 0` the superlevel sets of a function of `L^(p,q)` at positive heights have
finite measure, so the function has σ-finite support: it is a.e. finitely strongly measurable
(`TauCeti.MemLorentz.aefinStronglyMeasurable`), on an arbitrary measure space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Appendix F, §F.3.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ENorm ε]
  {μ : Measure α} {f : α → ε}

/-- **Distribution formula for the Lorentz gauge** at positive finite exponents. The equality
holds in `ℝ≥0∞`, with no finiteness assumption on the measure or on either integral. -/
theorem eLorentzNorm_rpow_eq_lintegral_distribution
    (hf : AEStronglyMeasurable f μ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    eLorentzNorm f (ENNReal.ofReal p) (ENNReal.ofReal q) μ ^ q =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (q - 1)) * μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (q / p) := by
  -- The Lorentz weight is a density on the positive half-line.
  let w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (q / p - 1))
  let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity w
  have hw : Measurable w := by fun_prop
  -- Superlevel sets of the rearrangement are initial intervals.
  have htail (t : ℝ) : ν {s | ENNReal.ofReal t < μ.decreasingRearrangement (‖f ·‖ₑ) s} =
      ENNReal.ofReal (p / q) * μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (q / p) := by
    rw [withDensity_apply _
      (measurableSet_lt measurable_const (μ.measurable_decreasingRearrangement _)),
      μ.setOf_lt_decreasingRearrangement,
      ← lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
    simpa only [w, one_mul, Real.one_rpow, sub_add_cancel, one_div_div] using
      lintegral_indicator_ofReal_rpow_Ioi (s := q / p - 1)
        (by have := div_pos hq hp; linarith)
        one_pos (μ {x | ENNReal.ofReal t < ‖f x‖ₑ})
  have hν : (∫⁻ t, μ.decreasingRearrangement (‖f ·‖ₑ) t ^ q ∂ν) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q / p - 1)) *
        μ.decreasingRearrangement (‖f ·‖ₑ) t ^ q :=
    lintegral_withDensity_eq_lintegral_mul _ hw
      ((μ.measurable_decreasingRearrangement (‖f ·‖ₑ)).pow_const q)
  -- Layer cake for this weighted measure produces the distribution formula.
  rw [eLorentzNorm_rpow_eq_setLIntegral_rpow_mul_decreasingRearrangement hf hp hq, ← hν,
    lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν
      (μ.measurable_decreasingRearrangement _).aemeasurable hq]
  have hconstant : ENNReal.ofReal q * ENNReal.ofReal (p / q) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul hq.le]
    congr 1
    field_simp
  simp_rw [htail, mul_right_comm (ENNReal.ofReal (p / q)), mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hconstant]

/-- At secondary exponent one, the Lorentz gauge divided by its primary exponent is the
integral of the `1 / p`-th power of the measures of the norm superlevel sets. -/
theorem eLorentzNorm_one_eq_lintegral_distribution
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLorentzNorm f (ENNReal.ofReal p) 1 μ =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ (1 / p) := by
  simpa using eLorentzNorm_rpow_eq_lintegral_distribution hf hp zero_lt_one

/-- For `0 < p < ∞` and `q ≠ 0`, a function in `L^(p,q)(μ)` is a.e. finitely strongly measurable:
it is a.e. strongly measurable and lives, up to its values of norm zero, on a σ-finite set. No
assumption on the measure is needed. The conclusion can fail at `p = 0` and at `q = 0`, where the
gauge of every a.e. strongly measurable function is zero, and at `p = q = ∞`, where the constants
have finite gauge. -/
theorem MemLorentz.aefinStronglyMeasurable {F : Type*} [SeminormedAddCommGroup F] {g : α → F}
    {p q : ℝ≥0∞} (hg : MemLorentz g p q μ) (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hq : q ≠ 0) :
    AEFinStronglyMeasurable g μ := by
  obtain ⟨g', hg', hgg'⟩ := hg.aestronglyMeasurable
  have hweak : MemLorentz g' p ∞ μ :=
    (memLorentz_congr_ae hgg').1 (hg.mono_exponent hp0 hptop hq le_top)
  have hs : MeasurableSet {x | 0 < ‖g' x‖ₑ} := measurableSet_lt measurable_const hg'.eNorm
  have hσ : SigmaFinite (μ.restrict {x | 0 < ‖g' x‖ₑ}) :=
    sigmaFinite_restrict_pos_of_measure_lt_ne_top fun n =>
      ((measure_gt_le_eLorentzNorm_top_div_rpow hp0 hptop (by simp) (by simp)).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
          (ENNReal.div_ne_top hweak.eLorentzNorm_ne_top (by simp)))).ne
  have hfin := (hg'.indicator hs).finStronglyMeasurable_of_set_sigmaFinite hs
    (fun x hx => indicator_of_notMem hx _) hσ
  -- Off this set `g'` has norm zero, so limits do not distinguish it from its indicator function.
  refine ⟨g', ⟨hfin.approx, hfin.fin_support_approx, fun x => ?_⟩, hgg'⟩
  have hx : Inseparable ({x | 0 < ‖g' x‖ₑ}.indicator g' x) (g' x) := by
    by_cases h : 0 < ‖g' x‖ₑ
    · rw [indicator_of_mem h]
    · have h0 : ‖g' x‖ₑ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h)
      rw [indicator_of_notMem h]
      exact (inseparable_zero_iff_norm.2 (by rw [← toReal_eNorm, h0, ENNReal.toReal_zero])).symm
  exact hx.nhds_eq ▸ hfin.tendsto_approx x

section Truncation

variable {E : Type*} [NormedAddCommGroup E] {g : α → E}

/-- For `g ∈ L^(p,q)(μ)` with `0 < p < ∞` and `q ≠ 0`, the superlevel sets `{‖g‖ > n}` have
measure tending to zero. -/
theorem MemLorentz.tendsto_measure_lt_eNorm {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hq : q ≠ 0) (hg : MemLorentz g p q μ) :
    Tendsto (fun n : ℕ ↦ μ {x | (n : ℝ≥0∞) < ‖g x‖ₑ}) atTop (𝓝 0) := by
  set s : ℕ → Set α := fun n ↦ {x | (n : ℝ≥0∞) < ‖g x‖ₑ}
  have hs (n : ℕ) : NullMeasurableSet (s n) μ :=
    nullMeasurableSet_lt aemeasurable_const hg.aestronglyMeasurable.eNorm
  have hanti : Antitone s := fun m n hmn x (hx : (n : ℝ≥0∞) < _) ↦
    (Nat.cast_le.2 hmn).trans_lt hx
  have hempty : ⋂ n, s n = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (r := ‖g x‖ₑ) eNorm_ne_top
    exact lt_asymm hn (mem_iInter.1 hx n)
  -- By Chebyshev's inequality for the weak gauge, `{‖g‖ > 1}` has finite measure.
  have hfin : μ (s 1) ≠ ∞ := by
    have hweak := (eLorentzNorm_top_le_eLorentzNorm (f := g) (μ := μ) hp0 hptop hq).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLorentzNorm_lt_top)
    have hs1 : s 1 = {x | 1 < ‖g x‖ₑ} := by simp [s]
    rw [hs1]
    refine ((measure_gt_le_eLorentzNorm_top_div_rpow hp0 hptop one_ne_zero
      ENNReal.one_ne_top).trans_lt ?_).ne
    simpa using ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hweak.ne
  simpa [hempty, Function.comp_def] using tendsto_measure_iInter_atTop hs hanti ⟨1, hfin⟩

/-- Dominated convergence in the distribution formula: cutting the superlevel sets of
`g ∈ L^(p,q)(μ)` down to sets of measure tending to zero makes the distribution integral tend to
zero. -/
private theorem tendsto_setLIntegral_distribution_inter {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hg : MemLorentz g (ENNReal.ofReal p) (ENNReal.ofReal q) μ) {s : ℕ → Set α}
    (hs : Tendsto (fun n ↦ μ (s n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 1)) *
      μ ({x | ENNReal.ofReal t < ‖g x‖ₑ} ∩ s n) ^ (q / p)) atTop (𝓝 0) := by
  have hqp : 0 < q / p := div_pos hq hp
  set bound : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (t ^ (q - 1)) * μ {x | ENNReal.ofReal t < ‖g x‖ₑ} ^ (q / p)
  have hF_meas (n : ℕ) : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (q - 1)) *
      μ ({x | ENNReal.ofReal t < ‖g x‖ₑ} ∩ s n) ^ (q / p) := by
    refine (measurable_id.pow_const _).ennreal_ofReal.mul (Measurable.pow_const ?_ _)
    exact Antitone.measurable fun t u htu ↦ measure_mono
      (inter_subset_inter_left _ fun x (hx : _ < _) ↦ (ENNReal.ofReal_le_ofReal htu).trans_lt hx)
  -- The distribution integral of `g` itself is finite and dominates.
  have h_fin : ∫⁻ t in Ioi (0 : ℝ), bound t ≠ ∞ := by
    have hlt : eLorentzNorm g (ENNReal.ofReal p) (ENNReal.ofReal q) μ ^ q < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hq.le hg.eLorentzNorm_ne_top
    rw [eLorentzNorm_rpow_eq_lintegral_distribution hg.aestronglyMeasurable hp hq] at hlt
    exact (ENNReal.mul_lt_top_iff.1 hlt).elim (fun h ↦ h.2.ne)
      (fun h ↦ h.elim (fun h0 ↦ absurd h0 (by positivity)) (fun h0 ↦ by simp [bound, h0]))
  -- Pointwise, the integrand is at most `t ^ (q - 1) μ (s n) ^ (q / p) → 0`.
  have h_lim (t : ℝ) : Tendsto (fun n ↦ ENNReal.ofReal (t ^ (q - 1)) *
      μ ({x | ENNReal.ofReal t < ‖g x‖ₑ} ∩ s n) ^ (q / p)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n ↦ μ (s n) ^ (q / p)) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hqp] using
        ((ENNReal.continuous_rpow_const (y := q / p)).tendsto 0).comp hs
    have hmul := ENNReal.Tendsto.const_mul hpow
      (Or.inr (ENNReal.ofReal_ne_top (r := t ^ (q - 1))))
    rw [mul_zero] at hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun n ↦ zero_le) fun n ↦ mul_le_mul_right
        (ENNReal.rpow_le_rpow (measure_mono inter_subset_right) hqp.le) _
  simpa using tendsto_lintegral_of_dominated_convergence bound hF_meas
    (fun n ↦ ae_of_all _ fun t ↦ mul_le_mul_right
      (ENNReal.rpow_le_rpow (measure_mono inter_subset_left) hqp.le) _) h_fin (ae_of_all _ h_lim)

/-- **Truncation in Lorentz classes.** For positive finite exponents `p` and `q` and
`g ∈ L^(p,q)(μ)`, the parts `g 1_{‖g‖ > n}` of `g` above height `n` tend to zero in the Lorentz
gauge `‖·‖_(p,q)`. -/
theorem MemLorentz.tendsto_eLorentzNorm_indicator_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hg : MemLorentz g (ENNReal.ofReal p) (ENNReal.ofReal q) μ) :
    Tendsto (fun n : ℕ ↦ eLorentzNorm ({x | (n : ℝ≥0∞) < ‖g x‖ₑ}.indicator g)
      (ENNReal.ofReal p) (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
  -- The superlevel sets of the truncated part are those of `g`, cut down to `{‖g‖ > n}`.
  have hlevel (n : ℕ) (t : ℝ) :
      {x | ENNReal.ofReal t < ‖{a | (n : ℝ≥0∞) < ‖g a‖ₑ}.indicator g x‖ₑ} =
        {x | ENNReal.ofReal t < ‖g x‖ₑ} ∩ {a | (n : ℝ≥0∞) < ‖g a‖ₑ} := by
    ext x
    by_cases hx : (n : ℝ≥0∞) < ‖g x‖ₑ <;> simp [hx]
  have hint := tendsto_setLIntegral_distribution_inter hp hq hg
    (hg.tendsto_measure_lt_eNorm (by positivity) ENNReal.ofReal_ne_top (by positivity))
  -- The `q`-th powers of the gauges tend to zero, hence so do the gauges.
  have hpowq : Tendsto (fun n : ℕ ↦ eLorentzNorm ({x | (n : ℝ≥0∞) < ‖g x‖ₑ}.indicator g)
      (ENNReal.ofReal p) (ENNReal.ofReal q) μ ^ q) atTop (𝓝 0) := by
    have hmul := ENNReal.Tendsto.const_mul hint (Or.inr (ENNReal.ofReal_ne_top (r := p)))
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [eLorentzNorm_rpow_eq_lintegral_distribution (hg.aestronglyMeasurable.indicator₀
      (nullMeasurableSet_lt aemeasurable_const hg.aestronglyMeasurable.eNorm)) hp hq]
    simp_rw [hlevel]
  have hroot := (ENNReal.continuous_rpow_const (y := q⁻¹)).tendsto 0 |>.comp hpowq
  simpa [Function.comp_def, ENNReal.rpow_rpow_inv hq.ne',
    ENNReal.zero_rpow_of_pos (inv_pos.2 hq)] using hroot

end Truncation

end TauCeti
