/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import TauCeti.Analysis.Complex.ForwardTube.ForwardConeLaplacePart1

/-! # Forward Cone Laplace (Part 2/2)

Pure harmonic-analysis module proving that finite 4D forward-cone Borel measures have
Fourier-Laplace transforms analytic.

## Implementation Notes

Differentiating under the Laplace integral fails on the zero-margin boundary, where the finite
heavyTail cone.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace PhysProof.ForwardConeLaplace
section Analytic
variable (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ]

/-- Establishes `hasFPowerSeriesOnBall_coneLaplace`. -/
theorem hasFPowerSeriesOnBall_coneLaplace (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone)
    {z : Fin 4 → ℂ} (hz : z ∈ forwardTube) :
    HasFPowerSeriesOnBall (coneLaplace μ) (coneLaplaceSeries μ z) z
      (ENNReal.ofReal (margin (imPart z) / 8)) := by
  have hm := (mem_forwardTube_iff z).1 hz
  set m := margin (imPart z)
  have hr : 0 < m / 8 := by positivity
  refine ⟨?_, ENNReal.ofReal_pos.2 hr, ?_⟩
  · have hrr : ENNReal.ofReal (m / 8) = (((m / 8).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hrr]
    refine FormalMultilinearSeries.le_radius_of_bound _ (μ.real univ) fun n => ?_
    rw [Real.coe_toNNReal _ hr.le]
    change ‖∫ q, seriesTerm z n q ∂μ‖ * (m / 8) ^ n ≤ μ.real univ
    have hb : ‖∫ q, ((m / 8 : ℝ) : ℂ) ^ n • seriesTerm z n q ∂μ‖ ≤ 1 * μ.real univ := by
      refine norm_integral_le_of_norm_le_const (hμ.mono fun q hq => ?_)
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have h1 := norm_seriesTerm_le hq z n
      have h2 := scalar_bound hq.1 hr.le (show 8 * (m / 8) ≤ m by linarith) n
      have h3 : Real.exp (-(q 0 * m) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hq.1])
      calc (m / 8) ^ n * ‖seriesTerm z n q‖
          ≤ (m / 8) ^ n * ((n.factorial : ℝ)⁻¹ * Real.exp (-(q 0 * m)) * (4 * q 0) ^ n) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (n.factorial : ℝ)⁻¹ * Real.exp (-(q 0 * m)) * (4 * q 0 * (m / 8)) ^ n := by
            rw [mul_pow (4 * q 0) (m / 8) n]; ring
        _ ≤ 1 := h2.trans h3
    rw [integral_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at hb
    rw [mul_comm]
    simpa using hb
  · intro h hh
    have hh' : ‖h‖ < m / 8 := by
      rw [Metric.mem_eball, edist_zero_right, ENNReal.ofReal] at hh
      have := ENNReal.coe_lt_coe.1 (by simpa using hh)
      exact (Real.lt_toNNReal_iff_coe_lt).1 this
    simp only [coneLaplaceSeries_apply_const μ hμ hz]
    refine hasSum_integral_of_dominated_convergence
      (fun n q => (n.factorial : ℝ)⁻¹ * Real.exp (-(q 0 * m)) * (4 * q 0 * ‖h‖) ^ n)
      (fun n => ?_) (fun n => hμ.mono fun q hq => ?_) ?_ ?_
      (ae_of_all _ fun q => hasSum_seriesTerm q z h)
    · exact ((continuous_const.mul (continuous_phase_left z)).mul
        (((continuous_phaseForm.clm_apply continuous_const)).pow n)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, mul_pow]
      have hL : ‖phaseForm q h‖ ≤ 4 * q 0 * ‖h‖ :=
        ((phaseForm q).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right (norm_phaseForm_le hq) (norm_nonneg _))
      rw [← mul_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_phase_le_exp_margin hq z)
        (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) hL n) (by positivity)
        (by positivity)
    · exact ae_of_all _ fun q => by
        have := (Real.summable_pow_div_factorial (4 * q 0 * ‖h‖)).mul_left
          (Real.exp (-(q 0 * m)))
        convert this using 1
        funext n
        rw [div_eq_mul_inv]
        ring
    · have htsum : (fun q : Fin 4 → ℝ => ∑' n : ℕ,
          (n.factorial : ℝ)⁻¹ * Real.exp (-(q 0 * m)) * (4 * q 0 * ‖h‖) ^ n) =
            fun q => Real.exp (-(q 0 * m)) * Real.exp (4 * q 0 * ‖h‖) :=
        funext fun q => tsum_bound _ _
      rw [htsum]
      refine (integrable_const (1 : ℝ)).mono' ?_ (hμ.mono fun q hq => ?_)
      · exact (by fun_prop : Continuous fun q : Fin 4 → ℝ =>
          Real.exp (-(q 0 * m)) * Real.exp (4 * q 0 * ‖h‖)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add]
        apply Real.exp_le_one_iff.mpr
        have hq0 : 0 ≤ q 0 := hq.1
        nlinarith [norm_nonneg h]

/-- Establishes `analyticAt_coneLaplace` (analytic At cone Laplace) in Forward Cone Laplace. -/
theorem analyticAt_coneLaplace (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) {z : Fin 4 → ℂ}
    (hz : z ∈ forwardTube) : AnalyticAt ℂ (coneLaplace μ) z :=
  ⟨_, _, hasFPowerSeriesOnBall_coneLaplace μ hμ hz⟩

/-- Establishes `analyticOnNhd_coneLaplace`. -/
theorem analyticOnNhd_coneLaplace (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) :
    AnalyticOnNhd ℂ (coneLaplace μ) forwardTube := fun _ hz =>
  analyticAt_coneLaplace μ hμ hz

/-- Establishes `analyticOn_coneLaplace` (analytic On cone Laplace) in Forward Cone Laplace. -/
theorem analyticOn_coneLaplace (hμ : ∀ᵐ q ∂μ, q ∈ closedForwardCone) :
    AnalyticOn ℂ (coneLaplace μ) forwardTube :=
  (analyticOnNhd_coneLaplace μ hμ).analyticOn

end Analytic

/-- Establishes `coneLaplace_dirac` (cone Laplace dirac) in Forward Cone Laplace. -/
theorem coneLaplace_dirac (p : Fin 4 → ℝ) (z : Fin 4 → ℂ) :
    coneLaplace (Measure.dirac p) z = phase p z := by
  simp [coneLaplace, integral_dirac]

/-- Establishes `ae_dirac_mem` (ae dirac mem) in Forward Cone Laplace. -/
theorem ae_dirac_mem {p : Fin 4 → ℝ} (hp : p ∈ closedForwardCone) :
    ∀ᵐ q ∂(Measure.dirac p), q ∈ closedForwardCone := by
  rw [ae_dirac_eq]
  exact Filter.eventually_pure.2 hp

/-- Defines `timeI` (time I) in Forward Cone Laplace. -/
def timeI : Fin 4 → ℂ := ![Complex.I, 0, 0, 0]

/-- Establishes `timeI_mem_forwardTube` (time I mem forward Tube) in Forward Cone Laplace. -/
theorem timeI_mem_forwardTube : timeI ∈ forwardTube := by
  rw [mem_forwardTube_iff, margin, spatialNorm]
  simp [imPart, timeI]

/-- Defines `timeDir` (time Dir) in Forward Cone Laplace. -/
def timeDir : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Establishes `timeDir_mem` (time Dir mem) in Forward Cone Laplace. -/
theorem timeDir_mem : timeDir ∈ closedForwardCone :=
  ⟨by simp [timeDir], by simp [timeDir, minkowskiSq]⟩

/-- Establishes `support_hypothesis_load_bearing`. -/
theorem support_hypothesis_load_bearing :
    timeI ∈ forwardTube ∧
      (Measure.dirac (![-1, 0, 0, 0] : Fin 4 → ℝ)).real univ <
        ‖coneLaplace (Measure.dirac (![-1, 0, 0, 0] : Fin 4 → ℝ)) timeI‖ := by
  refine ⟨timeI_mem_forwardTube, ?_⟩
  rw [coneLaplace_dirac, norm_phase]
  simp [imPart, timeI, Fin.sum_univ_four]

/-- Establishes `naive_norm_bound_false` (naive norm bound false) in Forward Cone Laplace. -/
theorem naive_norm_bound_false :
    ¬ ∀ (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ] (z : Fin 4 → ℂ),
      z ∈ closedForwardTube → ‖coneLaplace μ z‖ ≤ μ.real univ := by
  intro h
  have hb := h (Measure.dirac (![-1, 0, 0, 0] : Fin 4 → ℝ)) timeI
    (forwardTube_subset_closed timeI_mem_forwardTube)
  exact absurd hb (not_le.2 support_hypothesis_load_bearing.2)

/-- Establishes `closed_tube_hypothesis_load_bearing`. -/
theorem closed_tube_hypothesis_load_bearing :
    timeDir ∈ closedForwardCone ∧ -timeI ∉ closedForwardTube ∧
      (Measure.dirac timeDir).real univ < ‖coneLaplace (Measure.dirac timeDir) (-timeI)‖ := by
  refine ⟨timeDir_mem, ?_, ?_⟩
  · rw [mem_closedForwardTube_iff, margin, spatialNorm]
    simp [imPart, timeI]
  · rw [coneLaplace_dirac, norm_phase]
    simp [imPart, timeI, timeDir, Fin.sum_univ_four]

/-- Defines `heavyPoint` (heavy Point) in Forward Cone Laplace. -/
def heavyPoint (n : ℕ) : Fin 4 → ℝ := ![(n : ℝ) ^ 2, 0, 0, 0]

/-- Establishes `heavyPoint_mem` (heavy Point mem) in Forward Cone Laplace. -/
theorem heavyPoint_mem (n : ℕ) : heavyPoint n ∈ closedForwardCone := by
  refine ⟨?_, ?_⟩ <;> simp [heavyPoint, minkowskiSq]

/-- Defines `heavyTail` (heavy Tail) in Forward Cone Laplace. -/
def heavyTail : Measure (Fin 4 → ℝ) :=
  Measure.sum fun n : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ n) • Measure.dirac (heavyPoint n)

/-- Establishes `heavyTail_univ` (heavy Tail univ) in Forward Cone Laplace. -/
theorem heavyTail_univ : heavyTail univ = 2 := by
  rw [heavyTail, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

instance isFiniteMeasure_heavyTail : IsFiniteMeasure heavyTail :=
  ⟨by rw [heavyTail_univ]; exact ENNReal.ofNat_lt_top⟩

/-- Establishes `heavyTail_real_univ` (heavy Tail real univ) in Forward Cone Laplace. -/
theorem heavyTail_real_univ : heavyTail.real univ = 2 := by
  simp [measureReal_def, heavyTail_univ]

/-- Establishes `ae_heavyTail` (ae heavy Tail) in Forward Cone Laplace. -/
theorem ae_heavyTail : ∀ᵐ q ∂heavyTail, q ∈ closedForwardCone := by
  rw [heavyTail, Measure.ae_sum_iff]
  intro n
  exact Measure.ae_smul_measure (ae_dirac_mem (heavyPoint_mem n)) _

/-- Establishes `coneLaplace_heavyTail_realPoint_zero`. -/
theorem coneLaplace_heavyTail_realPoint_zero : coneLaplace heavyTail (realPoint 0) = 2 := by
  have h1 : ∀ q : Fin 4 → ℝ, phase q (realPoint 0) = 1 := fun q => by
    simp [phase, realPoint]
  simp only [coneLaplace, h1, integral_const, heavyTail_real_univ]
  simp

/-- Establishes `norm_phase_heavyPoint_approach`. -/
theorem norm_phase_heavyPoint_approach (n : ℕ) (ε : ℝ) :
    ‖phase (heavyPoint n) (approach timeDir ε 0)‖ = Real.exp (-ε * (n : ℝ) ^ 2) := by
  rw [norm_phase, imPart_approach]
  congr 1
  simp [heavyPoint, timeDir, Fin.sum_univ_four]
  ring

/-- Establishes `two_pow_le_exp` (two pow le exp) in Forward Cone Laplace. -/
theorem two_pow_le_exp {s : ℝ} {n : ℕ} (hn : 1 ≤ s * n) :
    (2 : ℝ) ^ n ≤ Real.exp (s * (n : ℝ) ^ 2) := by
  have h1 : (2 : ℝ) ≤ Real.exp (s * n) := by
    have := Real.add_one_le_exp (s * n)
    linarith
  have h2 : Real.exp (s * (n : ℝ) ^ 2) = Real.exp (s * n) ^ n := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [h2]
  exact pow_le_pow_left₀ (by norm_num) h1 n

/-- Establishes `not_integrable_heavyTail_past`. -/
theorem not_integrable_heavyTail_past {ε : ℝ} (hε : ε < 0) :
    ¬ Integrable (fun q => phase q (approach timeDir ε 0)) heavyTail := by
  intro hi
  have hfin : ∫⁻ q, ‖phase q (approach timeDir ε 0)‖ₑ ∂heavyTail < ⊤ := hi.2
  rw [heavyTail, lintegral_sum_measure] at hfin
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at hfin
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne
  obtain ⟨n, hlt, hn⟩ := ((ht.eventually (eventually_lt_nhds zero_lt_one)).and
    (eventually_ge_atTop ⌈(-ε)⁻¹⌉₊)).exists
  have hpos : 0 < -ε := neg_pos.2 hε
  have hs : 1 ≤ (-ε) * n := by
    have h1 : (-ε)⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    calc (1 : ℝ) = (-ε) * (-ε)⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ (-ε) * n := mul_le_mul_of_nonneg_left h1 hpos.le
  have hb := two_pow_le_exp hs
  have he : ‖phase (heavyPoint n) (approach timeDir ε 0)‖ₑ =
      ENNReal.ofReal (Real.exp ((-ε) * (n : ℝ) ^ 2)) := by
    rw [← ofReal_norm, norm_phase_heavyPoint_approach]
  have hge : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ n * ‖phase (heavyPoint n) (approach timeDir ε 0)‖ₑ := by
    rw [he]
    calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ ^ n * 2 ^ n := by
          rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ n * ENNReal.ofReal (Real.exp ((-ε) * (n : ℝ) ^ 2)) := by
          gcongr
          calc (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
                rw [ENNReal.ofReal_pow (by norm_num)]
                simp
            _ ≤ _ := ENNReal.ofReal_le_ofReal hb
  exact absurd (hge.trans_lt hlt) (lt_irrefl _)

/-- Establishes `coneLaplace_heavyTail_past`. -/
theorem coneLaplace_heavyTail_past {ε : ℝ} (hε : ε < 0) :
    coneLaplace heavyTail (approach timeDir ε 0) = 0 :=
  integral_undef (not_integrable_heavyTail_past hε)

/-- Establishes `tendsto_heavyTail_past` (tendsto heavy Tail past) in Forward Cone Laplace. -/
theorem tendsto_heavyTail_past :
    Tendsto (fun ε => coneLaplace heavyTail (approach timeDir ε 0)) (𝓝[<] 0) (𝓝 0) :=
  tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hε =>
    (coneLaplace_heavyTail_past hε).symm)

example : Tendsto (fun ε => coneLaplace heavyTail (approach timeDir ε 0)) (𝓝[≥] 0) (𝓝 2) := by
  have h := tendsto_coneLaplace_approach heavyTail ae_heavyTail timeDir_mem 0
  rwa [coneLaplace_heavyTail_realPoint_zero] at h

/-- Establishes `past_side_limit_false` (past side limit false) in Forward Cone Laplace. -/
theorem past_side_limit_false :
    ¬ ∀ (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ], (∀ᵐ q ∂μ, q ∈ closedForwardCone) →
      ∀ η ∈ closedForwardCone, ∀ (ν : Measure (Fin 4 → ℝ)) (g : (Fin 4 → ℝ) → ℂ),
        Integrable g ν →
        Tendsto (fun ε => ∫ x, coneLaplace μ (approach η ε x) * g x ∂ν) (𝓝[<] 0)
          (𝓝 (∫ x, coneLaplace μ (realPoint x) * g x ∂ν)) := by
  intro h
  have h1 := h heavyTail ae_heavyTail timeDir timeDir_mem (Measure.dirac 0) (fun _ => 1)
    (integrable_const _)
  simp only [integral_dirac, mul_one, coneLaplace_heavyTail_realPoint_zero] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_heavyTail_past
  norm_num at h2

/-- Establishes `closed_tube_derivative_false`. -/
theorem closed_tube_derivative_false :
    ¬ ∀ (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ], (∀ᵐ q ∂μ, q ∈ closedForwardCone) →
      ∀ z ∈ closedForwardTube, DifferentiableAt ℂ (coneLaplace μ) z := by
  intro h
  have hd := h heavyTail ae_heavyTail (realPoint 0) (realPoint_mem 0)
  have hp := (continuous_approach_eps timeDir 0).tendsto 0
  rw [approach_zero] at hp
  have hc := (hd.continuousAt.tendsto.comp hp).mono_left
    (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
  rw [coneLaplace_heavyTail_realPoint_zero] at hc
  have h2 := tendsto_nhds_unique hc tendsto_heavyTail_past
  norm_num at h2

/-- Defines `nullMomentum` (null Momentum) in Forward Cone Laplace. -/
def nullMomentum : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- Establishes `nullMomentum_mem` (null Momentum mem) in Forward Cone Laplace. -/
theorem nullMomentum_mem : nullMomentum ∈ closedForwardCone ∧
    minkowskiSq nullMomentum = 0 := by
  refine ⟨⟨by simp [nullMomentum], ?_⟩, ?_⟩ <;> simp [minkowskiSq, nullMomentum]

/-- Establishes `coneLaplace_null` (cone Laplace null) in Forward Cone Laplace. -/
theorem coneLaplace_null (z : Fin 4 → ℂ) :
    coneLaplace (Measure.dirac nullMomentum) z = Complex.exp (Complex.I * (z 0 + z 1)) := by
  rw [coneLaplace_dirac, phase]
  simp [nullMomentum, Fin.sum_univ_four]

example : HasFDerivAt (coneLaplace (Measure.dirac nullMomentum))
    (coneLaplaceDeriv (Measure.dirac nullMomentum) timeI) timeI :=
  coneLaplace_hasFDerivAt _ (ae_dirac_mem nullMomentum_mem.1) timeI_mem_forwardTube

example : ContinuousOn (coneLaplace (Measure.dirac nullMomentum)) closedForwardTube :=
  continuousOn_coneLaplace_closedTube _ (ae_dirac_mem nullMomentum_mem.1)

example (g : (Fin 4 → ℝ) → ℂ) (hg : Integrable g) :
    Tendsto (fun ε => ∫ x, coneLaplace (Measure.dirac nullMomentum)
        (approach timeDir ε x) * g x) (𝓝[>] 0)
      (𝓝 (∫ x, coneLaplace (Measure.dirac nullMomentum) (realPoint x) * g x)) :=
  tendsto_coneLaplace_smeared _ (ae_dirac_mem nullMomentum_mem.1) timeDir_mem hg

example : AnalyticOn ℂ (coneLaplace (Measure.dirac nullMomentum)) forwardTube :=
  analyticOn_coneLaplace _ (ae_dirac_mem nullMomentum_mem.1)

end PhysProof.ForwardConeLaplace

end
