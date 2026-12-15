/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import TauCeti.Probability.LargeDeviations.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Data.EReal.Operations
import TauCeti.Data.EReal.Quantale
import TauCeti.MeasureTheory.Integral.ERealTruncation
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.Prod.Diagonal
import TauCeti.Probability.ConditionalProbability
import TauCeti.Topology.Compactness.Normed
import TauCeti.Topology.Instances.EReal

/-!
# Logarithmic energy on the real line

For a real external potential `V`, the weighted logarithmic kernel is
`(V x + V y) / 2 - log |x - y|`, with value `∞` at a collision.
The logarithmic energy of a probability measure integrates this kernel against its square.
A real lower bound allows the integral to be expressed as a nonnegative lower integral after a
shift. This also handles measures of infinite energy, including every measure with an atom.
When the kernel is not bounded below the shift is zero, so `logarithmicEnergy` integrates only
the positive part of the kernel. The facts proved for every potential, such as the energy never
being `-∞`, concern this clipped quantity; they describe the signed energy only for a kernel
bounded below by a real constant, for instance under a real floor on the confinement term.
A kernel bounded below together with an integrable `exp (-(β / 2) V)` forces `β > 0`.
For the quadratic potential `x ^ 2 / 2` of the Gaussian beta gas the confinement term tends to
infinity, the kernel is bounded below, and `exp (-(β / 2) V)` is integrable for every `β > 0`.

The confinement estimate comes from bounding the distance between two points by
`(1 + |x|) (1 + |y|)`. When `V x / 2 - log (1 + |x|)` tends to infinity outside compact sets,
the energy controls tightness and, for lower semicontinuous `V`, attains a finite minimum. When
moreover `V x ≥ c log |x|` near infinity for some `c > 2`, every measure of finite energy integrates
`V`. A measurable potential satisfies `|V| ≤ n` on a subset `A` of the unit interval of positive
Lebesgue measure. Off the diagonal of `A × A` the kernel lies between `-n` and `n - log |x - y|`, so
the normalized Lebesgue measure on `A` is a competitor of finite signed energy. Upper truncations of
the kernel give lower semicontinuous approximations for lower semicontinuous potentials and
continuous approximations for continuous potentials. On an empirical measure their diagonal
contribution is explicit, which gives a lower limit bound for the off-diagonal energies of finite
particle configurations. The off-diagonal energy of `N` particles also dominates
`2 (N - 1) / N²` times their confinement sum.

Every probability measure is a weak limit of measures carried by bounded intervals with converging
energies (`TauCeti.Probability.exists_ae_mem_Icc_tendsto_logarithmicEnergy`): its conditionings on
`[-k, k]`. The shifted energy integral of such a conditioning is `μ([-k, k])⁻²` times that of `μ`
over `[-k, k]²`, which increases to the full integral.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*,
  §2.6.1 and Lemma 2.6.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti.Probability

/-- The weighted logarithmic interaction of two real points. A collision has infinite cost. -/
def logarithmicEnergyKernel (V : ℝ → ℝ) (z : ℝ × ℝ) : EReal :=
  ((V z.1 + V z.2) / 2 : ℝ) - ENNReal.log (ENNReal.ofReal |z.1 - z.2|)

@[simp]
theorem logarithmicEnergyKernel_diag (V : ℝ → ℝ) (x : ℝ) :
    logarithmicEnergyKernel V (x, x) = ⊤ := by
  simp [logarithmicEnergyKernel]

/-- Away from collisions the kernel is the ordinary real logarithmic interaction. -/
theorem logarithmicEnergyKernel_of_ne (V : ℝ → ℝ) {x y : ℝ} (h : x ≠ y) :
    logarithmicEnergyKernel V (x, y) =
      ((V x + V y) / 2 - Real.log |x - y| : ℝ) := by
  rw [logarithmicEnergyKernel, ENNReal.log_ofReal_of_pos (abs_pos.mpr (sub_ne_zero.mpr h))]
  exact EReal.coe_sub .. |>.symm

/-- The weighted kernel is symmetric in its two coordinates. -/
theorem logarithmicEnergyKernel_swap (V : ℝ → ℝ) (z : ℝ × ℝ) :
    logarithmicEnergyKernel V z.swap = logarithmicEnergyKernel V z := by
  simp [logarithmicEnergyKernel, add_comm, abs_sub_comm]

@[simp]
theorem logarithmicEnergyKernel_eq_top_iff (V : ℝ → ℝ) (z : ℝ × ℝ) :
    logarithmicEnergyKernel V z = ⊤ ↔ z.1 = z.2 := by
  obtain ⟨x, y⟩ := z
  by_cases h : x = y
  · simp [h]
  · rw [logarithmicEnergyKernel_of_ne V h, iff_false_intro h]
    exact iff_false_intro (EReal.coe_ne_top _)

@[simp]
theorem logarithmicEnergyKernel_ne_bot (V : ℝ → ℝ) (z : ℝ × ℝ) :
    logarithmicEnergyKernel V z ≠ ⊥ := by
  obtain ⟨x, y⟩ := z
  by_cases h : x = y
  · simp [h]
  · rw [logarithmicEnergyKernel_of_ne V h]
    exact EReal.coe_ne_bot _

private theorem continuous_log_ofReal_abs_sub :
    Continuous (fun z : ℝ × ℝ ↦ ENNReal.log (ENNReal.ofReal |z.1 - z.2|)) :=
  ENNReal.continuous_log.comp (ENNReal.continuous_ofReal.comp
    (continuous_fst.sub continuous_snd).abs)

/-- The weighted kernel is continuous into the extended reals, also at a collision. -/
theorem continuous_logarithmicEnergyKernel {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (logarithmicEnergyKernel V) := by
  have h₁ : Continuous (fun z : ℝ × ℝ ↦ (((V z.1 + V z.2) / 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp
      (((hV.comp continuous_fst).add (hV.comp continuous_snd)).div_const 2)
  exact continuous_iff_continuousAt.mpr fun z ↦
    (EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).comp
      ((h₁.prodMk continuous_log_ofReal_abs_sub.neg).continuousAt (x := z))

/-- A lower semicontinuous potential gives a lower semicontinuous weighted kernel. -/
theorem lowerSemicontinuous_logarithmicEnergyKernel {V : ℝ → ℝ} (hV : LowerSemicontinuous V) :
    LowerSemicontinuous (logarithmicEnergyKernel V) := by
  have hsum := (hV.comp continuous_fst).add (hV.comp continuous_snd)
  have hhalf : LowerSemicontinuous (fun z : ℝ × ℝ ↦ (V z.1 + V z.2) / 2) :=
    (continuous_id.div_const 2).comp_lowerSemicontinuous hsum
      (fun _ _ h ↦ div_le_div_of_nonneg_right h (by norm_num))
  exact (continuous_coe_real_ereal.comp_lowerSemicontinuous hhalf
    EReal.coe_strictMono.monotone).ereal_add continuous_log_ofReal_abs_sub.neg.lowerSemicontinuous

/-- A measurable potential gives a measurable weighted logarithmic kernel. -/
theorem measurable_logarithmicEnergyKernel {V : ℝ → ℝ} (hV : Measurable V) :
    Measurable (logarithmicEnergyKernel V) :=
  (((hV.comp measurable_fst).add (hV.comp measurable_snd)).div_const 2).coe_real_ereal.add
    continuous_log_ofReal_abs_sub.neg.measurable

/-- The part of the weighted kernel that controls escape of either coordinate to infinity. -/
def logarithmicConfinement (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  V x / 2 - Real.log (1 + |x|)

theorem logarithmicConfinement_def (V : ℝ → ℝ) (x : ℝ) :
    logarithmicConfinement V x = V x / 2 - Real.log (1 + |x|) :=
  (rfl)

private theorem continuous_log_one_add_abs : Continuous (fun x : ℝ ↦ Real.log (1 + |x|)) := by
  have hpos (x : ℝ) : 0 < 1 + |x| := by positivity
  exact (continuous_const.add continuous_abs).log fun x ↦ (hpos x).ne'

theorem continuous_logarithmicConfinement {V : ℝ → ℝ} (hV : Continuous V) :
    Continuous (logarithmicConfinement V) :=
  (hV.div_const 2).sub continuous_log_one_add_abs

/-- A lower semicontinuous potential gives a lower semicontinuous confinement term. -/
theorem lowerSemicontinuous_logarithmicConfinement {V : ℝ → ℝ} (hV : LowerSemicontinuous V) :
    LowerSemicontinuous (logarithmicConfinement V) := by
  have hhalf : LowerSemicontinuous (fun x ↦ V x / 2) :=
    (continuous_id.div_const 2).comp_lowerSemicontinuous hV (monotone_id.div_const (by norm_num))
  exact hhalf.add continuous_log_one_add_abs.neg.lowerSemicontinuous

/-- A measurable potential gives a measurable confinement term. -/
theorem measurable_logarithmicConfinement {V : ℝ → ℝ} (hV : Measurable V) :
    Measurable (logarithmicConfinement V) :=
  (hV.div_const 2).sub (Real.measurable_log.comp (measurable_const.add continuous_abs.measurable))

/-- The sum of the two one-coordinate confinement terms bounds the interaction from below. -/
theorem coe_logarithmicConfinement_add_le_kernel (V : ℝ → ℝ) (z : ℝ × ℝ) :
    ((logarithmicConfinement V z.1 + logarithmicConfinement V z.2 : ℝ) : EReal) ≤
      logarithmicEnergyKernel V z := by
  obtain ⟨x, y⟩ := z
  by_cases h : x = y
  · simp [h]
  rw [logarithmicEnergyKernel_of_ne V h, EReal.coe_le_coe_iff]
  have hx : 0 < 1 + |x| := by positivity
  have hy : 0 < 1 + |y| := by positivity
  have hdist : |x - y| ≤ (1 + |x|) * (1 + |y|) := by
    have hprod := mul_nonneg (abs_nonneg x) (abs_nonneg y)
    linarith [abs_sub x y]
  have hlog := Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr h)) hdist
  rw [Real.log_mul hx.ne' hy.ne'] at hlog
  simp only [logarithmicConfinement]
  linarith

/-- A common lower bound `b` for the confinement term gives a kernel lower bound of `2 * b`. -/
theorem coe_two_mul_le_logarithmicEnergyKernel {V : ℝ → ℝ} {b : ℝ}
    (hb : ∀ x, b ≤ logarithmicConfinement V x) (z : ℝ × ℝ) :
    ((2 * b : ℝ) : EReal) ≤ logarithmicEnergyKernel V z := by
  refine le_trans ?_ (coe_logarithmicConfinement_add_le_kernel V z)
  rw [EReal.coe_le_coe_iff, two_mul]
  exact add_le_add (hb z.1) (hb z.2)

/-- A kernel bounded below by `a` gives `max (V x) (V (x + 1)) ≥ a` for every `x`, so
`exp (-(β / 2) V)` can only be integrable for `β ≥ 0`. -/
theorem nonneg_of_integrable_of_le_logarithmicEnergyKernel {V : ℝ → ℝ} {β a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hint : Integrable fun y ↦ Real.exp (-(β / 2) * V y)) : 0 ≤ β := by
  by_contra! hβ
  have hc : 0 ≤ -(β / 2) := by linarith
  have hsum (x : ℝ) : x ∈ {y | Real.exp (-(β / 2) * a) ≤
      ‖Real.exp (-(β / 2) * V y) + Real.exp (-(β / 2) * V (y + 1))‖} := by
    have h := EReal.coe_le_coe_iff.mp
      ((ha (x, x + 1)).trans_eq (logarithmicEnergyKernel_of_ne V (lt_add_one x).ne))
    simp only [sub_add_cancel_left, abs_neg, abs_one, Real.log_one, sub_zero] at h
    rw [mem_ofPred_eq, Real.norm_of_nonneg (by positivity)]
    rcases le_total a (V x) with hx | hx
    · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hc),
        Real.exp_pos (-(β / 2) * V (x + 1))]
    · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith : a ≤ V (x + 1)) hc),
        Real.exp_pos (-(β / 2) * V x)]
  exact ((hint.add (hint.comp_add_right 1)).measure_norm_ge_lt_top (Real.exp_pos _)).ne
    (measure_mono_top (fun x _ ↦ hsum x) Real.volume_univ)

/-- A kernel bounded below and an integrable `exp (-(β / 2) V)` force `β > 0`: the kernel bound
gives `β ≥ 0`, and at `β = 0` the constant `1` is not Lebesgue integrable. -/
theorem pos_of_integrable_of_le_logarithmicEnergyKernel {V : ℝ → ℝ} {β a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hint : Integrable fun y ↦ Real.exp (-(β / 2) * V y)) : 0 < β := by
  refine (nonneg_of_integrable_of_le_logarithmicEnergyKernel ha hint).lt_of_ne' fun hβ ↦ ?_
  simp only [hβ, zero_div, neg_zero, zero_mul, Real.exp_zero] at hint
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hint |>.measure_univ_lt_top.ne
    Real.volume_univ

/-- A confinement term tending to infinity forces `V → ∞`, so an integrable `exp (-(β / 2) V)`
forces `β > 0`: for `β ≤ 0` the integrand is at least `1` off a compact set, whose complement has
infinite Lebesgue measure. -/
theorem pos_of_integrable_of_tendsto_logarithmicConfinement {V : ℝ → ℝ} {β : ℝ}
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop)
    (hint : Integrable fun y ↦ Real.exp (-(β / 2) * V y)) : 0 < β := by
  by_contra! hβ
  obtain ⟨K, hK, hKV⟩ := mem_cocompact.1 (hconf.eventually_ge_atTop 0)
  have hsub : Kᶜ ⊆ {y | 1 ≤ ‖Real.exp (-(β / 2) * V y)‖} := fun y hy ↦ by
    have hVy : 0 ≤ logarithmicConfinement V y := hKV hy
    have hlog := Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg y))
    rw [logarithmicConfinement_def] at hVy
    rw [mem_ofPred_eq, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
  have h := measure_univ_le_add_compl (μ := (volume : Measure ℝ)) K
  rw [Real.volume_univ, top_le_iff, ENNReal.add_eq_top] at h
  exact (hint.measure_norm_ge_lt_top one_pos).ne
    (measure_mono_top hsub (h.resolve_left hK.measure_lt_top.ne))

/-- An eventual lower bound strictly above two on the ratio of the external potential to
`log |x|` gives confinement. -/
theorem tendsto_logarithmicConfinement_of_eventually_le_div_log {V : ℝ → ℝ} {c : ℝ}
    (hc : 2 < c) (hV : ∀ᶠ x in cocompact ℝ, c ≤ V x / Real.log |x|) :
    Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop := by
  have habs := tendsto_abs_cocompact_atTop
  have hcoeff : 0 < c / 2 - 1 := by linarith
  have hlead := (Real.tendsto_log_atTop.comp habs).atTop_mul_const hcoeff
  have herr : Tendsto (fun x : ℝ ↦ -(Real.log (|x| + 1) - Real.log |x|))
      (cocompact ℝ) (𝓝 0) := by
    simpa only [Function.comp_def, neg_zero] using
      ((Real.tendsto_log_comp_add_sub_log 1).comp habs).neg
  refine tendsto_atTop_mono' _ ?_ (hlead.atTop_add herr)
  have hmul := TauCeti.eventually_mul_log_abs_le_of_eventually_le_div_log habs hV
  filter_upwards [hmul] with x hx
  rw [logarithmicConfinement_def, add_comm (1 : ℝ) |x|]
  simp only [Function.comp_apply]
  nlinarith

/-- The quadratic potential of the Gaussian beta gas is confining. -/
theorem tendsto_logarithmicConfinement_sq_div_two :
    Tendsto (logarithmicConfinement (fun x : ℝ ↦ x ^ 2 / 2)) (cocompact ℝ) atTop := by
  have habs := tendsto_abs_cocompact_atTop
  refine tendsto_atTop_mono' _ ?_ habs
  filter_upwards [habs.eventually_ge_atTop 8] with x hx
  have hpos : 0 < 1 + |x| := by positivity
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [logarithmicConfinement_def, ← sq_abs]
  nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)]

/-- A lower semicontinuous confinement term tending to infinity at infinity is bounded below. -/
theorem bddBelow_range_logarithmicConfinement {V : ℝ → ℝ} (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop) :
    BddBelow (range (logarithmicConfinement V)) := by
  obtain ⟨K, hK, hle⟩ := mem_cocompact.mp
    (hconf.eventually_ge_atTop (logarithmicConfinement V 0))
  obtain ⟨x, _, hx⟩ := LowerSemicontinuousOn.exists_isMinOn (insert_nonempty 0 K)
    (hK.insert 0) ((lowerSemicontinuous_logarithmicConfinement hV).lowerSemicontinuousOn _)
  refine ⟨logarithmicConfinement V x, ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ K
  · exact hx (mem_insert_of_mem 0 hy)
  · exact (hx (mem_insert 0 K)).trans (hle hy)

/-- A lower semicontinuous potential whose confinement term tends to infinity has its energy
kernel bounded below. -/
theorem exists_le_logarithmicEnergyKernel {V : ℝ → ℝ} (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop) :
    ∃ a : ℝ, ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z := by
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV hconf
  exact ⟨_, coe_two_mul_le_logarithmicEnergyKernel fun x ↦ hb (mem_range_self x)⟩

/-- The quadratic potential `x ^ 2 / 2` of the Gaussian beta gas is lower semicontinuous. -/
theorem lowerSemicontinuous_sq_div_two : LowerSemicontinuous fun x : ℝ ↦ x ^ 2 / 2 :=
  ((continuous_pow 2).div_const 2).lowerSemicontinuous

/-- The confinement term of the quadratic potential `x ^ 2 / 2` is bounded below. -/
theorem exists_le_logarithmicConfinement_sq_div_two :
    ∃ b : ℝ, ∀ x, b ≤ logarithmicConfinement (fun x : ℝ ↦ x ^ 2 / 2) x := by
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement lowerSemicontinuous_sq_div_two
    tendsto_logarithmicConfinement_sq_div_two
  exact ⟨b, fun x ↦ hb (mem_range_self x)⟩

/-- The energy kernel of the quadratic potential `x ^ 2 / 2` is bounded below. -/
theorem exists_le_logarithmicEnergyKernel_sq_div_two :
    ∃ a : ℝ, ∀ z, (a : EReal) ≤ logarithmicEnergyKernel (fun x : ℝ ↦ x ^ 2 / 2) z :=
  exists_le_logarithmicEnergyKernel lowerSemicontinuous_sq_div_two
    tendsto_logarithmicConfinement_sq_div_two

/-- For `0 < β`, the weight `exp (-(β / 2) (y ^ 2 / 2))` of the quadratic potential `x ^ 2 / 2`
of the Gaussian beta gas is integrable. -/
theorem integrable_exp_neg_mul_sq_div_two {β : ℝ} (hβ : 0 < β) :
    Integrable fun y : ℝ ↦ Real.exp (-(β / 2) * (y ^ 2 / 2)) :=
  (integrable_exp_neg_mul_sq (b := β / 4) (by positivity)).congr
    (.of_forall fun y ↦ by ring_nf)

/-- Weighted logarithmic energy. For a kernel bounded below by a real constant, the energy
is its extended integral against the square of `μ`. The kernel is shifted by its infimum
before taking the nonnegative lower integral. When the kernel is not bounded below, the shift is
zero and the energy is the integral of the positive part of the kernel. -/
def logarithmicEnergy (V : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) : EReal :=
  let b := (sInf (range (logarithmicEnergyKernel V))).toReal
  ((∫⁻ z, (logarithmicEnergyKernel V z - (b : EReal)).toENNReal ∂(μ.prod μ).toMeasure :
    ℝ≥0∞) : EReal) + (b : EReal)

/-- Unfolding lemma for `logarithmicEnergy`: the kernel is shifted down by the real number
`(sInf (range (logarithmicEnergyKernel V))).toReal`, the nonnegative part of the shifted kernel is
integrated against `μ ⊗ μ`, and the shift is added back. -/
theorem logarithmicEnergy_def (V : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) :
    logarithmicEnergy V μ =
      ((∫⁻ z, (logarithmicEnergyKernel V z -
          ((sInf (range (logarithmicEnergyKernel V))).toReal : EReal)).toENNReal
        ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) +
        ((sInf (range (logarithmicEnergyKernel V))).toReal : EReal) :=
  (rfl)

private theorem lowerSemicontinuous_logarithmicEnergyKernel_sub_toENNReal {V : ℝ → ℝ}
    (hV : LowerSemicontinuous V) (a : ℝ) :
    LowerSemicontinuous (fun z ↦ (logarithmicEnergyKernel V z - (a : EReal)).toENNReal) := by
  simp only [sub_eq_add_neg, ← EReal.coe_neg]
  exact EReal.continuous_toENNReal.comp_lowerSemicontinuous
    ((lowerSemicontinuous_logarithmicEnergyKernel hV).ereal_add lowerSemicontinuous_const)
    (fun _ _ h ↦ EReal.toENNReal_le_toENNReal h)

/-- A shift by any real lower bound for the kernel gives the same energy. -/
theorem logarithmicEnergy_eq_lintegral_sub_add {V : ℝ → ℝ} (μ : ProbabilityMeasure ℝ)
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) :
    logarithmicEnergy V μ =
      ((∫⁻ z, (logarithmicEnergyKernel V z - (a : EReal)).toENNReal ∂(μ.prod μ).toMeasure :
        ℝ≥0∞) : EReal) + (a : EReal) := by
  let b := (sInf (range (logarithmicEnergyKernel V))).toReal
  have htop : sInf (range (logarithmicEnergyKernel V)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (sInf_le (mem_range_self ((0, 1) : ℝ × ℝ)))
    rw [logarithmicEnergyKernel_of_ne V zero_ne_one]
    exact EReal.coe_ne_top _
  have hb (z : ℝ × ℝ) : (b : EReal) ≤ logarithmicEnergyKernel V z :=
    (EReal.coe_toReal htop (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (le_sInf (by simpa only [forall_mem_range] using ha)))).le.trans
      (sInf_le (mem_range_self z))
  rw [logarithmicEnergy_def]
  exact (coe_lintegral_toENNReal_sub_add_eq_of_ae_le (μ := (μ.prod μ).toMeasure)
    (min_le_right a b) (.of_forall hb)).symm.trans
    (coe_lintegral_toENNReal_sub_add_eq_of_ae_le (min_le_left a b) (.of_forall ha))

/-- The weighted logarithmic energy is lower semicontinuous for weak convergence. -/
theorem lowerSemicontinuous_logarithmicEnergy {V : ℝ → ℝ} (hV : LowerSemicontinuous V) :
    LowerSemicontinuous (logarithmicEnergy V) := by
  let b := (sInf (range (logarithmicEnergyKernel V))).toReal
  have hprod : Continuous (fun μ : ProbabilityMeasure ℝ ↦ μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have hlin := (lowerSemicontinuous_lintegral_probabilityMeasure
    (lowerSemicontinuous_logarithmicEnergyKernel_sub_toENNReal hV b)).comp
    hprod
  simp only [funext (logarithmicEnergy_def V)]
  exact (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlin
    EReal.coe_ennreal_strictMono.monotone).ereal_add lowerSemicontinuous_const

/-- A one-coordinate confinement moment is controlled by the energy above a global floor. -/
theorem lintegral_logarithmicConfinement_le_logarithmicEnergy {V : ℝ → ℝ}
    (hV : Measurable V) {b : ℝ} (hb : ∀ x, b ≤ logarithmicConfinement V x)
    (μ : ProbabilityMeasure ℝ) :
    ((∫⁻ x, ENNReal.ofReal (logarithmicConfinement V x - b) ∂μ.toMeasure :
      ℝ≥0∞) : EReal) +
      ((2 * b : ℝ) : EReal) ≤ logarithmicEnergy V μ := by
  rw [logarithmicEnergy_eq_lintegral_sub_add μ (coe_two_mul_le_logarithmicEnergyKernel hb)]
  have hm : Measurable (fun x ↦ ENNReal.ofReal (logarithmicConfinement V x - b)) :=
    ((measurable_logarithmicConfinement hV).sub measurable_const).ennreal_ofReal
  rw [ProbabilityMeasure.toMeasure_prod,
    ← (measurePreserving_fst (ν := μ.toMeasure)).lintegral_comp hm]
  gcongr
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  refine lintegral_mono fun z ↦ ?_
  rw [← EReal.real_coe_toENNReal]
  apply EReal.toENNReal_le_toENNReal
  apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
  refine le_trans ?_ (coe_logarithmicConfinement_add_le_kernel V z)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [hb z.2]

/-- Under confinement, the probability measures whose confinement moment above a real floor `b`
is at most a finite bound `B` form a weakly compact set. -/
theorem isCompact_setOf_lintegral_logarithmicConfinement_le {V : ℝ → ℝ}
    (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop) (b : ℝ) {B : ℝ≥0∞}
    (hB : B ≠ ∞) :
    IsCompact {μ : ProbabilityMeasure ℝ |
      ∫⁻ x, ENNReal.ofReal (logarithmicConfinement V x - b) ∂(μ : Measure ℝ) ≤ B} := by
  let S := {μ : ProbabilityMeasure ℝ |
      ∫⁻ x, ENNReal.ofReal (logarithmicConfinement V x - b) ∂(μ : Measure ℝ) ≤ B}
  have hclosed : IsClosed S := isClosed_setOfPred_lintegral_le_probabilityMeasure
    (ENNReal.continuous_ofReal.comp_lowerSemicontinuous
      ((lowerSemicontinuous_logarithmicConfinement hV).add lowerSemicontinuous_const)
      fun _ _ h ↦ ENNReal.ofReal_le_ofReal h) B
  refine (isCompact_closure_of_isTightMeasureSet (S := S) ?_).of_isClosed_subset
    hclosed subset_closure
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε ↦ ?_
  by_cases ht : ε = ∞
  · exact ⟨∅, isCompact_empty, by simp [ht]⟩
  let T := (B + 1) / ε
  have hTtop : T ≠ ∞ := ENNReal.div_ne_top (by simp [hB]) hε.ne'
  have hT0 : T ≠ 0 := by simp [T, ht]
  obtain ⟨K, hK, hK'⟩ := mem_cocompact.mp (hconf.eventually_ge_atTop (b + T.toReal))
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨μ, hbound, rfl⟩
  have htail : T * μ.toMeasure Kᶜ ≤ B := by
    refine le_trans (mul_le_mul_right (measure_mono ?_) _) <| le_trans
      (mul_meas_ge_le_lintegral (((measurable_logarithmicConfinement hV.measurable).sub
        measurable_const).ennreal_ofReal) T) hbound
    intro x hx
    simp only [mem_ofPred_eq, Pi.sub_apply]
    rw [← ENNReal.ofReal_toReal hTtop]
    have hxK : b + T.toReal ≤ logarithmicConfinement V x := hK' hx
    exact ENNReal.ofReal_le_ofReal (le_sub_iff_add_le.mpr (add_comm b T.toReal ▸ hxK))
  calc
    μ.toMeasure Kᶜ ≤ B / T := (ENNReal.le_div_iff_mul_le (.inl hT0) (.inl hTtop)).mpr
      (by simpa only [mul_comm T] using htail)
    _ ≤ ε := (ENNReal.div_le_iff hT0 hTtop).mpr (by
      dsimp only [T]
      rw [ENNReal.mul_div_cancel hε.ne' ht]
      exact le_self_add)

/-- Under confinement, the weak sublevel sets of the weighted energy are compact at every
finite level. -/
theorem isCompact_sublevel_logarithmicEnergy {V : ℝ → ℝ} (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop) (a : ℝ) :
    IsCompact {μ | logarithmicEnergy V μ ≤ (a : EReal)} := by
  obtain ⟨b, hb⟩ := bddBelow_range_logarithmicConfinement hV hconf
  have hb' (x : ℝ) : b ≤ logarithmicConfinement V x := hb (mem_range_self x)
  refine (isCompact_setOf_lintegral_logarithmicConfinement_le hV hconf b
    ENNReal.ofReal_ne_top (B := ENNReal.ofReal (a - 2 * b))).of_isClosed_subset
    ((lowerSemicontinuous_logarithmicEnergy hV).isClosed_preimage _) fun μ hμ ↦ ?_
  have hmoment :=
    (lintegral_logarithmicConfinement_le_logarithmicEnergy hV.measurable hb' μ).trans hμ
  simpa only [mem_ofPred_eq, EReal.toENNReal_coe, ← EReal.coe_sub, EReal.real_coe_toENNReal] using
    EReal.toENNReal_le_toENNReal ((EReal.le_sub_iff_add_le
      (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr hmoment)

/-- A probability measure with an atom has infinite weighted energy. -/
theorem logarithmicEnergy_eq_top_of_atom (V : ℝ → ℝ)
    (μ : ProbabilityMeasure ℝ) {x : ℝ} (hx : μ.toMeasure {x} ≠ 0) :
    logarithmicEnergy V μ = ⊤ := by
  let b := (sInf (range (logarithmicEnergyKernel V))).toReal
  let ν := (μ.prod μ).toMeasure
  let f (z : ℝ × ℝ) := (logarithmicEnergyKernel V z - (b : EReal)).toENNReal
  let A : Set (ℝ × ℝ) := ({x} : Set ℝ) ×ˢ {x}
  have hA : MeasurableSet A := (measurableSet_singleton x).prod (measurableSet_singleton x)
  have hμA : ν A ≠ 0 := by
    dsimp only [ν, A]
    rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
    exact mul_ne_zero hx hx
  have hint : ∫⁻ z, f z ∂ν = ∞ := by
    apply top_unique
    calc
      ∞ = ∫⁻ z, A.indicator (fun _ ↦ ∞) z ∂ν := by
        rw [lintegral_indicator_const hA, ENNReal.top_mul]
        simp [hμA]
      _ ≤ ∫⁻ z, f z ∂ν := by
        apply lintegral_mono
        rintro ⟨p, q⟩
        by_cases hz : (p, q) ∈ A
        · obtain ⟨hp, hq⟩ := hz
          simp only [mem_singleton_iff] at hp hq
          simp [hp, hq, f]
        · simp [indicator_of_notMem hz]
  rw [logarithmicEnergy_def, hint, EReal.coe_ennreal_top, EReal.top_add_coe]

/-- Off the diagonal the energy kernel is the real function `(V x + V y) / 2 - log |x - y|`. When
collisions are null, this function dominates the lower bound `a` almost everywhere, and the energy
is the lower integral of their difference plus `a`. -/
private theorem ae_nonneg_and_logarithmicEnergy_eq_lintegral_ofReal_add {V : ℝ → ℝ}
    (μ : ProbabilityMeasure ℝ) {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2) :
    (0 ≤ᵐ[(μ.prod μ).toMeasure]
        fun z : ℝ × ℝ ↦ (V z.1 + V z.2) / 2 - Real.log |z.1 - z.2| - a) ∧
      logarithmicEnergy V μ =
        ((∫⁻ z, ENNReal.ofReal ((V z.1 + V z.2) / 2 - Real.log |z.1 - z.2| - a)
          ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + (a : EReal) := by
  have heq : ∀ᵐ z ∂(μ.prod μ).toMeasure, logarithmicEnergyKernel V z =
      (((V z.1 + V z.2) / 2 - Real.log |z.1 - z.2| : ℝ) : EReal) :=
    hne.mono fun ⟨x, y⟩ h ↦ logarithmicEnergyKernel_of_ne V h
  refine ⟨heq.mono fun z hz ↦ sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (hz ▸ ha z)), ?_⟩
  rw [logarithmicEnergy_eq_lintegral_sub_add μ ha, lintegral_congr_ae (heq.mono fun z hz ↦ by
    rw [hz, ← EReal.coe_sub, EReal.real_coe_toENNReal])]

/-- When the potential and the pair logarithm are integrable and collisions have measure zero,
the weighted energy agrees with the difference of the two ordinary integrals. -/
theorem logarithmicEnergy_eq_integral_sub {V : ℝ → ℝ} (μ : ProbabilityMeasure ℝ)
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hV : Integrable V μ.toMeasure)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ).toMeasure)
    (hne : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2) :
    logarithmicEnergy V μ =
      ((∫ x, V x ∂μ.toMeasure) -
        ∫ z : ℝ × ℝ, Real.log |z.1 - z.2| ∂(μ.prod μ).toMeasure : ℝ) := by
  let ν := (μ.prod μ).toMeasure
  let F (z : ℝ × ℝ) := (V z.1 + V z.2) / 2 - Real.log |z.1 - z.2|
  obtain ⟨hnonneg, hE⟩ := ae_nonneg_and_logarithmicEnergy_eq_lintegral_ofReal_add μ ha hne
  have hs₁ : MeasurePreserving Prod.fst ν μ.toMeasure := measurePreserving_fst
  have hs₂ : MeasurePreserving Prod.snd ν μ.toMeasure := measurePreserving_snd
  have hi₁ : Integrable (V ∘ Prod.fst) ν :=
    (hs₁.integrable_comp hV.aestronglyMeasurable).mpr hV
  have hi₂ : Integrable (V ∘ Prod.snd) ν :=
    (hs₂.integrable_comp hV.aestronglyMeasurable).mpr hV
  have hsum : Integrable (fun z : ℝ × ℝ ↦ V z.1 + V z.2) ν := hi₁.add hi₂
  have hhalf : Integrable (fun z : ℝ × ℝ ↦ (V z.1 + V z.2) / 2) ν := hsum.div_const 2
  have hF : Integrable F ν := hhalf.sub hlog
  have hdiff : Integrable (fun z ↦ F z - a) ν := hF.sub (integrable_const a)
  rw [hE, ← ofReal_integral_eq_lintegral_ofReal hdiff hnonneg, ← EReal.real_coe_toENNReal,
    EReal.coe_toENNReal (EReal.coe_nonneg.mpr (integral_nonneg_of_ae hnonneg)),
    ← EReal.coe_add, integral_sub hF (integrable_const a)]
  simp only [integral_const, probReal_univ, one_smul, sub_add_cancel, F]
  have hi₁' : Integrable (fun z : ℝ × ℝ ↦ V z.1) ν := hi₁
  have hi₂' : Integrable (fun z : ℝ × ℝ ↦ V z.2) ν := hi₂
  rw [integral_sub hhalf hlog, integral_div, integral_add hi₁' hi₂']
  simp only [ν, ProbabilityMeasure.toMeasure_prod, integral_fun_fst, integral_fun_snd,
    probReal_univ, one_smul]
  congr 1
  ring

/-- A probability measure of finite weighted energy has no atoms. -/
theorem nullSingletonClass_of_logarithmicEnergy_ne_top {V : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : logarithmicEnergy V μ ≠ ⊤) : NullSingletonClass μ.toMeasure :=
  ⟨fun _ ↦ by_contra fun hx ↦ hμ (logarithmicEnergy_eq_top_of_atom V μ hx)⟩

/-- Finite weighted energy makes the confinement term integrable, when it is bounded below. -/
theorem integrable_logarithmicConfinement_of_logarithmicEnergy_ne_top {V : ℝ → ℝ}
    (hV : Measurable V) {b : ℝ} (hb : ∀ x, b ≤ logarithmicConfinement V x)
    {μ : ProbabilityMeasure ℝ} (hμ : logarithmicEnergy V μ ≠ ⊤) :
    Integrable (logarithmicConfinement V) μ.toMeasure := by
  have hm : Measurable fun x ↦ ENNReal.ofReal (logarithmicConfinement V x - b) :=
    ((measurable_logarithmicConfinement hV).sub measurable_const).ennreal_ofReal
  have hfin : ∫⁻ x, ENNReal.ofReal (logarithmicConfinement V x - b) ∂μ.toMeasure ≠ ∞ := by
    intro htop
    have h := lintegral_logarithmicConfinement_le_logarithmicEnergy hV hb μ
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at h
    exact hμ (top_le_iff.mp h)
  refine ((integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin).add
    (integrable_const b)).congr (Eventually.of_forall fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (sub_nonneg.2 (hb x))]

/-- Under the growth condition, `log (1 + |x|)` is bounded by an affine function of the
confinement term, uniformly in `x`. -/
private theorem exists_log_one_add_abs_le {V : ℝ → ℝ} {c b : ℝ} (hc : 2 < c)
    (hgrowth : ∀ᶠ x in cocompact ℝ, c ≤ V x / Real.log |x|)
    (hb : ∀ x, b ≤ logarithmicConfinement V x) :
    ∃ M : ℝ, ∀ x, Real.log (1 + |x|) ≤ (logarithmicConfinement V x - b) / (c / 2 - 1) + M := by
  have hk : 0 < c / 2 - 1 := by linarith
  -- Near infinity, `log (1 + |x|)` is at most an affine function of the confinement term.
  have hev : ∀ᶠ x in cocompact ℝ, Real.log (1 + |x|) ≤
      (logarithmicConfinement V x + c / 2 * Real.log 2) / (c / 2 - 1) := by
    filter_upwards [TauCeti.eventually_mul_log_abs_le_of_eventually_le_div_log
      tendsto_abs_cocompact_atTop hgrowth,
      tendsto_abs_cocompact_atTop.eventually_ge_atTop 1] with x hx h1
    have hlog : Real.log (1 + |x|) ≤ Real.log 2 + Real.log |x| := by
      rw [← Real.log_mul two_ne_zero (by linarith : (0 : ℝ) < |x|).ne']
      exact Real.log_le_log (by positivity) (by linarith)
    rw [le_div_iff₀ hk, logarithmicConfinement_def]
    nlinarith
  obtain ⟨S, hS, hSc⟩ := mem_cocompact.mp hev
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  refine ⟨|b + c / 2 * Real.log 2| / (c / 2 - 1) + Real.log (1 + |R|), fun x ↦ ?_⟩
  have hM₁ : 0 ≤ Real.log (1 + |R|) := Real.log_nonneg (by linarith [abs_nonneg R])
  have hM₂ : (b + c / 2 * Real.log 2) / (c / 2 - 1) ≤
      |b + c / 2 * Real.log 2| / (c / 2 - 1) :=
    div_le_div_of_nonneg_right (le_abs_self _) hk.le
  have hq : 0 ≤ (logarithmicConfinement V x - b) / (c / 2 - 1) :=
    div_nonneg (sub_nonneg.2 (hb x)) hk.le
  by_cases hx : x ∈ S
  · have hxR : |x| ≤ |R| := by
      have := hR hx
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      exact this.trans (le_abs_self R)
    have := Real.log_le_log (by positivity) (by linarith : 1 + |x| ≤ 1 + |R|)
    have : 0 ≤ |b + c / 2 * Real.log 2| / (c / 2 - 1) := div_nonneg (abs_nonneg _) hk.le
    linarith
  · have hx : Real.log (1 + |x|) ≤
        (logarithmicConfinement V x + c / 2 * Real.log 2) / (c / 2 - 1) := hSc hx
    have hsplit : (logarithmicConfinement V x + c / 2 * Real.log 2) / (c / 2 - 1) =
        (logarithmicConfinement V x - b) / (c / 2 - 1) +
          (b + c / 2 * Real.log 2) / (c / 2 - 1) := by
      rw [← add_div]
      ring_nf
    linarith

/-- **Integrability of the potential from the growth condition.** Let `V` be measurable with
`c ≤ V x / log |x|` near infinity for some `c > 2`, and let its confinement term be bounded
below by `b`. Then `V` is integrable against every probability measure of finite weighted
energy. -/
theorem integrable_of_logarithmicEnergy_ne_top {V : ℝ → ℝ} (hV : Measurable V) {c b : ℝ}
    (hc : 2 < c) (hgrowth : ∀ᶠ x in cocompact ℝ, c ≤ V x / Real.log |x|)
    (hb : ∀ x, b ≤ logarithmicConfinement V x) {μ : ProbabilityMeasure ℝ}
    (hμ : logarithmicEnergy V μ ≠ ⊤) : Integrable V μ.toMeasure := by
  have hconf := integrable_logarithmicConfinement_of_logarithmicEnergy_ne_top hV hb hμ
  obtain ⟨M, hbound⟩ := exists_log_one_add_abs_le hc hgrowth hb
  have hlog : Integrable (fun x ↦ Real.log (1 + |x|)) μ.toMeasure := by
    refine (((hconf.sub (integrable_const b)).div_const (c / 2 - 1)).add
      (integrable_const M)).mono'
      (Real.measurable_log.comp
        (measurable_const.add continuous_abs.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith [abs_nonneg x]))]
    exact hbound x
  refine ((hconf.add hlog).const_mul 2).congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, logarithmicConfinement_def]
  ring

/-- When the confinement is bounded below, a finite measure against which `V` is integrable
integrates the logarithmic moment `log (1 + |x|)`. -/
theorem integrable_log_one_add_abs_of_le_logarithmicConfinement {V : ℝ → ℝ} {b : ℝ}
    (hb : ∀ x, b ≤ logarithmicConfinement V x) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hV : Integrable V μ) : Integrable (fun x ↦ Real.log (1 + |x|)) μ := by
  refine ((hV.div_const 2).sub (integrable_const b)).mono'
    continuous_log_one_add_abs.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ Real.log (1 + |x|) := Real.log_nonneg (by linarith [abs_nonneg x])
  have hx := hb x
  rw [logarithmicConfinement_def] at hx
  rw [Real.norm_eq_abs, abs_of_nonneg h0, Pi.sub_apply]
  linarith

/-- Under a measure of finite weighted energy, collisions `x = y` are null for `μ ⊗ μ`. -/
theorem ae_fst_ne_snd_of_logarithmicEnergy_ne_top {V : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : logarithmicEnergy V μ ≠ ⊤) : ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ≠ z.2 := by
  have := nullSingletonClass_of_logarithmicEnergy_ne_top hμ
  exact ProbabilityMeasure.ae_fst_ne_snd_prod _ _

/-- Conversely to `TauCeti.Probability.logarithmicEnergy_eq_integral_sub`, a measure of finite
weighted energy whose potential is integrable has an integrable pair logarithm. -/
theorem integrable_log_abs_sub_of_logarithmicEnergy_ne_top {V : ℝ → ℝ}
    {μ : ProbabilityMeasure ℝ} {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (hV : Integrable V μ.toMeasure) (hμ : logarithmicEnergy V μ ≠ ⊤) :
    Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ).toMeasure := by
  obtain ⟨hnonneg, hE⟩ := ae_nonneg_and_logarithmicEnergy_eq_lintegral_ofReal_add μ ha
    (ae_fst_ne_snd_of_logarithmicEnergy_ne_top hμ)
  rw [ProbabilityMeasure.toMeasure_prod] at hnonneg hE ⊢
  have hhalf : Integrable (fun z : ℝ × ℝ ↦ (V z.1 + V z.2) / 2)
      (μ.toMeasure.prod μ.toMeasure) :=
    ((hV.comp_fst μ.toMeasure).add (hV.comp_snd μ.toMeasure)).div_const 2
  -- The shifted kernel is nonnegative and has finite lower integral, so it is integrable.
  have hshift : Integrable (fun z : ℝ × ℝ ↦ (V z.1 + V z.2) / 2 - Real.log |z.1 - z.2| - a)
      (μ.toMeasure.prod μ.toMeasure) := by
    refine ⟨(hhalf.aestronglyMeasurable.sub (by fun_prop : Measurable fun z : ℝ × ℝ ↦
      Real.log |z.1 - z.2|).aestronglyMeasurable).sub aestronglyMeasurable_const, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, lt_top_iff_ne_top]
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at hE
    exact hμ hE
  refine (hhalf.sub (hshift.add (integrable_const a))).congr (Eventually.of_forall fun z ↦ ?_)
  simp

/-- A probability measure with a bounded density, `μ ≤ c • volume` for a finite `c`, whose
potential is integrable has an integrable pair logarithm when the kernel is bounded below. The
kernel bound controls `log⁺ |x - y|` by the potential, and the density bound controls
`log⁻ |x - y|` by `c` times the Lebesgue integral of `log⁻ |t|`. -/
theorem integrable_log_abs_sub_of_le_smul_volume {V : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hμ : (μ : Measure ℝ) ≤ c • volume) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) (hV : Integrable V μ.toMeasure) :
    Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ).toMeasure := by
  rw [ProbabilityMeasure.toMeasure_prod]
  have hhalf : Integrable (fun z : ℝ × ℝ ↦ (V z.1 + V z.2) / 2)
      (μ.toMeasure.prod μ.toMeasure) :=
    ((hV.comp_fst μ.toMeasure).add (hV.comp_snd μ.toMeasure)).div_const 2
  refine ((hhalf.sub (integrable_const a)).norm.add
    (Measure.integrable_negPart_log_abs_sub_prod_of_le_smul_volume hc hμ)).mono'
    (by fun_prop : Measurable fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  obtain ⟨x, y⟩ := z
  simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
  rcases eq_or_ne x y with rfl | h
  · rw [sub_self, abs_zero, Real.log_zero, abs_zero]
    exact add_nonneg (abs_nonneg _) (negPart_nonneg _)
  · have hz := ha (x, y)
    rw [logarithmicEnergyKernel_of_ne V h, EReal.coe_le_coe_iff] at hz
    exact abs_le.2
      ⟨by linarith [abs_nonneg ((V x + V y) / 2 - a), neg_le_negPart (Real.log |x - y|)],
        by linarith [le_abs_self ((V x + V y) / 2 - a), negPart_nonneg (Real.log |x - y|)]⟩

/-- A measurable potential admits a probability measure of finite weighted logarithmic energy.
When the kernel is not bounded below, `logarithmicEnergy` integrates only the positive part of
the kernel, and the statement concerns that clipped energy. -/
theorem exists_logarithmicEnergy_lt_top {V : ℝ → ℝ} (hV : Measurable V) :
    ∃ μ : ProbabilityMeasure ℝ, logarithmicEnergy V μ < ⊤ := by
  have hcover : ⋃ n : ℕ, {y | |V y| ≤ n} = univ :=
    eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨⌈|V y|⌉₊, Nat.le_ceil |V y|⟩
  obtain ⟨n, hvol⟩ : ∃ n : ℕ, volume (Icc (0 : ℝ) 1 ∩ {y | |V y| ≤ n}) ≠ 0 := by
    by_contra! h
    have h0 := measure_iUnion_null h
    rw [← inter_iUnion, hcover, inter_univ, Real.volume_Icc] at h0
    norm_num at h0
  set A := Icc (0 : ℝ) 1 ∩ {y | |V y| ≤ n}
  have hA : MeasurableSet A :=
    measurableSet_Icc.inter (measurableSet_le (continuous_abs.measurable.comp hV) measurable_const)
  let μ : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.cond volume A,
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hvol
      ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne⟩
  refine ⟨μ, ?_⟩
  have hP : (μ.prod μ).toMeasure =
      (volume A)⁻¹ • (volume A)⁻¹ • (volume.restrict A).prod (volume.restrict A) := by
    rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.coe_mk,
      ProbabilityTheory.cond_prod_cond]
  have hinv : (volume A)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hvol
  have hle : (volume.restrict A).prod (volume.restrict A) ≤
      (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1)) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono (prod_mono inter_subset_left inter_subset_left) le_rfl
  have hQ : ∀ᵐ z ∂(volume.restrict A).prod (volume.restrict A), z ∈ A ×ˢ A ∧ z.1 ≠ z.2 := by
    refine .and ?_ (Measure.ae_fst_ne_snd_prod _ _)
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hA.prod hA)
  have hae : ∀ᵐ z ∂(μ.prod μ).toMeasure, z ∈ A ×ˢ A ∧ z.1 ≠ z.2 := by
    rw [hP]
    exact Measure.ae_smul_measure (Measure.ae_smul_measure hQ _) _
  -- No real floor is assumed, so bound the kernel shifted by the real shift of the definition.
  rw [logarithmicEnergy_def]
  set b := (sInf (range (logarithmicEnergyKernel V))).toReal
  have hint : Integrable (fun z : ℝ × ℝ ↦ |(n : ℝ) - b| + |Real.log (|z.1 - z.2|)|)
      (μ.prod μ).toMeasure := by
    rw [hP]
    exact ((((integrable_const _).add (integrable_log_abs_sub_restrict_Icc_prod _ _ _ _).abs
      ).mono_measure hle).smul_measure hinv).smul_measure hinv
  refine EReal.add_lt_top (EReal.coe_ennreal_eq_top_iff.not.mpr ?_) (EReal.coe_ne_top _)
  refine (lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top).ne
  filter_upwards [hae] with ⟨y, w⟩ ⟨⟨hy, hw⟩, hne⟩
  have hVy : V y ≤ n := (le_abs_self _).trans hy.2
  have hVw : V w ≤ n := (le_abs_self _).trans hw.2
  rw [logarithmicEnergyKernel_of_ne V hne, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [le_abs_self ((n : ℝ) - b), neg_abs_le (Real.log |y - w|)]

/-- A global minimizer of the weighted logarithmic energy for a measurable potential has finite
energy. When the kernel is not bounded below, `logarithmicEnergy` is the integral of the positive
part of the kernel, and this is a statement about that clipped energy. -/
theorem logarithmicEnergy_lt_top_of_isMinOn {V : ℝ → ℝ} (hV : Measurable V)
    {μ : ProbabilityMeasure ℝ} (hμ : IsMinOn (logarithmicEnergy V) univ μ) :
    logarithmicEnergy V μ < ⊤ := by
  obtain ⟨ν, hν⟩ := exists_logarithmicEnergy_lt_top hV
  exact (isMinOn_iff.mp hμ ν (mem_univ ν)).trans_lt hν

/-- Conversely to `TauCeti.Probability.integrable_log_abs_sub_of_logarithmicEnergy_ne_top`, when
the energy kernel is bounded below, a measure without atoms whose potential and pair logarithm are
integrable has finite weighted energy. -/
theorem logarithmicEnergy_ne_top_of_integrable {V : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
    [NullSingletonClass μ.toMeasure] {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) (hV : Integrable V μ.toMeasure)
    (hlog : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.toMeasure.prod μ.toMeasure)) :
    logarithmicEnergy V μ ≠ ⊤ := by
  rw [logarithmicEnergy_eq_integral_sub μ ha hV
    (by rw [ProbabilityMeasure.toMeasure_prod]; exact hlog)
    (ProbabilityMeasure.ae_fst_ne_snd_prod _ _)]
  exact EReal.coe_ne_top _

/-- The energy attains a finite global minimum for a lower semicontinuous confining potential. -/
theorem exists_isMinOn_logarithmicEnergy {V : ℝ → ℝ} (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop) :
    ∃ μ : ProbabilityMeasure ℝ,
      IsMinOn (logarithmicEnergy V) univ μ ∧ logarithmicEnergy V μ < ⊤ := by
  obtain ⟨μ₀, hfin⟩ := exists_logarithmicEnergy_lt_top hV.measurable
  obtain ⟨a, ha, -⟩ := EReal.exists_between_coe_real hfin
  let S := {μ | logarithmicEnergy V μ ≤ (a : EReal)}
  have hμ₀ : μ₀ ∈ S := ha.le
  obtain ⟨μ, hμ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨μ₀, hμ₀⟩
    (isCompact_sublevel_logarithmicEnergy hV hconf a)
    ((lowerSemicontinuous_logarithmicEnergy hV).lowerSemicontinuousOn S)
  refine ⟨μ, ?_, (hmin hμ₀).trans_lt hfin⟩
  intro η _
  by_cases hη : η ∈ S
  · exact hmin hη
  · have hn : ¬ logarithmicEnergy V η ≤ (a : EReal) := hη
    exact hμ.trans (le_of_not_ge hn)

/-- The weighted energy centered at its infimum. For confining continuous potentials it
is the nonnegative part of the beta gas rate before multiplication by `β / 2`. -/
def logarithmicEnergyRate (V : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  (logarithmicEnergy V μ - ⨅ ν, logarithmicEnergy V ν).toENNReal

theorem logarithmicEnergyRate_def (V : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) :
    logarithmicEnergyRate V μ = (logarithmicEnergy V μ - ⨅ ν, logarithmicEnergy V ν).toENNReal :=
  (rfl)

/-- The real shift in the definition of the weighted logarithmic energy bounds it below. -/
private theorem coe_toReal_sInf_le_logarithmicEnergy (V : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) :
    ((sInf (range (logarithmicEnergyKernel V))).toReal : EReal) ≤ logarithmicEnergy V μ := by
  rw [logarithmicEnergy_def]
  exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)

/-- The weighted logarithmic energy of a probability measure is above `-∞`. For a kernel bounded
below by a real constant this is a fact about the signed energy. Otherwise `logarithmicEnergy`
integrates only the positive part of the kernel, and the statement concerns that clipped energy. -/
theorem logarithmicEnergy_ne_bot (V : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) :
    logarithmicEnergy V μ ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (coe_toReal_sInf_le_logarithmicEnergy V μ)

/-- A weighted logarithmic energy below `⊤` is the coercion of its real value. For a kernel
unbounded below, the statement concerns the clipped energy, which integrates only the positive
part of the kernel. -/
theorem coe_toReal_logarithmicEnergy {V : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : logarithmicEnergy V μ ≠ ⊤) :
    ((logarithmicEnergy V μ).toReal : EReal) = logarithmicEnergy V μ :=
  EReal.coe_toReal hμ (logarithmicEnergy_ne_bot V μ)

/-- The infimum of the weighted logarithmic energy over probability measures is above `-∞`. For a
kernel unbounded below, the statement concerns the clipped energy, which integrates only the
positive part of the kernel. -/
theorem iInf_logarithmicEnergy_ne_bot (V : ℝ → ℝ) :
    (⨅ ν, logarithmicEnergy V ν) ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_iInf (coe_toReal_sInf_le_logarithmicEnergy V))

/-- The energy infimum is real whenever a probability measure has finite energy. -/
theorem coe_toReal_iInf_logarithmicEnergy {V : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : logarithmicEnergy V μ < ⊤) :
    ((⨅ ν, logarithmicEnergy V ν).toReal : EReal) = ⨅ ν, logarithmicEnergy V ν :=
  EReal.coe_toReal (ne_top_of_le_ne_top hμ.ne (iInf_le _ μ)) (iInf_logarithmicEnergy_ne_bot V)

/-- With a finite-energy competitor, the centered rate subtracts the real energy infimum. -/
theorem logarithmicEnergyRate_eq_sub_toReal_iInf {V : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : logarithmicEnergy V μ < ⊤) (ν : ProbabilityMeasure ℝ) :
    logarithmicEnergyRate V ν =
      (logarithmicEnergy V ν - ((⨅ η, logarithmicEnergy V η).toReal : EReal)).toENNReal := by
  rw [logarithmicEnergyRate_def, coe_toReal_iInf_logarithmicEnergy hμ]

/-- A rate sublevel is the energy sublevel with threshold shifted by the energy infimum. -/
theorem logarithmicEnergyRate_le_iff {V : ℝ → ℝ} {μ : ProbabilityMeasure ℝ} {α : ℝ≥0∞} :
    logarithmicEnergyRate V μ ≤ α ↔
      logarithmicEnergy V μ ≤ (α : EReal) + ⨅ ν, logarithmicEnergy V ν := by
  rw [logarithmicEnergyRate_def, ← EReal.coe_ennreal_le_coe_ennreal_iff,
    EReal.coe_toENNReal_eq_max, max_le_iff, and_iff_right (EReal.coe_ennreal_nonneg α)]
  exact EReal.sub_le_iff_le_add (.inl (iInf_logarithmicEnergy_ne_bot V))
    (.inr (EReal.coe_ennreal_ne_bot α))

/-- The centered rate vanishes exactly at the global minimizers of the weighted energy. -/
@[simp]
theorem logarithmicEnergyRate_eq_zero_iff {V : ℝ → ℝ} {μ : ProbabilityMeasure ℝ} :
    logarithmicEnergyRate V μ = 0 ↔ IsMinOn (logarithmicEnergy V) univ μ := by
  rw [← nonpos_iff_eq_zero, logarithmicEnergyRate_le_iff, EReal.coe_ennreal_zero, zero_add,
    le_iInf_iff, isMinOn_iff]
  simp

/-- **The rate in affine form.** If the infimum of the energy over all probability measures is the
real number `m`, then for `0 ≤ β` the negated rate `-(β / 2) (E_V(μ) - m)` of a probability measure
is `-(β / 2) E_V(μ) + (β / 2) m` in `EReal`, including the value `⊥` when `E_V(μ) = ⊤` and
`0 < β`. -/
theorem neg_coe_ofReal_mul_logarithmicEnergyRate {V : ℝ → ℝ} {β : ℝ} (hβ : 0 ≤ β) {m : ℝ}
    (hm : ⨅ ν, logarithmicEnergy V ν = m) (μ : ProbabilityMeasure ℝ) :
    -((ENNReal.ofReal (β / 2) * logarithmicEnergyRate V μ : ℝ≥0∞) : EReal) =
      ((-(β / 2) : ℝ) : EReal) * logarithmicEnergy V μ + ((β / 2 * m : ℝ) : EReal) := by
  have h0 : 0 ≤ logarithmicEnergy V μ - m :=
    (EReal.sub_nonneg (.inr (EReal.coe_ne_top m)) (.inr (EReal.coe_ne_bot m))).2
      (hm ▸ iInf_le _ μ)
  rw [logarithmicEnergyRate_def, hm, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
    max_eq_left (by linarith), EReal.coe_toENNReal h0,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (by linarith)) (EReal.coe_ne_top _),
    ← EReal.coe_mul, EReal.neg_sub_coe, sub_eq_add_neg, add_comm, ← EReal.neg_mul, EReal.coe_neg]

/-- For a lower semicontinuous potential whose confinement term tends to infinity at infinity,
centering the weighted energy at its minimum gives a good rate function. -/
theorem isGoodRateFunction_logarithmicEnergyRate {V : ℝ → ℝ} (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop) :
    IsGoodRateFunction (logarithmicEnergyRate V) := by
  obtain ⟨μ, _, hfin⟩ := exists_isMinOn_logarithmicEnergy hV hconf
  let m := (⨅ ν, logarithmicEnergy V ν).toReal
  have hm : (m : EReal) = ⨅ ν, logarithmicEnergy V ν :=
    coe_toReal_iInf_logarithmicEnergy hfin
  constructor
  · rw [funext (logarithmicEnergyRate_eq_sub_toReal_iInf hfin)]
    simp only [sub_eq_add_neg, ← EReal.coe_neg]
    apply EReal.continuous_toENNReal.comp_lowerSemicontinuous _
      (fun _ _ h ↦ EReal.toENNReal_le_toENNReal h)
    exact (lowerSemicontinuous_logarithmicEnergy hV).ereal_add lowerSemicontinuous_const
  · intro α hα
    simpa only [logarithmicEnergyRate_le_iff, ← hm, ← EReal.coe_ennreal_toReal hα,
      ← EReal.coe_add] using isCompact_sublevel_logarithmicEnergy hV hconf (α.toReal + m)

/-- The rate `(β / 2) (E_V - inf E_V)` of the beta-gas large deviation principle is good for
`0 < β` and a lower semicontinuous potential whose confinement term tends to infinity. -/
theorem isGoodRateFunction_ofReal_mul_logarithmicEnergyRate {V : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hV : LowerSemicontinuous V)
    (hconf : Tendsto (logarithmicConfinement V) (cocompact ℝ) atTop) :
    IsGoodRateFunction fun μ ↦ ENNReal.ofReal (β / 2) * logarithmicEnergyRate V μ :=
  (isGoodRateFunction_logarithmicEnergyRate hV hconf).const_mul
    (ENNReal.ofReal_pos.2 (half_pos hβ)).ne'

/-- The real-valued kernel capped at height `M`, including on the diagonal. -/
def truncatedLogarithmicEnergyKernel (V : ℝ → ℝ) (M : ℝ) (z : ℝ × ℝ) : ℝ :=
  (min (logarithmicEnergyKernel V z) (M : EReal)).toReal

/-- Coercing the capped kernel to the extended reals recovers the minimum. -/
theorem coe_truncatedLogarithmicEnergyKernel (V : ℝ → ℝ) (M : ℝ) (z : ℝ × ℝ) :
    (truncatedLogarithmicEnergyKernel V M z : EReal) =
      min (logarithmicEnergyKernel V z) (M : EReal) := by
  apply EReal.coe_toReal
  · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (min_le_right ..)
  · exact (lt_min (bot_lt_iff_ne_bot.mpr (logarithmicEnergyKernel_ne_bot V z))
      (bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot M))).ne'

@[simp]
theorem truncatedLogarithmicEnergyKernel_diag (V : ℝ → ℝ) (M x : ℝ) :
    truncatedLogarithmicEnergyKernel V M (x, x) = M :=
  EReal.coe_injective (by simp [coe_truncatedLogarithmicEnergyKernel])

/-- The capped kernel is continuous in the ordinary real topology. -/
theorem continuous_truncatedLogarithmicEnergyKernel {V : ℝ → ℝ} (hV : Continuous V) (M : ℝ) :
    Continuous (truncatedLogarithmicEnergyKernel V M) := by
  refine EReal.continuousOn_toReal.comp_continuous
    ((continuous_logarithmicEnergyKernel hV).min continuous_const) fun z ↦ ?_
  have h := coe_truncatedLogarithmicEnergyKernel V M z
  rw [← h]
  simp

/-- Integrating the capped kernel yields the truncated energy. -/
def truncatedLogarithmicEnergy (V : ℝ → ℝ) (M : ℝ) (μ : ProbabilityMeasure ℝ) : ℝ :=
  ∫ z, truncatedLogarithmicEnergyKernel V M z ∂(μ.prod μ).toMeasure

theorem truncatedLogarithmicEnergy_def (V : ℝ → ℝ) (M : ℝ) (μ : ProbabilityMeasure ℝ) :
    truncatedLogarithmicEnergy V M μ =
      ∫ z, truncatedLogarithmicEnergyKernel V M z ∂(μ.prod μ).toMeasure :=
  (rfl)

/-- With kernel floor `a` and cutoff `M`, the capped kernel takes values in `[min a M, M]`. -/
theorem truncatedLogarithmicEnergyKernel_bounds {V : ℝ → ℝ} (M : ℝ) {a : ℝ}
    (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) (z : ℝ × ℝ) :
    min a M ≤ truncatedLogarithmicEnergyKernel V M z ∧
      truncatedLogarithmicEnergyKernel V M z ≤ M := by
  constructor <;> rw [← EReal.coe_le_coe_iff, coe_truncatedLogarithmicEnergyKernel]
  · exact le_min ((EReal.coe_le_coe_iff.mpr (min_le_left ..)).trans (ha z))
      (EReal.coe_le_coe_iff.mpr (min_le_right ..))
  · exact min_le_right ..

private def boundedTruncatedLogarithmicEnergyKernel {V : ℝ → ℝ} (hV : Continuous V)
    (M : ℝ) {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) :
    BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨_, continuous_truncatedLogarithmicEnergyKernel hV M⟩
    (M - min a M) fun x y ↦ by
      have hx := truncatedLogarithmicEnergyKernel_bounds M ha x
      have hy := truncatedLogarithmicEnergyKernel_bounds M ha y
      rw [Real.dist_eq, abs_le]
      simp only [ContinuousMap.coe_mk]
      exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- For a measurable potential with a lower-bounded kernel, the capped kernel is integrable
against any finite measure on the pair space. -/
theorem integrable_truncatedLogarithmicEnergyKernel {V : ℝ → ℝ} (hV : Measurable V)
    (M : ℝ) {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    Integrable (truncatedLogarithmicEnergyKernel V M) ν := by
  have hm : Measurable (truncatedLogarithmicEnergyKernel V M) :=
    ((measurable_logarithmicEnergyKernel hV).min measurable_const).ereal_toReal
  refine (integrable_const (max (-min a M) M)).mono' hm.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  obtain ⟨hl, hu⟩ := truncatedLogarithmicEnergyKernel_bounds M ha z
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨neg_le.mp ((neg_le_neg hl).trans (le_max_left ..)), hu.trans (le_max_right ..)⟩

/-- At every finite cutoff height the truncated energy is weakly continuous. -/
theorem continuous_truncatedLogarithmicEnergy {V : ℝ → ℝ} (hV : Continuous V)
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) (M : ℝ) :
    Continuous (truncatedLogarithmicEnergy V M) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (boundedTruncatedLogarithmicEnergyKernel hV M ha)).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))

/-- The truncated energies increase with the cutoff height. -/
theorem monotone_truncatedLogarithmicEnergy {V : ℝ → ℝ} (hV : Measurable V)
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z) (μ : ProbabilityMeasure ℝ) :
    Monotone fun M ↦ truncatedLogarithmicEnergy V M μ := by
  intro M N hMN
  dsimp only [truncatedLogarithmicEnergy]
  apply integral_mono (integrable_truncatedLogarithmicEnergyKernel hV M ha (μ.prod μ).toMeasure)
    (integrable_truncatedLogarithmicEnergyKernel hV N ha (μ.prod μ).toMeasure)
  intro z
  rw [← EReal.coe_le_coe_iff, coe_truncatedLogarithmicEnergyKernel,
    coe_truncatedLogarithmicEnergyKernel]
  exact min_le_min_left _ (EReal.coe_le_coe_iff.mpr hMN)

private theorem truncatedLogarithmicEnergy_sub_eq_lintegral {V : ℝ → ℝ} (hV : Measurable V)
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (μ : ProbabilityMeasure ℝ) {M : ℝ} (hM : a ≤ M) :
    (truncatedLogarithmicEnergy V M μ : EReal) - (a : EReal) =
      ((∫⁻ z, min ((logarithmicEnergyKernel V z - (a : EReal)).toENNReal)
        (ENNReal.ofReal (M - a))
        ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) := by
  let ν := (μ.prod μ).toMeasure
  let g := truncatedLogarithmicEnergyKernel V M
  have hi : Integrable g ν := integrable_truncatedLogarithmicEnergyKernel hV M ha ν
  have hpoint (z : ℝ × ℝ) :
      (g z : EReal) - (a : EReal) =
        min (logarithmicEnergyKernel V z - (a : EReal)) ((M - a : ℝ) : EReal) := by
    have hmono : Monotone (fun x : EReal ↦ x - (a : EReal)) :=
      fun _ _ h ↦ EReal.sub_le_sub h le_rfl
    rw [coe_truncatedLogarithmicEnergyKernel, hmono.map_min, EReal.coe_sub]
  have hnonneg (z : ℝ × ℝ) : 0 ≤ g z - a := by
    rw [← EReal.coe_nonneg, EReal.coe_sub, hpoint]
    exact le_min ((EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).mpr
      (ha z)) (EReal.coe_nonneg.mpr (sub_nonneg.mpr hM))
  have hint : Integrable (fun z ↦ g z - a) ν := hi.sub (integrable_const a)
  have hι : (∫ z, g z - a ∂ν) = truncatedLogarithmicEnergy V M μ - a := by
    rw [integral_sub hi (integrable_const a), integral_const, probReal_univ, one_smul,
      truncatedLogarithmicEnergy_def]
  rw [← EReal.coe_sub, ← hι, ← EReal.coe_toENNReal
    (EReal.coe_nonneg.mpr (integral_nonneg hnonneg)), EReal.real_coe_toENNReal,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)]
  congr 1
  apply lintegral_congr
  intro z
  have hmono : Monotone EReal.toENNReal := fun _ _ h ↦ EReal.toENNReal_le_toENNReal h
  rw [← EReal.real_coe_toENNReal, EReal.coe_sub, hpoint, hmono.map_min, EReal.real_coe_toENNReal]

/-- For a lower semicontinuous potential with a lower-bounded kernel, the truncated energy is
weakly lower semicontinuous at every real cutoff height. -/
theorem lowerSemicontinuous_truncatedLogarithmicEnergy {V : ℝ → ℝ}
    (hV : LowerSemicontinuous V) {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (M : ℝ) : LowerSemicontinuous (truncatedLogarithmicEnergy V M) := by
  let b := min a M
  have hb (z : ℝ × ℝ) : (b : EReal) ≤ logarithmicEnergyKernel V z :=
    (EReal.coe_le_coe_iff.mpr (min_le_left a M)).trans (ha z)
  have heq (μ : ProbabilityMeasure ℝ) :
      (truncatedLogarithmicEnergy V M μ : EReal) =
        ((∫⁻ z, min ((logarithmicEnergyKernel V z - (b : EReal)).toENNReal)
          (ENNReal.ofReal (M - b))
          ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) + (b : EReal) := by
    rw [← truncatedLogarithmicEnergy_sub_eq_lintegral hV.measurable hb μ (min_le_right a M),
      EReal.sub_add_cancel]
  have hlin := (lowerSemicontinuous_lintegral_probabilityMeasure
    ((lowerSemicontinuous_logarithmicEnergyKernel_sub_toENNReal hV b).inf
      (lowerSemicontinuous_const (z := ENNReal.ofReal (M - b))))).comp
        (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))
  have hcoe : LowerSemicontinuous (fun μ ↦ (truncatedLogarithmicEnergy V M μ : EReal)) := by
    rw [funext heq]
    exact (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlin
      EReal.coe_ennreal_strictMono.monotone).ereal_add lowerSemicontinuous_const
  intro μ r hr
  simpa only [EReal.coe_lt_coe_iff] using hcoe μ (r : EReal) (EReal.coe_lt_coe_iff.mpr hr)

/-- The energy is the increasing supremum of the upper truncations,
with cutoffs tending to infinity in unit steps from any real lower bound for the kernel. -/
theorem logarithmicEnergy_eq_iSup_truncated {V : ℝ → ℝ} (hV : Measurable V)
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (μ : ProbabilityMeasure ℝ) :
    logarithmicEnergy V μ =
      ⨆ n : ℕ, (truncatedLogarithmicEnergy V (a + n) μ : EReal) := by
  let ν := (μ.prod μ).toMeasure
  let f (z : ℝ × ℝ) := (logarithmicEnergyKernel V z - (a : EReal)).toENNReal
  have hf : Measurable f :=
    ((measurable_logarithmicEnergyKernel hV).add_const (-(a : EReal))).ereal_toENNReal
  let J (n : ℕ) := ∫⁻ z, min (f z) (n : ℝ≥0∞) ∂ν
  have hJ : (∫⁻ z, f z ∂ν) = ⨆ n, J n := by
    have hmono : Monotone (fun n : ℕ ↦ fun z ↦ min (f z) (n : ℝ≥0∞)) :=
      fun _ _ hmn z ↦ min_le_min_left _ (Nat.cast_le.mpr hmn)
    rw [← lintegral_iSup (fun n ↦ hf.min measurable_const) hmono]
    exact lintegral_congr fun z ↦ by
      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hfin (n : ℕ) : (J n : EReal) =
      (truncatedLogarithmicEnergy V (a + n) μ : EReal) - (a : EReal) := by
    have hn : a ≤ a + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    simpa only [J, f, ν, add_sub_cancel_left, ENNReal.ofReal_natCast] using
      (truncatedLogarithmicEnergy_sub_eq_lintegral hV ha μ hn).symm
  have hsup : ((⨆ n, J n : ℝ≥0∞) : EReal) = ⨆ n, (J n : EReal) :=
    Monotone.map_ciSup_of_continuousAt continuous_coe_ennreal_ereal.continuousAt
      EReal.coe_ennreal_strictMono.monotone
  rw [logarithmicEnergy_eq_lintegral_sub_add μ ha, hJ, hsup, AddQuantale.iSup_add_distrib]
  simp_rw [hfin, EReal.sub_add_cancel]

/-- For a measurable potential with a lower-bounded kernel, the truncated energy at every real
cutoff is at most the full logarithmic energy. -/
theorem coe_truncatedLogarithmicEnergy_le_logarithmicEnergy {V : ℝ → ℝ} (hV : Measurable V)
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    (M : ℝ) (μ : ProbabilityMeasure ℝ) :
    (truncatedLogarithmicEnergy V M μ : EReal) ≤ logarithmicEnergy V μ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (M - a)
  have hM : M ≤ a + (n : ℝ) := sub_le_iff_le_add'.mp hn
  rw [logarithmicEnergy_eq_iSup_truncated hV ha]
  exact le_iSup_of_le n (EReal.coe_le_coe_iff.mpr (monotone_truncatedLogarithmicEnergy hV ha μ hM))

/-- For an empirical measure the truncated energy is the average over ordered pairs. -/
theorem truncatedLogarithmicEnergy_empiricalMeasureOfFintype (V : ℝ → ℝ)
    (M : ℝ) {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    truncatedLogarithmicEnergy V M (empiricalMeasureOfFintype x) =
      (∑ i, ∑ j, truncatedLogarithmicEnergyKernel V M (x i, x j)) /
        (Fintype.card ι : ℝ) ^ 2 := by
  classical
  set c := ((Fintype.card ι : ℕ) : ℝ≥0∞)⁻¹ with hc_def
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero)
  rw [truncatedLogarithmicEnergy_def, ProbabilityMeasure.toMeasure_prod]
  simp only [empiricalMeasureOfFintype_toMeasure, ← Measure.sum_fintype]
  rw [Measure.prod_sum]
  simp_rw [← hc_def, Measure.prod_smul_left, Measure.prod_smul_right, Measure.dirac_prod_dirac,
    smul_smul]
  rw [integral_sum_dirac (fun _ ↦ ENNReal.mul_ne_top hc hc), tsum_fintype, Fintype.sum_prod_type]
  simp only [hc_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← Finset.mul_sum]
  ring

/-- The ordered off-diagonal sum of the weighted logarithmic kernel divided by the square of
the number of particles. Distinct indices at the same location give infinite energy. -/
def offDiagLogarithmicEnergy {ι : Type*} [Fintype ι] (V : ℝ → ℝ) (x : ι → ℝ) : EReal := by
  classical
  exact if Function.Injective x then
    (((∑ i, ∑ j ∈ Finset.univ.erase i, (logarithmicEnergyKernel V (x i, x j)).toReal) /
      (Fintype.card ι : ℝ) ^ 2 : ℝ) : EReal)
  else ⊤

/-- The off-diagonal energy of a collision-free configuration is its normalized pair sum. -/
theorem offDiagLogarithmicEnergy_of_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ℝ → ℝ) {x : ι → ℝ} (hx : Function.Injective x) :
    offDiagLogarithmicEnergy V x =
      (((∑ i, ∑ j ∈ Finset.univ.erase i, (logarithmicEnergyKernel V (x i, x j)).toReal) /
        (Fintype.card ι : ℝ) ^ 2 : ℝ) : EReal) := by
  classical
  simp [offDiagLogarithmicEnergy, hx]

/-- A repeated location makes the off-diagonal energy infinite. -/
@[simp]
theorem offDiagLogarithmicEnergy_eq_top_iff {ι : Type*} [Fintype ι]
    (V : ℝ → ℝ) (x : ι → ℝ) :
    offDiagLogarithmicEnergy V x = ⊤ ↔ ¬ Function.Injective x := by
  classical
  by_cases hx : Function.Injective x
  · simp [offDiagLogarithmicEnergy, hx]
  · simp [offDiagLogarithmicEnergy, hx]

/-- The off-diagonal energy recovers the beta gas exponent after adding back one copy of the
sum of the external potential. The logarithm sum is over ordered pairs. -/
theorem card_sq_mul_offDiagLogarithmicEnergy_add_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ℝ → ℝ) {x : ι → ℝ} (hx : Function.Injective x) :
    (Fintype.card ι : ℝ) ^ 2 * (offDiagLogarithmicEnergy V x).toReal + (∑ i, V (x i)) =
      (Fintype.card ι : ℝ) * (∑ i, V (x i)) -
        ∑ i, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j| := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [offDiagLogarithmicEnergy_of_injective V hx, EReal.toReal_coe,
    mul_div_cancel₀ _ (pow_ne_zero _ hc)]
  have hterms :
      (∑ i, ∑ j ∈ Finset.univ.erase i, (logarithmicEnergyKernel V (x i, x j)).toReal) =
        ∑ i, ∑ j ∈ Finset.univ.erase i, ((V (x i) + V (x j)) / 2 - Real.log |x i - x j|) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _ hj ↦ ?_
    rw [logarithmicEnergyKernel_of_ne V
      (fun h ↦ (Finset.ne_of_mem_erase hj) (hx h).symm), EReal.toReal_coe]
  have hcard (i : ι) : ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero), Nat.cast_one]
  have hleft : (∑ i, ∑ _j ∈ Finset.univ.erase i, V (x i)) =
      ((Fintype.card ι : ℝ) - 1) * ∑ i, V (x i) := by
    simp_rw [Finset.sum_const, nsmul_eq_mul, hcard, Finset.mul_sum]
  have hright : (∑ i, ∑ j ∈ Finset.univ.erase i, V (x j)) =
      ((Fintype.card ι : ℝ) - 1) * ∑ i, V (x i) := by
    have hinner (i : ι) : (∑ j ∈ Finset.univ.erase i, V (x j)) = (∑ j, V (x j)) - V (x i) :=
      eq_sub_of_add_eq (Finset.sum_erase_add _ (fun j ↦ V (x j)) (Finset.mem_univ i))
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  simp_rw [hterms, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hleft, hright]
  ring

/-- Capping the kernel bounds the off-diagonal energy from below after subtracting the diagonal
contribution `M / card ι` of the empirical measure. -/
theorem coe_truncatedLogarithmicEnergy_sub_le_offDiag (V : ℝ → ℝ) (M : ℝ)
    {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ((truncatedLogarithmicEnergy V M (empiricalMeasureOfFintype x) -
      M / (Fintype.card ι : ℝ) : ℝ) : EReal) ≤ offDiagLogarithmicEnergy V x := by
  classical
  by_cases hx : Function.Injective x
  swap
  · rw [(offDiagLogarithmicEnergy_eq_top_iff V x).mpr hx]
    exact le_top
  rw [offDiagLogarithmicEnergy_of_injective V hx, EReal.coe_le_coe_iff,
    truncatedLogarithmicEnergy_empiricalMeasureOfFintype]
  have hsum (i : ι) : (∑ j, truncatedLogarithmicEnergyKernel V M (x i, x j)) =
      (∑ j ∈ Finset.univ.erase i, truncatedLogarithmicEnergyKernel V M (x i, x j)) + M := by
    simpa only [truncatedLogarithmicEnergyKernel_diag] using
      (Finset.sum_erase_add _ (fun j ↦ truncatedLogarithmicEnergyKernel V M (x i, x j))
        (Finset.mem_univ i)).symm
  simp_rw [hsum]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcancel (s : ℝ) :
      (s + (Fintype.card ι : ℝ) * M) / (Fintype.card ι : ℝ) ^ 2 -
        M / (Fintype.card ι : ℝ) = s / (Fintype.card ι : ℝ) ^ 2 := by
    field_simp
    ring
  rw [hcancel]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hne : x i ≠ x j := fun h ↦ (Finset.ne_of_mem_erase hj) (hx h).symm
  have htop : logarithmicEnergyKernel V (x i, x j) ≠ ⊤ := by
    rw [logarithmicEnergyKernel_of_ne V hne]
    exact EReal.coe_ne_top _
  rw [← EReal.coe_le_coe_iff, coe_truncatedLogarithmicEnergyKernel,
    EReal.coe_toReal htop (logarithmicEnergyKernel_ne_bot V _)]
  exact min_le_left ..

/-- The off-diagonal energy dominates the confinement average: for `N = card ι` particles,
`2 (N - 1) / N² ∑ f(xᵢ) ≤ D(x)`, where `f` is the confinement term. -/
theorem coe_mul_sum_logarithmicConfinement_le_offDiag (V : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (x : ι → ℝ) :
    ((2 * ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) ^ 2 *
      ∑ i, logarithmicConfinement V (x i) : ℝ) : EReal) ≤ offDiagLogarithmicEnergy V x := by
  classical
  by_cases hx : Function.Injective x
  swap
  · rw [(offDiagLogarithmicEnergy_eq_top_iff V x).mpr hx]
    exact le_top
  rw [offDiagLogarithmicEnergy_of_injective V hx, EReal.coe_le_coe_iff]
  have hterm (i j : ι) (hj : j ∈ Finset.univ.erase i) :
      logarithmicConfinement V (x i) + logarithmicConfinement V (x j) ≤
        (logarithmicEnergyKernel V (x i, x j)).toReal := by
    have hne : x i ≠ x j := fun h ↦ (Finset.ne_of_mem_erase hj) (hx h).symm
    have := coe_logarithmicConfinement_add_le_kernel V (x i, x j)
    rw [logarithmicEnergyKernel_of_ne V hne] at this ⊢
    exact EReal.coe_le_coe_iff.mp this
  have hsum : (∑ i, ∑ j ∈ Finset.univ.erase i,
      (logarithmicConfinement V (x i) + logarithmicConfinement V (x j))) =
      2 * ((Fintype.card ι : ℝ) - 1) * ∑ i, logarithmicConfinement V (x i) := by
    simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [div_mul_eq_mul_div, ← hsum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
    fun j hj ↦ hterm i j hj) (sq_nonneg _)

/-- Along empirical configurations with growing cardinality, the limiting measure's energy
bounds the limit inferior of the off-diagonal energies. -/
theorem logarithmicEnergy_le_liminf_offDiag {V : ℝ → ℝ} (hV : LowerSemicontinuous V)
    {a : ℝ} (ha : ∀ z, (a : EReal) ≤ logarithmicEnergyKernel V z)
    {ι : Type*} {l : Filter ι} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    [∀ i, Nonempty (κ i)] (x : ∀ i, κ i → ℝ)
    (hcard : Tendsto (fun i ↦ (Fintype.card (κ i) : ℝ)) l atTop)
    {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun i ↦ empiricalMeasureOfFintype (x i)) l (𝓝 μ)) :
    logarithmicEnergy V μ ≤ liminf (fun i ↦ offDiagLogarithmicEnergy V (x i)) l := by
  rw [logarithmicEnergy_eq_iSup_truncated hV.measurable ha]
  refine iSup_le fun n ↦ ?_
  let M := a + (n : ℝ)
  let f (p : ProbabilityMeasure ℝ × ℝ) : EReal :=
    (truncatedLogarithmicEnergy V M p.1 : EReal) + ((-p.2 : ℝ) : EReal)
  have hf : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp_lowerSemicontinuous
      ((lowerSemicontinuous_truncatedLogarithmicEnergy hV ha M).comp continuous_fst)
      EReal.coe_strictMono.monotone).ereal_add
      (continuous_coe_real_ereal.comp continuous_snd.neg).lowerSemicontinuous
  have hlim := (hf.le_liminf (μ, 0)).trans
    ((hμ.prodMk_nhds (hcard.const_div_atTop M)).liminf_le_liminf_comp (u := f))
  simp only [f, ← EReal.coe_add, ← sub_eq_add_neg, sub_zero] at hlim
  exact hlim.trans (liminf_le_liminf (Eventually.of_forall fun i ↦
    coe_truncatedLogarithmicEnergy_sub_le_offDiag V M (x i)))

/-! ### Truncation to a bounded interval -/

/-- The shifted energy integral of a probability measure `ν` equal to the conditioning of `μ` on
an event `s` is `μ(s)⁻²` times the shifted energy integral of `μ` over `s × s`. -/
private theorem logarithmicEnergy_eq_of_coe_eq_cond {V : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}
    {s : Set ℝ} (hν : (ν : Measure ℝ) = ProbabilityTheory.cond (μ : Measure ℝ) s) :
    logarithmicEnergy V ν =
      (((((μ : Measure ℝ) s)⁻¹ ^ 2 * ∫⁻ z in s ×ˢ s, (logarithmicEnergyKernel V z -
          ((sInf (range (logarithmicEnergyKernel V))).toReal : EReal)).toENNReal
        ∂(μ.prod μ).toMeasure : ℝ≥0∞) : EReal) +
        ((sInf (range (logarithmicEnergyKernel V))).toReal : EReal)) := by
  simp only [logarithmicEnergy_def, ProbabilityMeasure.toMeasure_prod, hν, ProbabilityTheory.cond,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, lintegral_smul_measure,
    Measure.prod_restrict, ← pow_two, smul_eq_mul]

/-- **Recovery sequence of bounded support.** Every probability measure `μ` on `ℝ` is the weak
limit of probability measures `ν n` carried by bounded intervals whose weighted logarithmic
energies converge to that of `μ`: conditionings of `μ` on intervals `[-k, k]`. -/
theorem exists_ae_mem_Icc_tendsto_logarithmicEnergy {V : ℝ → ℝ} (μ : ProbabilityMeasure ℝ) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ, (∀ n, ∃ M : ℝ, ∀ᵐ x ∂(ν n : Measure ℝ), x ∈ Icc (-M) M) ∧
      Tendsto ν atTop (𝓝 μ) ∧
      Tendsto (fun n ↦ logarithmicEnergy V (ν n)) atTop (𝓝 (logarithmicEnergy V μ)) := by
  set I : ℕ → Set ℝ := fun k ↦ Icc (-(k : ℝ)) k
  have hImono : Monotone I := fun k l hkl ↦
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hkl)) (Nat.cast_le.2 hkl)
  have hIunion : ⋃ k, I k = univ := eq_univ_of_forall fun x ↦ mem_iUnion.2
    ⟨⌈|x|⌉₊, abs_le.1 (Nat.le_ceil _)⟩
  -- Start the intervals at a radius `k₀` of positive mass.
  obtain ⟨k₀, hk₀⟩ : ∃ k, (μ : Measure ℝ) (I k) ≠ 0 := by
    by_contra! h
    have := measure_iUnion_null h
    rw [hIunion, measure_univ] at this
    exact one_ne_zero this
  set J : ℕ → Set ℝ := fun k ↦ I (k + k₀)
  have hJmono : Monotone J := fun k l hkl ↦ hImono (Nat.add_le_add_right hkl k₀)
  have hJunion : ⋃ k, J k = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hIunion.symm ▸ mem_univ x : x ∈ ⋃ k, I k)
    exact mem_iUnion.2 ⟨k, hImono (Nat.le_add_right k k₀) hk⟩
  have hJ0 (k : ℕ) : (μ : Measure ℝ) (J k) ≠ 0 :=
    fun h ↦ hk₀ (measure_mono_null (hImono (Nat.le_add_left k₀ k)) h)
  -- The masses `μ(J k)` increase to one.
  have hmass : Tendsto (fun k ↦ (μ : Measure ℝ) (J k)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := (μ : Measure ℝ)) hJmono
    rwa [hJunion, measure_univ] at h
  set ν : ℕ → ProbabilityMeasure ℝ := fun k ↦ ⟨ProbabilityTheory.cond (μ : Measure ℝ) (J k),
    ProbabilityTheory.cond_isProbabilityMeasure (hJ0 k)⟩
  refine ⟨ν, fun k ↦ ⟨(k + k₀ : ℕ), ProbabilityTheory.ae_cond_mem measurableSet_Icc⟩,
    ProbabilityMeasure.tendsto_of_coe_eq_cond (fun _ ↦ rfl) (by
      simpa [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hmass), ?_⟩
  -- The energy integrals over `J k × J k` increase to the full one.
  set b : ℝ := (sInf (range (logarithmicEnergyKernel V))).toReal
  set G : ℝ × ℝ → ℝ≥0∞ := fun z ↦ (logarithmicEnergyKernel V z - (b : EReal)).toENNReal
  have hset : Tendsto (fun k ↦ ∫⁻ z in J k ×ˢ J k, G z ∂(μ.prod μ).toMeasure) atTop
      (𝓝 (∫⁻ z, G z ∂(μ.prod μ).toMeasure)) := by
    have h := tendsto_measure_iUnion_atTop (μ := (μ.prod μ).toMeasure.withDensity G)
      (s := fun k ↦ J k ×ˢ J k) fun k l hkl ↦ prod_mono (hJmono hkl) (hJmono hkl)
    rw [iUnion_prod_of_monotone hJmono hJmono, hJunion, univ_prod_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.congr fun k ↦ withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc)
  have h₁ : Tendsto (fun k ↦ ((μ : Measure ℝ) (J k))⁻¹ ^ 2 *
      ∫⁻ z in J k ×ˢ J k, G z ∂(μ.prod μ).toMeasure) atTop
      (𝓝 (∫⁻ z, G z ∂(μ.prod μ).toMeasure)) := by
    have hinv : Tendsto (fun k ↦ ((μ : Measure ℝ) (J k))⁻¹) atTop (𝓝 1) := by
      simpa using hmass.inv
    simpa using ENNReal.Tendsto.mul (ENNReal.Tendsto.pow (n := 2) hinv) (Or.inl (by simp)) hset
      (Or.inr (by simp))
  rw [logarithmicEnergy_def]
  refine ((EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot b))
    (Or.inr (EReal.coe_ne_top b))).tendsto.comp
      ((continuous_coe_ennreal_ereal.tendsto _ |>.comp h₁).prodMk_nhds tendsto_const_nhds)).congr
    fun k ↦ (logarithmicEnergy_eq_of_coe_eq_cond (ν := ν k) rfl).symm

end TauCeti.Probability
