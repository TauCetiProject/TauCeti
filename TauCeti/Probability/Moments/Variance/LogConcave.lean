/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Convex.LogConcave
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Integral.Prod.HalfPlane
import TauCeti.MeasureTheory.Measure.LogConcave
import TauCeti.MeasureTheory.Measure.LogConcave.Hazard
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Moments.Variance.BoundedDensity
import TauCeti.Probability.Moments.Variance.Hoeffding

/-!
# The variance of a one-dimensional log-concave density

For a log-concave probability density `g` on `ℝ` with variance `s²`,
`1/12 ≤ (ess sup g)² s² ≤ 1`. The lower bound holds for every bounded density
(`AEMeasurable.inv_twelve_mul_essSup_sq_le_evariance`); the upper bound is where
log-concavity enters. Both are sharp: uniform densities attain the lower bound
(`TauCeti.essSup_uniformPDF_sq_mul_variance`), exponential densities the upper one
(`TauCeti.essSup_exponentialPDF_sq_mul_variance`). Applied to the marginals `⟪X, θ⟫` of a random
vector, these bounds relate the variance of a marginal to the maximal value of its density, which
is how the isotropic constant of a convex body controls its hyperplane sections.

## The upper bound

Write `F(s) = μ (-∞, s]` and `1 - F(t) = μ (t, ∞)` for `μ = g(x) dx`. For any point `x₀`,
log-concavity makes `F / g` nondecreasing on `(-∞, x₀]` and `(1 - F) / g` nonincreasing on
`[x₀, ∞)` where `g` is positive (`TauCeti.LogConcave.mul_withDensity_Iic_le`,
`TauCeti.LogConcave.mul_withDensity_Ioi_le`):
with `p = F(x₀)`, `q = 1 - p` and `m = g(x₀)`,
`m F(s) ≤ p g(s)` for `s ≤ x₀` and `m (1 - F(t)) ≤ q g(t)` for `t ≥ x₀`. Plugged into Hoeffding's
formula `Var μ = 2 ∫∫_{s < t} F(s) (1 - F(t)) ds dt`
(`MeasureTheory.MemLp.evariance_id_eq_two_mul_lintegral`),
on the three regions `s < t ≤ x₀`, `s ≤ x₀ < t` and `x₀ < s < t`, they give
`m² Var μ ≤ 1 - 2pq ≤ 1`. Equality in the first step holds for the two-sided exponential density
with mode `x₀`, and `1 - 2pq = 1` for a one-sided one.

## Main results

* `TauCeti.LogConcave.sq_mul_evariance_le_one`: `g(x₀)² Var (g(x) dx) ≤ 1` for every `x₀`.
* `TauCeti.LogConcave.essSup_sq_mul_variance_le_one`: `(ess sup g)² Var (g(x) dx) ≤ 1`.
* `TauCeti.LogConcave.one_div_twelve_le_essSup_sq_mul_variance`: `1/12 ≤ (ess sup g)² Var`.

## References

* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Section 2.5.
* S. G. Bobkov and G. P. Chistyakov, *On concentration functions of random variables*, J. Theoret.
  Probab. 28 (2015), 976–988.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.LogConcave

variable {g : ℝ → ℝ≥0∞}

/-- The final arithmetic of the upper bound: with `p + q = 1`, `a ≤ p - p² / 2` and
`b ≤ q - q² / 2`, `p² a + p² q² + q² b ≤ (1 - 2 p q) / 2 ≤ 1 / 2`. -/
private theorem arith_le_inv_two {p q a a' b b' : ℝ≥0∞} (hpq : p + q = 1) (haa' : a + a' = p)
    (ha' : p ^ 2 ≤ 2 * a') (hbb' : b + b' = q) (hb' : q ^ 2 ≤ 2 * b') :
    p ^ 2 * a + p ^ 2 * q * q + q ^ 2 * b ≤ 2⁻¹ := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_self_add)
  have hq : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hpq ▸ le_add_self)
  have ha : a ≠ ∞ := ne_top_of_le_ne_top hp (haa' ▸ le_self_add)
  have ha'' : a' ≠ ∞ := ne_top_of_le_ne_top hp (haa' ▸ le_add_self)
  have hb : b ≠ ∞ := ne_top_of_le_ne_top hq (hbb' ▸ le_self_add)
  have hb'' : b' ≠ ∞ := ne_top_of_le_ne_top hq (hbb' ▸ le_add_self)
  lift p to NNReal using hp
  lift q to NNReal using hq
  lift a to NNReal using ha
  lift a' to NNReal using ha''
  lift b to NNReal using hb
  lift b' to NNReal using hb''
  norm_cast at hpq haa' ha' hbb' hb' ⊢
  rw [← ENNReal.coe_ofNat, ← ENNReal.coe_inv two_ne_zero, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe]
  rw [← NNReal.coe_inj] at hpq haa' hbb'
  rw [← NNReal.coe_le_coe] at ha' hb'
  push_cast at hpq haa' ha' hbb' hb' ⊢
  have h1 : (p : ℝ) ^ 2 * a ≤ (p : ℝ) ^ 2 * (p - p ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h2 : (q : ℝ) ^ 2 * b ≤ (q : ℝ) ^ 2 * (q - q ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hq' : (q : ℝ) = 1 - p := by linarith
  rw [hq'] at h2 ⊢
  nlinarith [mul_nonneg p.coe_nonneg q.coe_nonneg, hq']

/-- The hazard bound on the left, integrated: for `t ≤ x₀`,
`g(x₀) ∫_{s < t} F(s) ds ≤ F(x₀) F(t)`. -/
private theorem mul_setLIntegral_Iio_le (hg : LogConcave g) {t x₀ : ℝ} (ht : t ≤ x₀) :
    g x₀ * ∫⁻ s in Iio t, volume.withDensity g (Iic s) ≤
      volume.withDensity g (Iic t) * volume.withDensity g (Iic x₀) := by
  refine (lintegral_const_mul_le _ _).trans ?_
  calc ∫⁻ s in Iio t, g x₀ * volume.withDensity g (Iic s)
      ≤ ∫⁻ s in Iio t, g s * volume.withDensity g (Iic x₀) :=
        setLIntegral_mono' measurableSet_Iio fun s hs ↦
          hg.mul_withDensity_Iic_le ((mem_Iio.1 hs).le.trans ht)
    _ = (∫⁻ s in Iio t, g s) * volume.withDensity g (Iic x₀) :=
        lintegral_mul_const _ hg.measurable
    _ ≤ volume.withDensity g (Iic t) * volume.withDensity g (Iic x₀) := by
        rw [← withDensity_apply _ measurableSet_Iio]
        gcongr
        exact Iio_subset_Iic_self

/-- The hazard bound on the right, integrated: for `x₀ ≤ s`,
`g(x₀) ∫_{t > s} (1 - F(t)) dt ≤ (1 - F(s)) (1 - F(x₀))`. -/
private theorem mul_setLIntegral_Ioi_le (hg : LogConcave g) {s x₀ : ℝ} (hs : x₀ ≤ s) :
    g x₀ * ∫⁻ t in Ioi s, volume.withDensity g (Ioi t) ≤
      volume.withDensity g (Ioi s) * volume.withDensity g (Ioi x₀) := by
  refine (lintegral_const_mul_le _ _).trans ?_
  calc ∫⁻ t in Ioi s, g x₀ * volume.withDensity g (Ioi t)
      ≤ ∫⁻ t in Ioi s, g t * volume.withDensity g (Ioi x₀) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht ↦
          hg.mul_withDensity_Ioi_le (hs.trans (mem_Ioi.1 ht).le)
    _ = volume.withDensity g (Ioi s) * volume.withDensity g (Ioi x₀) := by
        rw [lintegral_mul_const _ hg.measurable, withDensity_apply _ measurableSet_Ioi,
          withDensity_apply _ measurableSet_Ioi]

/-- **The region `s ≤ x₀`, `s < t` of the upper bound.** With `F(s) = μ (-∞, s]`, `p = F(x₀)`
and `q = 1 - p`,
`g(x₀)² ∫_{s ≤ x₀} F(s) ∫_{t > s} (1 - F(t)) ≤ p² ∫_{t ≤ x₀} (1 - F) dμ + p² q²`. -/
private theorem sq_mul_setLIntegral_Iic_le (hg : LogConcave g) (x₀ : ℝ) :
    g x₀ ^ 2 * ∫⁻ s in Iic x₀, volume.withDensity g (Iic s) *
        ∫⁻ t in Ioi s, volume.withDensity g (Ioi t) ≤
      volume.withDensity g (Iic x₀) ^ 2 *
          (∫⁻ t in Iic x₀, volume.withDensity g (Ioi t) ∂volume.withDensity g) +
        volume.withDensity g (Iic x₀) ^ 2 * volume.withDensity g (Ioi x₀) *
          volume.withDensity g (Ioi x₀) := by
  set μ := volume.withDensity g
  have hgm := hg.measurable
  have hF : Measurable fun s ↦ μ (Iic s) :=
    Monotone.measurable fun _ _ hab ↦ measure_mono (Iic_subset_Iic.2 hab)
  have hG : Measurable fun t ↦ μ (Ioi t) :=
    Antitone.measurable fun _ _ hab ↦ measure_mono (Ioi_subset_Ioi hab)
  set m := g x₀
  set p := μ (Iic x₀)
  set q := μ (Ioi x₀)
  -- Exchange the order of integration over `{s ≤ x₀, s < t}`.
  have hswap : ∫⁻ s in Iic x₀, μ (Iic s) * ∫⁻ t in Ioi s, μ (Ioi t) =
      ∫⁻ t, μ (Ioi t) * ∫⁻ s in Iio t ∩ Iic x₀, μ (Iic s) := by
    have h := (volume.restrict (Iic x₀)).lintegral_lintegral_Ioi_eq_lintegral_lintegral_Iio volume
      (f := fun s t ↦ μ (Iic s) * μ (Ioi t))
      ((hF.comp measurable_fst).mul (hG.comp measurable_snd)).aemeasurable
    simp_rw [lintegral_const_mul _ hG, lintegral_mul_const _ hF,
      Measure.restrict_restrict measurableSet_Iio] at h
    exact h.trans (lintegral_congr fun t ↦ mul_comm _ _)
  rw [hswap]
  refine (lintegral_const_mul_le _ _).trans ?_
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := x₀)), compl_Iic]
  gcongr ?_ + ?_
  · rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hgm hG measurableSet_Iic,
      ← lintegral_const_mul _ (hgm.mul hG)]
    refine setLIntegral_mono' measurableSet_Iic fun t ht ↦ ?_
    rw [inter_eq_left.2 fun s hs ↦ (mem_Iio.1 hs).le.trans ht]
    calc m ^ 2 * (μ (Ioi t) * ∫⁻ s in Iio t, μ (Iic s))
        = μ (Ioi t) * (m * ∫⁻ s in Iio t, μ (Iic s)) * m := by ring
      _ ≤ μ (Ioi t) * (μ (Iic t) * p) * m :=
          mul_le_mul_left (mul_le_mul_right (mul_setLIntegral_Iio_le hg ht) _) _
      _ = μ (Ioi t) * p * (m * μ (Iic t)) := by ring
      _ ≤ μ (Ioi t) * p * (g t * p) := mul_le_mul_right (hg.mul_withDensity_Iic_le ht) _
      _ = p ^ 2 * ((g * fun t ↦ μ (Ioi t)) t) := by simp only [Pi.mul_apply]; ring
  · have hJ : m * ∫⁻ s in Iic x₀, μ (Iic s) ≤ p * p := by
      rw [← restrict_Iio_eq_restrict_Iic]
      exact mul_setLIntegral_Iio_le hg le_rfl
    calc ∫⁻ t in Ioi x₀, m ^ 2 * (μ (Ioi t) * ∫⁻ s in Iio t ∩ Iic x₀, μ (Iic s))
        ≤ ∫⁻ t in Ioi x₀, p ^ 2 * q * g t := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          rw [inter_eq_right.2 (Iic_subset_Iio.2 ht)]
          calc m ^ 2 * (μ (Ioi t) * ∫⁻ s in Iic x₀, μ (Iic s))
              = (m * μ (Ioi t)) * (m * ∫⁻ s in Iic x₀, μ (Iic s)) := by ring
            _ ≤ (g t * q) * (p * p) := mul_le_mul' (hg.mul_withDensity_Ioi_le ht.le) hJ
            _ = p ^ 2 * q * g t := by ring
      _ = p ^ 2 * q * q := by
          rw [lintegral_const_mul _ hgm, ← withDensity_apply _ measurableSet_Ioi]

/-- **The region `x₀ < s < t` of the upper bound.** With `F(s) = μ (-∞, s]` and
`q = 1 - F(x₀)`, `g(x₀)² ∫_{s > x₀} F(s) ∫_{t > s} (1 - F(t)) ≤ q² ∫_{s > x₀} F dμ`. -/
private theorem sq_mul_setLIntegral_Ioi_le (hg : LogConcave g) (x₀ : ℝ) :
    g x₀ ^ 2 * ∫⁻ s in Ioi x₀, volume.withDensity g (Iic s) *
        ∫⁻ t in Ioi s, volume.withDensity g (Ioi t) ≤
      volume.withDensity g (Ioi x₀) ^ 2 *
        ∫⁻ s in Ioi x₀, volume.withDensity g (Iic s) ∂volume.withDensity g := by
  set μ := volume.withDensity g
  have hF : Measurable fun s ↦ μ (Iic s) :=
    Monotone.measurable fun _ _ hab ↦ measure_mono (Iic_subset_Iic.2 hab)
  set m := g x₀
  set q := μ (Ioi x₀)
  refine (lintegral_const_mul_le _ _).trans ?_
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hg.measurable hF measurableSet_Ioi,
    ← lintegral_const_mul _ (hg.measurable.mul hF)]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
  calc m ^ 2 * (μ (Iic s) * ∫⁻ t in Ioi s, μ (Ioi t))
      = μ (Iic s) * (m * ∫⁻ t in Ioi s, μ (Ioi t)) * m := by ring
    _ ≤ μ (Iic s) * (μ (Ioi s) * q) * m :=
        mul_le_mul_left (mul_le_mul_right (mul_setLIntegral_Ioi_le hg hs.le) _) _
    _ = μ (Iic s) * q * (m * μ (Ioi s)) := by ring
    _ ≤ μ (Iic s) * q * (g s * q) := mul_le_mul_right (hg.mul_withDensity_Ioi_le hs.le) _
    _ = q ^ 2 * ((g * fun s ↦ μ (Iic s)) s) := by simp only [Pi.mul_apply]; ring

/-- **The core of the upper bound.** For a log-concave probability density `g` on `ℝ` and any
point `x₀`, `g(x₀)² ∫ F(s) ∫_{t > s} (1 - F(t)) dt ds ≤ 1 / 2`, where `F(s) = μ (-∞, s]` for
`μ = g(x) dx`. -/
private theorem sq_mul_lintegral_le_inv_two (hg : LogConcave g) (h1 : ∫⁻ x, g x = 1) (x₀ : ℝ) :
    g x₀ ^ 2 * ∫⁻ s, volume.withDensity g (Iic s) *
      ∫⁻ t in Ioi s, volume.withDensity g (Ioi t) ≤ 2⁻¹ := by
  set μ := volume.withDensity g
  have : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity h1
  have : NullSingletonClass μ :=
    ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩
  have hG : Measurable fun t ↦ μ (Ioi t) :=
    Antitone.measurable fun _ _ hab ↦ measure_mono (Ioi_subset_Ioi hab)
  have hFG (s : ℝ) : μ (Ioi s) + μ (Iic s) = 1 := by
    rw [← compl_Iic, add_comm, measure_add_measure_compl measurableSet_Iic, measure_univ]
  -- The integrals of `F` and `1 - F` against `μ` on both sides of `x₀`.
  have haa' : (∫⁻ t in Iic x₀, μ (Ioi t) ∂μ) + ∫⁻ t in Iic x₀, μ (Iic t) ∂μ = μ (Iic x₀) := by
    rw [← lintegral_add_left hG]
    simp only [hFG, setLIntegral_const, one_mul]
  have ha' : μ (Iic x₀) ^ 2 ≤ 2 * ∫⁻ t in Iic x₀, μ (Iic t) ∂μ := by
    refine (μ.measure_sq_le_two_mul_setLIntegral_measure_inter_Iic (Iic x₀)).trans_eq ?_
    congr 1
    exact setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
      rw [inter_eq_right.2 (Iic_subset_Iic.2 ht)]
  have hbb' : (∫⁻ s in Ioi x₀, μ (Iic s) ∂μ) + ∫⁻ s in Ioi x₀, μ (Ioi s) ∂μ = μ (Ioi x₀) := by
    rw [add_comm, ← lintegral_add_left hG]
    simp only [hFG, setLIntegral_const, one_mul]
  have hb' : μ (Ioi x₀) ^ 2 ≤ 2 * ∫⁻ s in Ioi x₀, μ (Ioi s) ∂μ := by
    refine (μ.measure_sq_le_two_mul_setLIntegral_measure_inter_Iic (Ioi x₀)).trans_eq ?_
    rw [← μ.setLIntegral_measure_inter_Ici_eq (Ioi x₀)]
    congr 1
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [inter_eq_right.2 (Ici_subset_Ioi.2 ht), ← measure_congr (Ioi_ae_eq_Ici (μ := μ))]
  -- Split the outer integral at `x₀` and bound both parts.
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := x₀)), compl_Iic, mul_add]
  calc g x₀ ^ 2 * (∫⁻ s in Iic x₀, μ (Iic s) * ∫⁻ t in Ioi s, μ (Ioi t)) +
        g x₀ ^ 2 * ∫⁻ s in Ioi x₀, μ (Iic s) * ∫⁻ t in Ioi s, μ (Ioi t)
      ≤ (μ (Iic x₀) ^ 2 * (∫⁻ t in Iic x₀, μ (Ioi t) ∂μ) +
          μ (Iic x₀) ^ 2 * μ (Ioi x₀) * μ (Ioi x₀)) +
          μ (Ioi x₀) ^ 2 * ∫⁻ s in Ioi x₀, μ (Iic s) ∂μ :=
        add_le_add (sq_mul_setLIntegral_Iic_le hg x₀) (sq_mul_setLIntegral_Ioi_le hg x₀)
    _ ≤ 2⁻¹ := arith_le_inv_two (by rw [add_comm]; exact hFG x₀) haa' ha' hbb' hb'

/-- A log-concave probability density on `ℝ` has a finite second moment. -/
private theorem memLp_id_two (hg : LogConcave g) (h1 : ∫⁻ x, g x = 1) :
    MemLp id 2 (volume.withDensity g) :=
  have := isProbabilityMeasure_withDensity h1
  (Measure.HasLogConcaveDensity.of_withDensity hg.measurable hg).memLp_id 2 ENNReal.ofNat_ne_top

/-- **The variance of a log-concave density against its value at any point.** For a log-concave
probability density `g` on `ℝ` and every `x₀ : ℝ`, `g(x₀)² Var (g(x) dx) ≤ 1`. Equality holds for
the exponential density `e^{-x} 1_{x ≥ 0}` at `x₀ = 0`. -/
theorem sq_mul_evariance_le_one (hg : LogConcave g) (h1 : ∫⁻ x, g x = 1) (x₀ : ℝ) :
    g x₀ ^ 2 * evariance id (volume.withDensity g) ≤ 1 := by
  have := isProbabilityMeasure_withDensity h1
  rw [(memLp_id_two hg h1).evariance_id_eq_two_mul_lintegral, mul_left_comm]
  calc 2 * (g x₀ ^ 2 * ∫⁻ s, volume.withDensity g (Iic s) *
        ∫⁻ t in Ioi s, volume.withDensity g (Ioi t)) ≤ 2 * 2⁻¹ := by
        gcongr
        exact sq_mul_lintegral_le_inv_two hg h1 x₀
    _ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- **The upper bound `(ess sup g)² Var ≤ 1`** for a log-concave probability density `g` on `ℝ`,
in `[0, ∞]`. -/
theorem essSup_sq_mul_evariance_le_one (hg : LogConcave g) (h1 : ∫⁻ x, g x = 1) :
    essSup g volume ^ 2 * evariance id (volume.withDensity g) ≤ 1 := by
  refine (mul_le_mul_left (pow_le_pow_left₀ zero_le essSup_le_iSup 2) _).trans ?_
  rw [ENNReal.iSup_pow, ENNReal.iSup_mul]
  exact iSup_le (sq_mul_evariance_le_one hg h1)

/-- **The upper bound `(ess sup g)² Var ≤ 1`.** For a log-concave probability density `g` on `ℝ`,
`(ess sup g)² Var (g(x) dx) ≤ 1`, with equality for exponential densities
(`TauCeti.essSup_exponentialPDF_sq_mul_variance`). -/
theorem essSup_sq_mul_variance_le_one (hg : LogConcave g) (h1 : ∫⁻ x, g x = 1) :
    (essSup g volume).toReal ^ 2 * variance id (volume.withDensity g) ≤ 1 := by
  simpa [variance, ENNReal.toReal_mul, ENNReal.toReal_pow] using
    ENNReal.toReal_mono ENNReal.one_ne_top (essSup_sq_mul_evariance_le_one hg h1)

/-- **The lower bound `1/12 ≤ (ess sup g)² Var`.** For a log-concave probability density `g` on
`ℝ`, `1/12 ≤ (ess sup g)² Var (g(x) dx)`, with equality for uniform densities
(`TauCeti.essSup_uniformPDF_sq_mul_variance`). Log-concavity is used only to make the essential
supremum and the variance finite; see `AEMeasurable.inv_twelve_mul_essSup_sq_le_evariance`. -/
theorem one_div_twelve_le_essSup_sq_mul_variance (hg : LogConcave g) (h1 : ∫⁻ x, g x = 1) :
    1 / 12 ≤ (essSup g volume).toReal ^ 2 * variance id (volume.withDensity g) := by
  have := isProbabilityMeasure_withDensity h1
  have hv : evariance id (volume.withDensity g) ≠ ∞ := (memLp_id_two hg h1).evariance_ne_top
  have h := hg.measurable.aemeasurable.inv_twelve_mul_essSup_sq_le_evariance h1
  set M := essSup g volume
  -- The essential supremum is finite, by the exponential decay of `g`.
  have hM : M ≠ ∞ := by
    obtain ⟨A, b, hA, hb, hle⟩ := hg.exists_le_mul_exp_neg_mul_norm (μ := volume)
      (by simp [h1]) (by simp [h1])
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := A))
      (essSup_le_of_ae_le (ENNReal.ofReal A) (.of_forall fun x ↦ ?_))
    refine (hle x).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_of_le_one_right hA.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hb.le (norm_nonneg x))))
  -- It is nonzero, since the variance is finite.
  have hM0 : M ≠ 0 := by
    rintro h0
    rw [h0] at h
    exact hv (top_le_iff.1 (by simpa using h))
  have hm : 0 < M.toReal := ENNReal.toReal_pos hM0 hM
  have h' := ENNReal.toReal_mono hv h
  rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h'
  calc 1 / 12 = M.toReal ^ 2 * (12 * M.toReal ^ 2)⁻¹ := by field_simp
    _ ≤ M.toReal ^ 2 * variance id (volume.withDensity g) := by
        gcongr
        exact h'

end TauCeti.LogConcave
