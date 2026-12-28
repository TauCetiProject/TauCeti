/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Probability.Moments.Variance.BoundedDensity
public import TauCeti.Probability.Moments.Variance.Hoeffding
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Measure.LogConcave

/-!
# The variance and the density at the barycenter of a one-dimensional log-concave density

For a log-concave probability density `g` on `ℝ` with variance `s²`,
`1/12 ≤ (ess sup g)² s² ≤ 1`. The lower bound holds for every bounded density
(`ProbabilityTheory.inv_twelve_mul_essSup_sq_le_evariance`); the upper bound is where
log-concavity enters. Both are sharp: uniform densities attain the lower bound, exponential
densities the upper one. Applied to the marginals `⟪X, θ⟫` of a random vector, these bounds relate
the variance of a marginal to the maximal value of its density, which is how the isotropic constant
of a convex body controls its hyperplane sections.

## The upper bound

Write `F(s) = μ (-∞, s]` and `1 - F(t) = μ (t, ∞)` for `μ = g(x) dx`. For any point `x₀`,
log-concavity makes `F / g` nondecreasing on `(-∞, x₀]` and `(1 - F) / g` nonincreasing on
`[x₀, ∞)` (`TauCeti.LogConcave.mul_withDensity_Iic_le`,
`TauCeti.LogConcave.mul_withDensity_Ioi_le`):
with `p = F(x₀)`, `q = 1 - p` and `m = g(x₀)`,
`m F(s) ≤ p g(s)` for `s ≤ x₀` and `m (1 - F(t)) ≤ q g(t)` for `t ≥ x₀`. Both follow from the total
positivity of order two of `(x, y) ↦ g(x - y)`. Plugged into Hoeffding's formula
`Var μ = 2 ∫∫_{s < t} F(s) (1 - F(t)) ds dt`
(`ProbabilityTheory.evariance_id_eq_two_mul_lintegral`),
on the three regions `s < t ≤ x₀`, `s ≤ x₀ < t` and `x₀ < s < t`, they give
`m² Var μ ≤ 1 - 2pq ≤ 1`. Equality in the first step holds for the two-sided exponential density
with mode `x₀`, and `1 - 2pq = 1` for a one-sided one.

## Main results

* `TauCeti.LogConcave.sq_mul_evariance_le_one`: `g(x₀)² Var (g(x) dx) ≤ 1` for every `x₀`.
* `TauCeti.LogConcave.essSup_sq_mul_variance_le_one`: `(ess sup g)² Var (g(x) dx) ≤ 1`.
* `TauCeti.LogConcave.one_div_twelve_le_essSup_sq_mul_variance`: `1/12 ≤ (ess sup g)² Var`.
* `TauCeti.essSup_uniformPDF_sq_mul_variance`, `TauCeti.essSup_exponentialPDF_sq_mul_variance`:
  the uniform density gives `1/12` and the exponential density gives `1`.
* `TauCeti.LogConcave.exp_neg_one_mul_essSup_le`: if `g(x) dx` has barycenter `0`, then
  `e⁻¹ ess sup g ≤ g(0)`.
* `TauCeti.integral_id_withDensity_exponentialPDF_add_inv`,
  `TauCeti.exponentialPDF_inv_eq_exp_neg_one_mul_essSup`: the exponential density translated to
  its barycenter attains this bound.

## The density at the barycenter

This is the one-dimensional case of Fradelizi's theorem. Let `x₁ > 0` (the case `x₁ < 0` follows
by reflection). Log-concavity bounds `g` below by `g(0)^{1 - x/x₁} g(x₁)^{x/x₁}` on `[0, x₁]` and
above by the same exponential on `(-∞, 0]`. If `g(x₁) > e g(0)`, the rate `a` of that exponential
exceeds `1/x₁`, and comparing the first moments of the positive and negative parts gives
`∫ x⁻ g < ∫ x⁺ g`, which contradicts the barycenter being `0`. Hence `g(x₁) ≤ e g(0)` for every
`x₁`, so `ess sup g ≤ e g(0)`.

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

/-- The mass of `(-∞, s]` under `g(x) dx`, as `∫_{u ≥ 0} g(s - u) du`. -/
private theorem setLIntegral_Iic_eq (g : ℝ → ℝ≥0∞) (s : ℝ) :
    ∫⁻ x in Iic s, g x = ∫⁻ u in Ici 0, g (s - u) := by
  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici,
    ← lintegral_sub_left_eq_self _ s]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : 0 ≤ u
  · rw [indicator_of_mem (show s - u ∈ Iic s from mem_Iic.2 (by linarith)),
      indicator_of_mem (mem_Ici.2 hu)]
  · rw [indicator_of_notMem (show s - u ∉ Iic s by simp; linarith),
      indicator_of_notMem (show u ∉ Ici 0 by simpa using hu)]

/-- The mass of `(s, ∞)` under `g(x) dx`, as `∫_{u > 0} g(s + u) du`. -/
private theorem setLIntegral_Ioi_eq (g : ℝ → ℝ≥0∞) (s : ℝ) :
    ∫⁻ x in Ioi s, g x = ∫⁻ u in Ioi 0, g (s + u) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_left_eq_self _ s]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : 0 < u
  · rw [indicator_of_mem (show s + u ∈ Ioi s from mem_Ioi.2 (by linarith)),
      indicator_of_mem (mem_Ioi.2 hu)]
  · rw [indicator_of_notMem (show s + u ∉ Ioi s by simp; linarith),
      indicator_of_notMem (show u ∉ Ioi 0 by simpa using hu)]

/-- **`F / g` is nondecreasing to the left of any point.** For a log-concave `g` on `ℝ` and
`s ≤ x₀`, `g(x₀) μ (-∞, s] ≤ g(s) μ (-∞, x₀]`, where `μ = g(x) dx`. -/
theorem mul_withDensity_Iic_le (hg : LogConcave g) {s x₀ : ℝ} (hs : s ≤ x₀) :
    g x₀ * volume.withDensity g (Iic s) ≤ g s * volume.withDensity g (Iic x₀) := by
  have hgm := hg.measurable
  rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
    setLIntegral_Iic_eq, setLIntegral_Iic_eq, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ici fun u hu ↦ ?_
  have h := hg.mul_le_mul_add_sub (s := s - u) (u := s) (t := x₀) (by linarith [mem_Ici.1 hu]) hs
  rw [show s - u + x₀ - s = x₀ - u by ring] at h
  exact (mul_comm _ _).trans_le h

/-- **`(1 - F) / g` is nonincreasing to the right of any point.** For a log-concave `g` on `ℝ`
and `x₀ ≤ t`, `g(x₀) μ (t, ∞) ≤ g(t) μ (x₀, ∞)`, where `μ = g(x) dx`. -/
theorem mul_withDensity_Ioi_le (hg : LogConcave g) {t x₀ : ℝ} (ht : x₀ ≤ t) :
    g x₀ * volume.withDensity g (Ioi t) ≤ g t * volume.withDensity g (Ioi x₀) := by
  have hgm := hg.measurable
  rw [withDensity_apply _ measurableSet_Ioi, withDensity_apply _ measurableSet_Ioi,
    setLIntegral_Ioi_eq g t, setLIntegral_Ioi_eq g x₀, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_
  have h := hg.mul_le_mul_add_sub (s := x₀) (u := t) (t := t + u) ht (by linarith [mem_Ioi.1 hu])
  rwa [show x₀ + (t + u) - t = x₀ + u by ring] at h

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

/-- Exchanging the order of integration in the part `s ≤ x₀` of Hoeffding's double integral. -/
private theorem setLIntegral_Iic_mul_lintegral_Ioi_eq {F G : ℝ → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) (x₀ : ℝ) :
    ∫⁻ s in Iic x₀, F s * ∫⁻ t in Ioi s, G t = ∫⁻ t, G t * ∫⁻ s in Iic x₀ ∩ Iio t, F s := by
  have h := lintegral_lintegral_Ioi_eq_lintegral_lintegral_Iio volume volume
    (f := fun s t ↦ (Iic x₀).indicator F s * G t)
    (((hF.indicator measurableSet_Iic).comp measurable_fst).mul (hG.comp measurable_snd))
  convert h using 1
  · rw [← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun s ↦ ?_
    rw [lintegral_const_mul _ hG]
    by_cases hs : s ∈ Iic x₀ <;> simp [hs]
  · refine lintegral_congr fun t ↦ ?_
    rw [lintegral_mul_const _ (hF.indicator measurableSet_Iic),
      setLIntegral_indicator measurableSet_Iic, mul_comm]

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
  rw [setLIntegral_Iic_mul_lintegral_Ioi_eq hF hG]
  refine (lintegral_const_mul_le _ _).trans ?_
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := x₀)), compl_Iic]
  gcongr ?_ + ?_
  · rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hgm hG measurableSet_Iic,
      ← lintegral_const_mul _ (hgm.mul hG)]
    refine setLIntegral_mono' measurableSet_Iic fun t ht ↦ ?_
    rw [inter_eq_right.2 fun s hs ↦ (mem_Iio.1 hs).le.trans ht]
    calc m ^ 2 * (μ (Ioi t) * ∫⁻ s in Iio t, μ (Iic s))
        = μ (Ioi t) * (m * ∫⁻ s in Iio t, μ (Iic s)) * m := by ring
      _ ≤ μ (Ioi t) * (μ (Iic t) * p) * m :=
          mul_le_mul_left (mul_le_mul_right (mul_setLIntegral_Iio_le hg ht) _) _
      _ = μ (Ioi t) * p * (m * μ (Iic t)) := by ring
      _ ≤ μ (Ioi t) * p * (g t * p) := mul_le_mul_right (hg.mul_withDensity_Iic_le ht) _
      _ = p ^ 2 * ((g * fun t ↦ μ (Ioi t)) t) := by simp only [Pi.mul_apply]; ring
  · have hJ : m * ∫⁻ s in Iic x₀, μ (Iic s) ≤ p * p := by
      refine (lintegral_const_mul_le _ _).trans ?_
      calc ∫⁻ s in Iic x₀, m * μ (Iic s) ≤ ∫⁻ s in Iic x₀, g s * p :=
            setLIntegral_mono' measurableSet_Iic fun s hs ↦ hg.mul_withDensity_Iic_le hs
        _ = p * p := by rw [lintegral_mul_const _ hgm, ← withDensity_apply _ measurableSet_Iic]
    calc ∫⁻ t in Ioi x₀, m ^ 2 * (μ (Ioi t) * ∫⁻ s in Iic x₀ ∩ Iio t, μ (Iic s))
        ≤ ∫⁻ t in Ioi x₀, p ^ 2 * q * g t := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          rw [inter_eq_left.2 (Iic_subset_Iio.2 ht)]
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
  set μ := volume.withDensity g with hμ
  have : IsProbabilityMeasure μ :=
    ⟨by rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]⟩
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
    refine (measure_sq_le_two_mul_setLIntegral_measure_inter_Iic μ measurableSet_Iic).trans_eq ?_
    congr 1
    exact setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
      rw [inter_eq_right.2 (Iic_subset_Iic.2 ht)]
  have hbb' : (∫⁻ s in Ioi x₀, μ (Iic s) ∂μ) + ∫⁻ s in Ioi x₀, μ (Ioi s) ∂μ = μ (Ioi x₀) := by
    rw [add_comm, ← lintegral_add_left hG]
    simp only [hFG, setLIntegral_const, one_mul]
  have hb' : μ (Ioi x₀) ^ 2 ≤ 2 * ∫⁻ s in Ioi x₀, μ (Ioi s) ∂μ := by
    refine (measure_sq_le_two_mul_setLIntegral_measure_inter_Iic μ measurableSet_Ioi).trans_eq ?_
    rw [← setLIntegral_measure_inter_Ici_eq μ measurableSet_Ioi]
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

/-- A log-concave probability density on `ℝ` defines a probability measure. -/
private theorem isProbabilityMeasure_withDensity (h1 : ∫⁻ x, g x = 1) :
    IsProbabilityMeasure (volume.withDensity g) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]⟩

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
  rw [evariance_id_eq_two_mul_lintegral (memLp_id_two hg h1), mul_left_comm]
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
  rw [sq, ENNReal.iSup_mul, ENNReal.iSup_mul]
  refine iSup_le fun x ↦ ?_
  rw [ENNReal.mul_iSup, ENNReal.iSup_mul]
  refine iSup_le fun y ↦ ?_
  rcases le_total (g x) (g y) with h | h
  · exact (mul_le_mul_left (mul_le_mul_left h _) _).trans
      ((sq (g y)).symm ▸ sq_mul_evariance_le_one hg h1 y)
  · exact (mul_le_mul_left (mul_le_mul_right h _) _).trans
      ((sq (g x)).symm ▸ sq_mul_evariance_le_one hg h1 x)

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
supremum and the variance finite; see `ProbabilityTheory.inv_twelve_mul_essSup_sq_le_evariance`. -/
theorem one_div_twelve_le_essSup_sq_mul_variance (hg : LogConcave g) (h1 : ∫⁻ x, g x = 1) :
    1 / 12 ≤ (essSup g volume).toReal ^ 2 * variance id (volume.withDensity g) := by
  have := isProbabilityMeasure_withDensity h1
  have hv : evariance id (volume.withDensity g) ≠ ∞ := (memLp_id_two hg h1).evariance_ne_top
  have h := inv_twelve_mul_essSup_sq_le_evariance hg.measurable.aemeasurable h1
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

/-! ### The value at the barycenter -/

/-- A log-concave probability density on `ℝ` is finite everywhere, by its exponential decay. -/
private theorem ne_top (hg : LogConcave g) (h1 : ∫⁻ x, g x = 1) (x : ℝ) : g x ≠ ∞ := by
  obtain ⟨A, b, -, -, hle⟩ := hg.exists_le_mul_exp_neg_mul_norm (μ := volume)
    (by simp [h1]) (by simp [h1])
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle x)

/-- Log-concavity of a finite function on `ℝ`, for real values. -/
private theorem toReal_rpow_mul_toReal_rpow_le (hg : LogConcave g) (hfin : ∀ x, g x ≠ ∞)
    {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (g x).toReal ^ a * (g y).toReal ^ b ≤ (g (a * x + b * y)).toReal := by
  have h := ENNReal.toReal_mono (hfin _) (hg.rpow_mul_rpow_le ha hb hab (x := x) (y := y))
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, smul_eq_mul,
    smul_eq_mul] at h

/-- `∫_0^∞ x e^{-a x} dx = 1 / a²`, as a lower integral. -/
private theorem lintegral_Ioi_ofReal_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (x * Real.exp (-(a * x))) = ENNReal.ofReal (1 / a ^ 2) := by
  have hI : ∫ x in Ioi 0, x * Real.exp (-(a * x)) = 1 / a ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos ha
    norm_num at h
    rw [one_div]
    exact h
  rw [← hI, ofReal_integral_eq_lintegral_ofReal]
  · exact Integrable.of_integral_ne_zero (by rw [hI]; positivity)
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun x hx ↦ by simpa using mul_nonneg (le_of_lt hx) (Real.exp_pos _).le)

/-- `∫_0^c x e^{a x} dx = (c / a - 1 / a²) e^{a c} + 1 / a²`. -/
private theorem integral_mul_exp {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    ∫ x in (0 : ℝ)..c, x * Real.exp (a * x) =
      (c / a - 1 / a ^ 2) * Real.exp (a * c) + 1 / a ^ 2 := by
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ (x / a - 1 / a ^ 2) * Real.exp (a * x))
      (x * Real.exp (a * x)) x := by
    have h := (((hasDerivAt_id' x).div_const a).sub_const (1 / a ^ 2)).mul
      ((hasDerivAt_id' x).const_mul a).exp
    convert h using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    ((by fun_prop : Continuous fun x ↦ x * Real.exp (a * x)).intervalIntegrable _ _)]
  simp

/-- Log-concavity along the segment from `s < 0` to `x₁ > 0`, evaluated at `0`. -/
private theorem toReal_rpow_mul_toReal_rpow_le_zero (hg : LogConcave g) (hfin : ∀ x, g x ≠ ∞)
    {x₁ s : ℝ} (hx₁ : 0 < x₁) (hs : s < 0) :
    (g s).toReal ^ (x₁ / (x₁ - s)) * (g x₁).toReal ^ (-s / (x₁ - s)) ≤ (g 0).toReal := by
  have hxs : 0 < x₁ - s := by linarith
  have h := toReal_rpow_mul_toReal_rpow_le hg hfin (x := s) (y := x₁) (a := x₁ / (x₁ - s))
    (b := -s / (x₁ - s)) (div_pos hx₁ hxs).le (div_nonneg (by linarith) hxs.le)
    (by field_simp; ring)
  rwa [show x₁ / (x₁ - s) * s + -s / (x₁ - s) * x₁ = 0 by field_simp; ring] at h

/-- If a log-concave probability density on `ℝ` has no larger first moment on the right of `0`
than on the left, and `g(0) < g(x₁)` for some `x₁ > 0`, then `g(0) ≠ 0`: otherwise `g` would
vanish on `(-∞, 0]`, hence have no first moment there, hence vanish almost everywhere. -/
private theorem ne_zero_of_lt (hg : LogConcave g) (h1 : ∫⁻ x, g x = 1)
    (hE : ∫⁻ x, g x * ENNReal.ofReal x ≤ ∫⁻ x, g x * ENNReal.ofReal (-x))
    {x₁ : ℝ} (hx₁ : 0 < x₁) (hlt : g 0 < g x₁) : g 0 ≠ 0 := by
  intro hm0
  have hgm := hg.measurable
  have hfin := ne_top hg h1
  have hM : 0 < (g x₁).toReal := ENNReal.toReal_pos (pos_of_gt hlt).ne' (hfin x₁)
  have hneg (s : ℝ) (hs : s ≤ 0) : g s = 0 := by
    rcases hs.eq_or_lt with rfl | hs
    · exact hm0
    have hxs : 0 < x₁ - s := by linarith
    have h := toReal_rpow_mul_toReal_rpow_le_zero hg hfin hx₁ hs
    rw [hm0, ENNReal.toReal_zero] at h
    have h' : (g s).toReal ^ (x₁ / (x₁ - s)) = 0 := by
      have hpos : 0 < (g x₁).toReal ^ (-s / (x₁ - s)) := Real.rpow_pos_of_pos hM _
      nlinarith [Real.rpow_nonneg (g s).toReal_nonneg (x₁ / (x₁ - s))]
    rw [Real.rpow_eq_zero (g s).toReal_nonneg (div_pos hx₁ hxs).ne',
      ENNReal.toReal_eq_zero_iff] at h'
    exact h'.resolve_right (hfin s)
  have hE0 : ∫⁻ x, g x * ENNReal.ofReal x = 0 := by
    refine le_antisymm (hE.trans_eq (lintegral_eq_zero_iff (by fun_prop) |>.2
      (.of_forall fun x ↦ ?_))) zero_le
    rcases le_or_gt x 0 with hx | hx
    · simp [hneg x hx]
    · simp [ENNReal.ofReal_of_nonpos (by linarith : -x ≤ 0)]
  have hae : ∀ᵐ x, g x = 0 := by
    filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 hE0] with x hx
    rcases le_or_gt x 0 with hx0 | hx0
    · exact hneg x hx0
    · simpa [ENNReal.ofReal_eq_zero, not_le.2 hx0] using hx
  simp [lintegral_congr_ae hae] at h1

/-- On `(-∞, 0]`, a finite log-concave function lies below the exponential `m e^{a s}` through
its values `m = g(0) > 0` and `g(x₁)` at `0` and `x₁ > 0`. -/
private theorem le_ofReal_mul_exp_of_nonpos (hg : LogConcave g) (hfin : ∀ x, g x ≠ ∞)
    {x₁ s : ℝ} (hx₁ : 0 < x₁) (hm : 0 < (g 0).toReal) (hM : 0 < (g x₁).toReal) (hs : s ≤ 0) :
    g s ≤ ENNReal.ofReal ((g 0).toReal *
      Real.exp (Real.log ((g x₁).toReal / (g 0).toReal) / x₁ * s)) := by
  set m := (g 0).toReal
  set M := (g x₁).toReal
  set a := Real.log (M / m) / x₁ with ha_def
  rcases hs.eq_or_lt with rfl | hs
  · simp [m, ENNReal.ofReal_toReal (hfin 0)]
  rw [← ENNReal.ofReal_toReal (hfin s)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases (g s).toReal_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  have hxs : 0 < x₁ - s := by linarith
  have h := Real.log_le_log (by positivity) (toReal_rpow_mul_toReal_rpow_le_zero hg hfin hx₁ hs)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hpos, Real.log_rpow hM] at h
  rw [← Real.exp_log hpos, ← Real.exp_log hm, ← Real.exp_add, Real.exp_le_exp]
  have key : x₁ / (x₁ - s) *
      (Real.log (g s).toReal - (Real.log m + a * s)) =
      x₁ / (x₁ - s) * Real.log (g s).toReal + -s / (x₁ - s) * Real.log M - Real.log m := by
    rw [ha_def, Real.log_div hM.ne' hm.ne']
    field_simp
    ring
  have hcoef : 0 < x₁ / (x₁ - s) := div_pos hx₁ hxs
  nlinarith

/-- On `[0, x₁]`, a finite log-concave function lies above the exponential `m e^{a t}` through
its values `m = g(0) > 0` and `g(x₁)` at `0` and `x₁ > 0`. -/
private theorem ofReal_mul_exp_le_of_mem_Icc (hg : LogConcave g) (hfin : ∀ x, g x ≠ ∞)
    {x₁ t : ℝ} (hx₁ : 0 < x₁) (hm : 0 < (g 0).toReal) (hM : 0 < (g x₁).toReal)
    (ht : t ∈ Icc 0 x₁) :
    ENNReal.ofReal ((g 0).toReal *
      Real.exp (Real.log ((g x₁).toReal / (g 0).toReal) / x₁ * t)) ≤ g t := by
  set m := (g 0).toReal
  set M := (g x₁).toReal
  set θ := t / x₁
  have hθ0 : 0 ≤ θ := div_nonneg ht.1 hx₁.le
  have hθ1 : θ ≤ 1 := (div_le_one hx₁).2 ht.2
  have h := toReal_rpow_mul_toReal_rpow_le hg hfin (x := 0) (y := x₁) (sub_nonneg.2 hθ1) hθ0
    (by ring)
  rw [show (1 - θ) * 0 + θ * x₁ = t by simp only [θ]; field_simp; ring] at h
  rw [← ENNReal.ofReal_toReal (hfin t)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) h)
  rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos hM, ← Real.exp_add,
    ← Real.exp_log hm, ← Real.exp_add, Real.exp_log hm]
  congr 1
  rw [Real.log_div hM.ne' hm.ne']
  simp only [θ]
  field_simp
  ring

/-- A function bounded by `m e^{a s}` on `(-∞, 0]`, with `a > 0`, has first moment at most
`m / a²` on `(-∞, 0]`. -/
private theorem lintegral_mul_ofReal_neg_le {f : ℝ → ℝ≥0∞} {m a : ℝ} (hm : 0 ≤ m) (ha : 0 < a)
    (hf : ∀ s ≤ 0, f s ≤ ENNReal.ofReal (m * Real.exp (a * s))) :
    ∫⁻ x, f x * ENNReal.ofReal (-x) ≤ ENNReal.ofReal (m * (1 / a ^ 2)) := by
  calc ∫⁻ x, f x * ENNReal.ofReal (-x)
      ≤ ∫⁻ x, (Ioi 0).indicator
          (fun x ↦ ENNReal.ofReal (x * (m * Real.exp (-(a * x))))) (-x) := by
        refine lintegral_mono fun x ↦ ?_
        rcases le_or_gt 0 x with hx | hx
        · simp [ENNReal.ofReal_of_nonpos (neg_nonpos.2 hx)]
        · rw [indicator_of_mem (show -x ∈ Ioi 0 by simpa using hx),
            ENNReal.ofReal_mul (neg_nonneg.2 hx.le), mul_comm (ENNReal.ofReal (-x))]
          refine mul_le_mul_left ?_ _
          convert hf x hx.le using 4
          ring
    _ = ∫⁻ x in Ioi 0, ENNReal.ofReal (x * (m * Real.exp (-(a * x)))) := by
        rw [lintegral_neg_eq_self, lintegral_indicator measurableSet_Ioi]
    _ = ENNReal.ofReal (m * (1 / a ^ 2)) := by
        rw [ENNReal.ofReal_mul hm, ← lintegral_Ioi_ofReal_mul_exp_neg ha,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [← ENNReal.ofReal_mul hm]
        ring_nf

/-- A function bounded below by `m e^{a t}` on `[0, x₁]` has first moment at least
`m ((x₁ / a - 1 / a²) e^{a x₁} + 1 / a²)`. -/
private theorem ofReal_le_lintegral_mul_ofReal {f : ℝ → ℝ≥0∞} {m a x₁ : ℝ} (hm : 0 ≤ m)
    (ha : a ≠ 0) (hx₁ : 0 ≤ x₁)
    (hf : ∀ t ∈ Icc 0 x₁, ENNReal.ofReal (m * Real.exp (a * t)) ≤ f t) :
    ENNReal.ofReal (m * ((x₁ / a - 1 / a ^ 2) * Real.exp (a * x₁) + 1 / a ^ 2)) ≤
      ∫⁻ x, f x * ENNReal.ofReal x := by
  calc ENNReal.ofReal (m * ((x₁ / a - 1 / a ^ 2) * Real.exp (a * x₁) + 1 / a ^ 2))
      = ∫⁻ x in Icc 0 x₁, ENNReal.ofReal (m * Real.exp (a * x)) * ENNReal.ofReal x := by
        rw [← integral_mul_exp ha, ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hx₁, ← integral_Icc_eq_integral_Ioc,
          ofReal_integral_eq_lintegral_ofReal]
        · refine setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          ring_nf
        · exact (by fun_prop : Continuous fun x ↦ m * (x * Real.exp (a * x))).integrableOn_Icc
        · exact (ae_restrict_iff' measurableSet_Icc).2
            (.of_forall fun x hx ↦ by
              simpa using mul_nonneg hm (mul_nonneg hx.1 (by positivity)))
    _ ≤ ∫⁻ x in Icc 0 x₁, f x * ENNReal.ofReal x :=
        setLIntegral_mono' measurableSet_Icc fun x hx ↦ mul_le_mul_left (hf x hx) _
    _ ≤ ∫⁻ x, f x * ENNReal.ofReal x := setLIntegral_le_lintegral _ _

/-- **The one-dimensional comparison with exponential densities.** Let `g` be a log-concave
probability density on `ℝ` whose mass on the right of `0` has no larger first moment than its mass
on the left. Then `g(x₁) ≤ e g(0)` for every `x₁ > 0`.

If `L = log (g(x₁) / g(0)) > 0`, log-concavity gives `g(t) ≥ g(0) e^{L t / x₁}` on `[0, x₁]` and
`g(s) ≤ g(0) e^{L s / x₁}` for `s ≤ 0`, so the two first moments compare as
`g(0) (x₁ / L)² ((L - 1) e^L + 1) ≤ g(0) (x₁ / L)²`, which forces `L ≤ 1`. -/
private theorem le_exp_one_mul_of_pos (hg : LogConcave g) (h1 : ∫⁻ x, g x = 1)
    (hE : ∫⁻ x, g x * ENNReal.ofReal x ≤ ∫⁻ x, g x * ENNReal.ofReal (-x))
    {x₁ : ℝ} (hx₁ : 0 < x₁) : g x₁ ≤ ENNReal.ofReal (Real.exp 1) * g 0 := by
  have hfin := ne_top hg h1
  rcases le_or_gt (g x₁) (g 0) with h | hlt
  · exact h.trans (le_mul_of_one_le_left zero_le
      (ENNReal.one_le_ofReal.2 (Real.one_le_exp zero_le_one)))
  -- Now `0 < g(0) < g(x₁) < ∞`; set `L = log (g(x₁) / g(0))` and `a = L / x₁`.
  have hm : 0 < (g 0).toReal := ENNReal.toReal_pos (ne_zero_of_lt hg h1 hE hx₁ hlt) (hfin 0)
  have hmM : (g 0).toReal < (g x₁).toReal := ENNReal.toReal_strict_mono (hfin x₁) hlt
  have hM := hm.trans hmM
  have hL : 0 < Real.log ((g x₁).toReal / (g 0).toReal) :=
    Real.log_pos ((one_lt_div hm).2 hmM)
  have ha : 0 < Real.log ((g x₁).toReal / (g 0).toReal) / x₁ := div_pos hL hx₁
  -- Comparing the two first moments forces `L ≤ 1`.
  have hcmp := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    (((ofReal_le_lintegral_mul_ofReal hm.le ha.ne' hx₁.le fun t ht ↦
      ofReal_mul_exp_le_of_mem_Icc hg hfin hx₁ hm hM ht).trans hE).trans
      (lintegral_mul_ofReal_neg_le hm.le ha fun s hs ↦
        le_ofReal_mul_exp_of_nonpos hg hfin hx₁ hm hM hs))
  set m := (g 0).toReal
  set M := (g x₁).toReal
  set L := Real.log (M / m)
  set a := L / x₁
  have hax : a * x₁ = L := by simp only [a]; field_simp
  rw [hax] at hcmp
  have hL1 : L ≤ 1 := by
    have h2 : (x₁ / a - 1 / a ^ 2) * Real.exp L ≤ 0 := by nlinarith
    have h3 : x₁ / a ≤ 1 / a ^ 2 := by
      by_contra hc
      have := mul_pos (sub_pos.2 (not_le.1 hc)) (Real.exp_pos L)
      linarith
    rw [div_le_div_iff₀ ha (by positivity)] at h3
    nlinarith
  have hMm : M ≤ Real.exp 1 * m := by
    have := Real.exp_le_exp.2 hL1
    rwa [Real.exp_log (div_pos hM hm), div_le_iff₀ hm] at this
  rw [← ENNReal.ofReal_toReal (hfin x₁), ← ENNReal.ofReal_toReal (hfin 0),
    ← ENNReal.ofReal_mul (Real.exp_pos 1).le]
  exact ENNReal.ofReal_le_ofReal hMm

/-- **The density at the barycenter, in dimension one.** A log-concave probability density `g` on
`ℝ` whose barycenter is `0` satisfies `e⁻¹ ess sup g ≤ g(0)`. Equality holds for the exponential
density `e^{-(x+1)} 1_{x ≥ -1}`, whose barycenter is `0`. -/
theorem exp_neg_one_mul_essSup_le (hg : LogConcave g) (h1 : ∫⁻ x, g x = 1)
    (hbar : ∫ x, x ∂volume.withDensity g = 0) :
    ENNReal.ofReal (Real.exp (-1)) * essSup g volume ≤ g 0 := by
  have hgm := hg.measurable
  have := isProbabilityMeasure_withDensity h1
  have hint : Integrable id (volume.withDensity g) := (memLp_id_two hg h1).integrable one_le_two
  -- The barycenter condition says that the first moments on both sides of `0` agree.
  have hE : ∫⁻ x, g x * ENNReal.ofReal x = ∫⁻ x, g x * ENNReal.ofReal (-x) := by
    have h0 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
    simp only [id] at h0
    rw [h0, sub_eq_zero,
      ENNReal.toReal_eq_toReal_iff' (by simpa using hint.lintegral_lt_top.ne)
        (by simpa using hint.neg.lintegral_lt_top.ne),
      lintegral_withDensity_eq_lintegral_mul₀ hgm.aemeasurable (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul₀ hgm.aemeasurable (by fun_prop)] at hbar
    exact hbar
  -- The reflected density `x ↦ g (-x)` satisfies the same hypotheses.
  have hg' : LogConcave fun x ↦ g (-x) := by
    rw [logConcave_def]
    intro x y a b ha hb hab
    simpa [smul_eq_mul, neg_add, add_comm] using hg.rpow_mul_rpow_le ha hb hab (x := -x) (y := -y)
  have h1' : ∫⁻ x, g (-x) = 1 := by rw [lintegral_neg_eq_self, h1]
  have hE' : ∫⁻ x, g (-x) * ENNReal.ofReal x = ∫⁻ x, g (-x) * ENNReal.ofReal (-x) := by
    calc ∫⁻ x, g (-x) * ENNReal.ofReal x = ∫⁻ x, g x * ENNReal.ofReal (-x) := by
          rw [← lintegral_neg_eq_self]
          simp
      _ = ∫⁻ x, g x * ENNReal.ofReal x := hE.symm
      _ = ∫⁻ x, g (-x) * ENNReal.ofReal (-x) := by
          rw [← lintegral_neg_eq_self]
  have hle (x₁ : ℝ) : g x₁ ≤ ENNReal.ofReal (Real.exp 1) * g 0 := by
    rcases lt_trichotomy x₁ 0 with hx | rfl | hx
    · simpa using le_exp_one_mul_of_pos hg' h1' hE'.le (neg_pos.2 hx)
    · exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp zero_le_one))
    · exact le_exp_one_mul_of_pos hg h1 hE.le hx
  calc ENNReal.ofReal (Real.exp (-1)) * essSup g volume
      ≤ ENNReal.ofReal (Real.exp (-1)) * (ENNReal.ofReal (Real.exp 1) * g 0) :=
        mul_le_mul_right (essSup_le_of_ae_le _ (.of_forall hle)) _
    _ = g 0 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp

end TauCeti.LogConcave

namespace TauCeti

/-- The essential supremum of the exponential density of rate `r > 0` is its value `r` at `0`. -/
theorem essSup_exponentialPDF {r : ℝ} (hr : 0 < r) :
    essSup (exponentialPDF r) volume = ENNReal.ofReal r := by
  refine le_antisymm (essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)) ?_
  · rw [exponentialPDF_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with hx
    · exact mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.2 (by nlinarith))
    · exact hr.le
  -- At `x > 0` the density is continuous, so it is at most its essential supremum; let `x → 0⁺`.
  have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal (r * Real.exp (-(r * x))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ ENNReal.ofReal (r * Real.exp (-(r * x))))
      (nhdsWithin 0 (Ioi 0)) (nhds (ENNReal.ofReal r)) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  have hx' : exponentialPDF r =ᶠ[nhds x] fun y ↦ ENNReal.ofReal (r * Real.exp (-(r * y))) :=
    (eventually_gt_nhds hx).mono fun y hy ↦ exponentialPDF_of_nonneg hy.le
  rw [← exponentialPDF_of_nonneg hx.le]
  refine le_essSup_of_lowerSemicontinuousAt
    ((hcont.continuousAt.congr hx'.symm).lowerSemicontinuousAt) ?_
  simp [Measure.support_eq_univ]

/-- **The exponential density attains the upper bound:** for the exponential density of rate
`r > 0`, `(ess sup g)² Var (g(x) dx) = r² · r⁻² = 1`. -/
theorem essSup_exponentialPDF_sq_mul_variance {r : ℝ} (hr : 0 < r) :
    (essSup (exponentialPDF r) volume).toReal ^ 2 *
      variance id (volume.withDensity (exponentialPDF r)) = 1 := by
  rw [← TauCeti.Probability.expMeasure_eq_withDensity,
    TauCeti.Probability.variance_id_expMeasure hr,
    essSup_exponentialPDF hr, ENNReal.toReal_ofReal hr.le]
  field_simp

/-- The exponential density of rate `r > 0` translated to its barycenter,
`x ↦ r e^{-(r x + 1)}` on `[-r⁻¹, ∞)`, has barycenter `0`. -/
theorem integral_id_withDensity_exponentialPDF_add_inv {r : ℝ} (hr : 0 < r) :
    ∫ x, x ∂volume.withDensity (fun x ↦ exponentialPDF r (x + r⁻¹)) = 0 := by
  have hmap : volume.withDensity (fun x ↦ exponentialPDF r (x + r⁻¹)) =
      (expMeasure r).map (· + -r⁻¹) := by
    simp [TauCeti.Probability.expMeasure_eq_withDensity]
  have := isProbabilityMeasure_expMeasure hr
  have hint : Integrable (fun x : ℝ ↦ x) (expMeasure r) :=
    (TauCeti.Probability.memLp_id_expMeasure hr).integrable one_le_two
  rw [hmap, integral_map (by fun_prop) (by fun_prop),
    integral_add hint (integrable_const _), TauCeti.Probability.integral_id_expMeasure hr]
  simp

/-- **The centred exponential density attains the barycenter bound:** the exponential density of
rate `r > 0` translated to its barycenter takes at `0` the value `r e^{-1}`, which is `e^{-1}`
times its essential supremum `r`; so `TauCeti.LogConcave.exp_neg_one_mul_essSup_le` is sharp. -/
theorem exponentialPDF_inv_eq_exp_neg_one_mul_essSup {r : ℝ} (hr : 0 < r) :
    exponentialPDF r r⁻¹ =
      ENNReal.ofReal (Real.exp (-1)) * essSup (fun x ↦ exponentialPDF r (x + r⁻¹)) volume := by
  have hess : essSup (fun x ↦ exponentialPDF r (x + r⁻¹)) volume = ENNReal.ofReal r := by
    have h := essSup_map_measure (g := exponentialPDF r) (f := (· + r⁻¹)) (μ := volume)
      (measurable_exponentialPDFReal r).ennreal_ofReal.aemeasurable (by fun_prop)
    rw [map_add_right_eq_self, essSup_exponentialPDF hr] at h
    exact h.symm
  rw [hess, exponentialPDF_of_nonneg (inv_pos.2 hr).le, ← ENNReal.ofReal_mul
    (Real.exp_pos _).le, mul_inv_cancel₀ hr.ne', mul_comm]

/-- The essential supremum of the uniform density on `(a, b]` is `1 / (b - a)`. -/
theorem essSup_uniformPDF {a b : ℝ} (hab : a < b) :
    essSup (fun x ↦ pdf.uniformPDF (Ioc a b) x volume) volume = (ENNReal.ofReal (b - a))⁻¹ := by
  have hconst : (volume (Ioc a b))⁻¹ • (1 : ℝ → ℝ≥0∞) = fun _ ↦ (volume (Ioc a b))⁻¹ := by
    ext
    simp
  simp only [pdf.uniformPDF]
  rw [ENNReal.essSup_indicator_eq_essSup_restrict measurableSet_Ioc.nullMeasurableSet, hconst,
    essSup_const _ (by simp [Measure.restrict_eq_zero, hab]), Real.volume_Ioc]

/-- **The uniform density attains the lower bound:** for the uniform density on `(a, b]`,
`(ess sup g)² Var (g(x) dx) = (b - a)⁻² (b - a)² / 12 = 1 / 12`. -/
theorem essSup_uniformPDF_sq_mul_variance {a b : ℝ} (hab : a < b) :
    (essSup (fun x ↦ pdf.uniformPDF (Ioc a b) x volume) volume).toReal ^ 2 *
      variance id (volume.withDensity fun x ↦ pdf.uniformPDF (Ioc a b) x volume) = 1 / 12 := by
  rw [← TauCeti.Probability.uniformMeasure_eq_withDensity,
    TauCeti.Probability.variance_id_uniformMeasure hab.le, essSup_uniformPDF hab,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_pos.2 hab).le]
  have : b - a ≠ 0 := (sub_pos.2 hab).ne'
  field_simp

end TauCeti
