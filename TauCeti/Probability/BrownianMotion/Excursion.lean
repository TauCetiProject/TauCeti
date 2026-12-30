/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.UnitInterval
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Levy.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.ContinuousMap
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Topology.UnitInterval.Basic

/-!
# The normalized Brownian excursion

The *normalized Brownian excursion* is the continuous process `e` on `[0, 1]` whose
finite-dimensional marginals at times `0 < t₀ < ⋯ < t_p < 1` have the Itô–McKean densities

`2 √(2π) q_{t₀}(x₀) p*_{t₁ - t₀}(x₀, x₁) ⋯ p*_{t_p - t_{p-1}}(x_{p-1}, x_p) q_{1 - t_p}(x_p)`

on `(0, ∞)^(p+1)`. Here `p_t(x, y)` is the Brownian transition density, Mathlib's Gaussian
density `gaussianPDFReal x t y`, `p*_t(x, y) = p_t(x, y) - p_t(x, -y)` is the transition density
of Brownian motion killed at `0`, and `q_t(x) = x (2π t³)^(-1/2) exp(-x² / 2t)` is, for `x > 0`,
the density at time `t` of the first hitting time of `0` by Brownian motion started at `x`.

This file defines these densities and the predicate `TauCeti.IsNormalizedExcursion e P`, which
says that the random path `e : Ω → C(I, ℝ)` has these marginals under `P`. It proves that the
densities are positive on their domain, that for `0 < s < 1` the variable `e(s)` has the chi law
with three degrees of freedom and scale `√(s (1 - s))` (so a normalized excursion is almost
everywhere measurable and lives on a probability space), that the time reversal of a normalized
excursion is a normalized excursion, and that the marginals determine the law: two almost everywhere
measurable normalized excursions have the same law on `C(I, ℝ)`. The excursion is the normalization
used for the Brownian continuum random tree, which is the tree coded by `2 e`; Vervaat's theorem
(`TauCeti.IsBrownianBridge.isNormalizedExcursion_vervaat`) obtains it from the Brownian bridge.

## Main definitions

* `TauCeti.killedHeatKernel t x y`: the density `p*_t(x, y)` of Brownian motion killed at `0`.
* `TauCeti.hittingDensity t x`: the hitting-time density `q_t(x)`.
* `TauCeti.excursionDensity t x`: the density of `(e(t₀), …, e(t_p))`.
* `TauCeti.IsNormalizedExcursion e P`: the marginals of `e` under `P` have these densities.

## Main results

* `TauCeti.hittingDensity_eq_levyPDFReal`: for `x ≥ 0`, `q_t(x)` is the Lévy density of scale
  `x²` at `t`.
* `TauCeti.hittingDensity_eq_div_mul_gaussianPDFReal`: `q_t(x) = (x / t) p_t(0, x)`.
* `TauCeti.excursionDensity_pos`: the marginal density is positive on `(0, ∞)^(p+1)`, at times
  `0 < t₀ < ⋯ < t_p < 1`; at all other times it vanishes
  (`TauCeti.strictMono_and_pos_and_lt_one_of_excursionDensity_ne_zero`).
* `TauCeti.excursionDensity_eq_init_mul`: the recurrence which adds one time to a marginal density.
* `TauCeti.excursionDensity_fin_one`: the one-time marginal density; at time `1 / 2` it is
  `(8 √2 / √π) x² exp (-2x²)` (`TauCeti.excursionDensity_half`).
* `Real.excursionDensity_fin_one_eq_chiPDFReal`: on `[0, ∞)` the one-time marginal density at
  time `s` is the chi density with three degrees of freedom and scale `√(s (1 - s))`.
* `Real.withDensity_excursionDensity_fin_one`: the measure with the one-time marginal density on
  `(0, ∞)` is that chi law, seen in `Fin 1 → ℝ`.
* `TauCeti.killedHeatKernel_comm`: the killed transition density is symmetric.
* `TauCeti.excursionDensity_one_sub_rev`: the marginal densities are invariant under the time
  reversal `t ↦ 1 - t`.
* `TauCeti.killedHeatKernel_mul_hittingDensity`: the product `p*_s(x, y) q_t(y)` is `q_{s+t}(x)`
  times a function of `y` that, for `s, t, x, y > 0`, is a transition density of the
  three-dimensional Bessel process.
* `TauCeti.integral_hittingDensity_mul_hittingDensity`:
  `∫_0^∞ q_s(x) q_u(x) dx = (2 √(2π (s + u)³))⁻¹`.
* `TauCeti.lintegral_excursionDensity_fin_one`: the one-time marginal density has mass `1`.
* `TauCeti.killedHeatKernel_lt_gaussianPDFReal`: `p*_t < p_t` for `t > 0`.
* `TauCeti.killedHeatKernel_neg_right`, `TauCeti.hittingDensity_neg`: `p*_t(x, ·)` and `q_t` are
  odd.
* `TauCeti.IsNormalizedExcursion.hasLaw_eval`: for `0 < s < 1`, `e(s)` has the chi law with three
  degrees of freedom and scale `√(s (1 - s))`.
* `TauCeti.IsNormalizedExcursion.aemeasurable`,
  `TauCeti.IsNormalizedExcursion.isProbabilityMeasure`: a normalized excursion is almost everywhere
  measurable and lives on a probability space.
* `TauCeti.IsNormalizedExcursion.comp_symm`: the time reversal `t ↦ e (1 - t)` of a normalized
  excursion `e` is a normalized excursion.
* `TauCeti.isNormalizedExcursion_id_map_iff`: `e` is a normalized excursion under `P` exactly
  when the coordinate process is one under the law of `e`.
* `TauCeti.IsNormalizedExcursion.map_eq`: the law of a normalized excursion on `C(I, ℝ)` is
  unique.
* `TauCeti.IsNormalizedExcursion.iff_identDistrib`: given a normalized excursion `e`, a random path
  is a normalized excursion if and only if it has the same law as `e`.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), 155–211, arXiv:1101.4856v2, Proposition 2.9 and (1), p. 11.
  Their (1) prints the last time difference as `t_p - t_1`; it is `t_p - t_{p-1}`.
* W. D. Kaigh, *An invariance principle for random walk conditioned by a late return to zero*,
  Ann. Probab. 4 (1976), 115–121, (2.5), for the transition densities of the excursion.
-/

public section

open MeasureTheory Set Real unitInterval ProbabilityTheory TauCeti.Probability

namespace TauCeti

/-- The transition density `p*_t(x, y) = p_t(x, y) - p_t(x, -y)` of Brownian motion killed when
it hits `0`, where `p_t(x, y)` is the Gaussian density of mean `x` and variance `t` at `y`. It is
used at `t > 0`, and is positive for `x, y > 0` (`killedHeatKernel_pos`). -/
noncomputable def killedHeatKernel (t x y : ℝ) : ℝ :=
  gaussianPDFReal x t.toNNReal y - gaussianPDFReal x t.toNNReal (-y)

/-- `q_t(x) = x (2π t³)^(-1/2) exp(-x² / 2t)`. For `x > 0` it is the density at time `t > 0` of
the first hitting time of `0` by Brownian motion started at `x`, the Lévy density of scale `x²`
(`hittingDensity_eq_levyPDFReal`); it is negative for `x < 0`. -/
noncomputable def hittingDensity (t x : ℝ) : ℝ :=
  x / √(2 * π * t ^ 3) * exp (-x ^ 2 / (2 * t))

/-- The density of `(e(t₀), …, e(t_p))` for the normalized Brownian excursion `e`, at times
`0 < t₀ < ⋯ < t_p < 1`:
`2 √(2π) q_{t₀}(x₀) ∏_{i < p} p*_{t_{i+1} - t_i}(x_i, x_{i+1}) q_{1 - t_p}(x_p)`. -/
noncomputable def excursionDensity {p : ℕ} (t x : Fin (p + 1) → ℝ) : ℝ :=
  2 * √(2 * π) * hittingDensity (t 0) (x 0) *
    (∏ i : Fin p, killedHeatKernel (t i.succ - t i.castSucc) (x i.castSucc) (x i.succ)) *
    hittingDensity (1 - t (Fin.last p)) (x (Fin.last p))

/-- **`e` is a normalized Brownian excursion under `P`**: for all times `0 < t₀ < ⋯ < t_p < 1`,
the law of `(e(t₀), …, e(t_p))` has density `excursionDensity` with respect to Lebesgue measure
on `(0, ∞)^(p+1)`. -/
def IsNormalizedExcursion {Ω : Type*} [MeasurableSpace Ω] (e : Ω → C(I, ℝ)) (P : Measure Ω) :
    Prop :=
  ∀ (p : ℕ) (t : Fin (p + 1) → I), StrictMono t → 0 < (t 0 : ℝ) → (t (Fin.last p) : ℝ) < 1 →
    P.map (fun ω i ↦ e ω (t i)) =
      (volume.restrict (univ.pi fun _ ↦ Ioi (0 : ℝ))).withDensity
        fun x ↦ ENNReal.ofReal (excursionDensity (fun i ↦ (t i : ℝ)) x)

/-! ### The densities -/

theorem killedHeatKernel_def (t x y : ℝ) :
    killedHeatKernel t x y = gaussianPDFReal x t.toNNReal y - gaussianPDFReal x t.toNNReal (-y) :=
  (rfl)

/-- The killed transition density in terms of the centred Gaussian density:
`p*_t(x, y) = p_t(0, y - x) - p_t(0, x + y)`. -/
theorem killedHeatKernel_eq_sub (t x y : ℝ) :
    killedHeatKernel t x y =
      gaussianPDFReal 0 t.toNNReal (y - x) - gaussianPDFReal 0 t.toNNReal (x + y) := by
  rw [killedHeatKernel, gaussianPDFReal_sub, zero_add,
    ← Probability.gaussianPDFReal_zero_neg _ (x + y), show -(x + y) = -y - x by ring,
    gaussianPDFReal_sub, zero_add]

/-- The transition density of Brownian motion killed at `0` is symmetric. -/
theorem killedHeatKernel_comm (t x y : ℝ) : killedHeatKernel t x y = killedHeatKernel t y x := by
  rw [killedHeatKernel_eq_sub, killedHeatKernel_eq_sub,
    ← Probability.gaussianPDFReal_zero_neg _ (y - x), neg_sub, add_comm]

theorem hittingDensity_def (t x : ℝ) :
    hittingDensity t x = x / √(2 * π * t ^ 3) * exp (-x ^ 2 / (2 * t)) :=
  (rfl)

theorem excursionDensity_def {p : ℕ} (t x : Fin (p + 1) → ℝ) :
    excursionDensity t x = 2 * √(2 * π) * hittingDensity (t 0) (x 0) *
      (∏ i : Fin p, killedHeatKernel (t i.succ - t i.castSucc) (x i.castSucc) (x i.succ)) *
      hittingDensity (1 - t (Fin.last p)) (x (Fin.last p)) :=
  (rfl)

/-- The hitting-time density vanishes for `t ≤ 0`. -/
@[simp]
theorem hittingDensity_of_nonpos {t : ℝ} (ht : t ≤ 0) (x : ℝ) : hittingDensity t x = 0 := by
  have : √(2 * π * t ^ 3) = 0 := sqrt_eq_zero'.2
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (Odd.pow_nonpos (by decide) ht))
  rw [hittingDensity, this, div_zero, zero_mul]

/-- The killed transition density vanishes for `t ≤ 0`. -/
@[simp]
theorem killedHeatKernel_of_nonpos {t : ℝ} (ht : t ≤ 0) (x y : ℝ) : killedHeatKernel t x y = 0 := by
  simp [killedHeatKernel, toNNReal_of_nonpos ht]

/-- The marginal density vanishes identically unless the times satisfy `0 < t₀ < ⋯ < t_p < 1`. -/
theorem strictMono_and_pos_and_lt_one_of_excursionDensity_ne_zero {p : ℕ} {t x : Fin (p + 1) → ℝ}
    (h : excursionDensity t x ≠ 0) : StrictMono t ∧ 0 < t 0 ∧ t (Fin.last p) < 1 := by
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_, ?_, ?_⟩ <;> contrapose! h
  · rw [excursionDensity, Finset.prod_eq_zero (Finset.mem_univ i)
      (killedHeatKernel_of_nonpos (sub_nonpos.2 h) _ _), mul_zero, zero_mul]
  · rw [excursionDensity, hittingDensity_of_nonpos h, mul_zero, zero_mul, zero_mul]
  · rw [excursionDensity, hittingDensity_of_nonpos (sub_nonpos.2 h), mul_zero]

/-- For `x ≥ 0`, `q_t(x)` is the Lévy density of location `0` and scale `x²` at `t`. For
`x > 0` this is the density of the law of the first time Brownian motion started at `x` hits `0`
(`ProbabilityTheory.IsBrownianReal.hasLaw_hittingAfter_singleton`). At `x = 0` both sides vanish
identically, whereas that hitting time is `0` almost surely, so its law is a Dirac mass with no
density. Both sides also vanish for `t ≤ 0`. -/
theorem hittingDensity_eq_levyPDFReal (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    hittingDensity t x = Probability.levyPDFReal 0 (x ^ 2) t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Probability.levyPDFReal_of_le ht, hittingDensity_of_nonpos ht]
  rcases hx.eq_or_lt with rfl | hx
  · rw [Probability.levyPDFReal_of_nonpos (by simp), hittingDensity, zero_div, zero_mul]
  have h3 : √(t ^ 3) = t ^ (3 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht.le]
    norm_num
  rw [Probability.levyPDFReal_of_lt ht, sub_zero, hittingDensity, sqrt_div (sq_nonneg x),
    sqrt_sq hx.le, sqrt_mul (by positivity), h3, rpow_neg ht.le]
  field_simp

/-- `q_t(x) = (x / t) p_t(0, x)`, with `p_t(0, x)` the density at `x` of Brownian motion at time
`t`. Both sides vanish for `t ≤ 0`. -/
theorem hittingDensity_eq_div_mul_gaussianPDFReal (t x : ℝ) :
    hittingDensity t x = x / t * gaussianPDFReal 0 t.toNNReal x := by
  rcases le_or_gt t 0 with ht | ht
  · simp [hittingDensity_of_nonpos ht, Real.toNNReal_of_nonpos ht]
  have hsqrt : √(2 * π * t ^ 3) = t * √(2 * π * t) := by
    rw [show 2 * π * t ^ 3 = t ^ 2 * (2 * π * t) by ring, sqrt_mul (sq_nonneg t), sqrt_sq ht.le]
  rw [hittingDensity, gaussianPDFReal, hsqrt, coe_toNNReal t ht.le, sub_zero]
  field_simp

theorem hittingDensity_pos {t x : ℝ} (ht : 0 < t) (hx : 0 < x) : 0 < hittingDensity t x := by
  unfold hittingDensity
  positivity

theorem killedHeatKernel_pos {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    0 < killedHeatKernel t x y := by
  have : (0 : ℝ) < t.toNNReal := by simpa using ht
  rw [killedHeatKernel, sub_pos, gaussianPDFReal, gaussianPDFReal]
  refine mul_lt_mul_of_pos_left (exp_lt_exp.2 ?_) (by positivity)
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_pos hx hy]

/-- Killing at `0` strictly decreases the transition density at every starting point `x` and every
end point `y`: `p*_t(x, y) < p_t(x, y)` for `t > 0`. -/
theorem killedHeatKernel_lt_gaussianPDFReal {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    killedHeatKernel t x y < gaussianPDFReal x t.toNNReal y := by
  rw [killedHeatKernel]
  exact sub_lt_self _ (gaussianPDFReal_pos _ _ _ (toNNReal_pos.2 ht).ne')

/-- The marginal density of the normalized excursion is positive on `(0, ∞)^(p+1)`. -/
theorem excursionDensity_pos {p : ℕ} {t x : Fin (p + 1) → ℝ} (ht : StrictMono t)
    (ht0 : 0 < t 0) (ht1 : t (Fin.last p) < 1) (hx : ∀ i, 0 < x i) :
    0 < excursionDensity t x := by
  have h1 := hittingDensity_pos ht0 (hx 0)
  have h2 := hittingDensity_pos (sub_pos.2 ht1) (hx (Fin.last p))
  have h3 : 0 < ∏ i : Fin p,
      killedHeatKernel (t i.succ - t i.castSucc) (x i.castSucc) (x i.succ) :=
    Finset.prod_pos fun i _ ↦
      killedHeatKernel_pos (sub_pos.2 (ht i.castSucc_lt_succ)) (hx _) (hx _)
  unfold excursionDensity
  positivity

/-- The transition density of Brownian motion killed at `0` is odd in its end point. -/
@[simp]
theorem killedHeatKernel_neg_right (t x y : ℝ) :
    killedHeatKernel t x (-y) = -killedHeatKernel t x y := by
  rw [killedHeatKernel, killedHeatKernel, neg_neg, neg_sub]

/-- The hitting-time density is odd in the starting point. -/
@[simp]
theorem hittingDensity_neg (t x : ℝ) : hittingDensity t (-x) = -hittingDensity t x := by
  rw [hittingDensity, hittingDensity, neg_sq, neg_div, neg_mul]

/-- The transition density of Brownian motion killed at `0` is jointly measurable in its starting
point and its end point. -/
@[fun_prop]
theorem measurable_uncurry_killedHeatKernel (t : ℝ) :
    Measurable (Function.uncurry (killedHeatKernel t)) := by
  unfold Function.uncurry killedHeatKernel gaussianPDFReal
  fun_prop

@[fun_prop]
theorem measurable_hittingDensity (t : ℝ) : Measurable (hittingDensity t) := by
  unfold hittingDensity
  fun_prop

@[fun_prop]
theorem measurable_excursionDensity {p : ℕ} (t : Fin (p + 1) → ℝ) :
    Measurable (excursionDensity t) := by
  unfold excursionDensity
  fun_prop

/-- For `s, t > 0`, the product of the transition density `p*_s(x, y)` of Brownian motion killed at
`0` and of the exit density `q_t(y)` is `q_{s+t}(x)` times `(y / m) p*_v(m, y)`, where
`m = t / (s + t) * x` and `v = s t / (s + t)` are the mean and the variance at time `s` of a
Brownian bridge from `x` to `0` on `[0, s + t]`. For `m, y > 0` the factor `(y / m) p*_v(m, y)` is
the transition density of the three-dimensional Bessel process. Both sides are `0` if `s ≤ 0`,
`t ≤ 0` or `x = 0`. -/
theorem killedHeatKernel_mul_hittingDensity (s t x y : ℝ) :
    killedHeatKernel s x y * hittingDensity t y = hittingDensity (s + t) x *
      (y / (t / (s + t) * x) * killedHeatKernel (s * t / (s + t)) (t / (s + t) * x) y) := by
  rcases le_or_gt t 0 with ht | ht
  · rcases le_or_gt (s + t) 0 with hst | hst
    · simp [ht, hst]
    have hv : s * t / (s + t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) ht) hst.le
    simp [ht, hv]
  rcases le_or_gt s 0 with hs | hs
  · rcases le_or_gt (s + t) 0 with hst | hst
    · simp [hs, hst]
    have hv : s * t / (s + t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs ht.le) hst.le
    simp [hs, hv]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [killedHeatKernel_def, hittingDensity_def, gaussianPDFReal_zero_neg]
  -- The mean and the variance of a Gaussian product density, in terms of real times.
  have hmean : (t.toNNReal * x + s.toNNReal * 0) / (s.toNNReal + t.toNNReal) = t / (s + t) * x := by
    rw [Real.coe_toNNReal t ht.le, Real.coe_toNNReal s hs.le]
    ring
  have hvar : s.toNNReal * t.toNNReal / (s.toNNReal + t.toNNReal) =
      (s * t / (s + t)).toNNReal := by
    rw [← Real.toNNReal_add hs.le ht.le, ← Real.toNNReal_mul hs.le,
      ← Real.toNNReal_div (by positivity)]
  have hG (z : ℝ) : gaussianPDFReal x s.toNNReal z * gaussianPDFReal 0 t.toNNReal z =
      gaussianPDFReal 0 (s + t).toNNReal x *
        gaussianPDFReal (t / (s + t) * x) (s * t / (s + t)).toNNReal z := by
    rw [gaussianPDFReal_comm 0, gaussianPDFReal_mul_gaussianPDFReal, hmean, hvar,
      gaussianPDFReal_comm x, Real.toNNReal_add hs.le ht.le]
  have hG' := hG (-y)
  rw [gaussianPDFReal_zero_neg] at hG'
  simp only [hittingDensity_eq_div_mul_gaussianPDFReal, killedHeatKernel_def]
  calc
    _ = y / t * (gaussianPDFReal x s.toNNReal y * gaussianPDFReal 0 t.toNNReal y -
        gaussianPDFReal x s.toNNReal (-y) * gaussianPDFReal 0 t.toNNReal y) := by ring
    _ = _ := by
      rw [hG, hG']
      field_simp

/-- The product of two hitting densities as a Gaussian moment integrand:
`q_s(x) q_u(x) = (2π s³)^(-1/2) (2π u³)^(-1/2) x² exp(-(s + u)/(2su) x²)`. -/
private theorem hittingDensity_mul_hittingDensity {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (x : ℝ) :
    hittingDensity s x * hittingDensity u x =
      (√(2 * π * s ^ 3) * √(2 * π * u ^ 3))⁻¹ *
        (x ^ 2 * exp (-((s + u) / (2 * s * u)) * x ^ 2)) := by
  have : -x ^ 2 / (2 * s) + -x ^ 2 / (2 * u) = -((s + u) / (2 * s * u)) * x ^ 2 := by
    field_simp
    ring
  rw [hittingDensity, hittingDensity, ← this, exp_add]
  field_simp

/-- **The recurrence for the marginal densities.** The density at the times `t₀, …, t_{p+1}` is the
density at `t₀, …, t_p` times `p*_{t_{p+1} - t_p}(x_p, x_{p+1}) q_{1 - t_{p+1}}(x_{p+1})`, divided
by the exit density `q_{1 - t_p}(x_p)`. If this divisor is `0`, both sides are `0`. -/
theorem excursionDensity_eq_init_mul {p : ℕ} (t x : Fin (p + 2) → ℝ) :
    excursionDensity t x = excursionDensity (Fin.init t) (Fin.init x) *
      (killedHeatKernel (t (Fin.last (p + 1)) - t (Fin.last p).castSucc)
          (x (Fin.last p).castSucc) (x (Fin.last (p + 1))) *
        hittingDensity (1 - t (Fin.last (p + 1))) (x (Fin.last (p + 1))) /
          hittingDensity (1 - t (Fin.last p).castSucc) (x (Fin.last p).castSucc)) := by
  -- By the product formula, the last transition vanishes with the divisor.
  have h0 (h : hittingDensity (1 - t (Fin.last p).castSucc) (x (Fin.last p).castSucc) = 0) :
      killedHeatKernel (t (Fin.last (p + 1)) - t (Fin.last p).castSucc)
          (x (Fin.last p).castSucc) (x (Fin.last (p + 1))) *
        hittingDensity (1 - t (Fin.last (p + 1))) (x (Fin.last (p + 1))) = 0 := by
    rw [killedHeatKernel_mul_hittingDensity, sub_add_sub_cancel', h, zero_mul]
  simp only [excursionDensity_def, Fin.prod_univ_castSucc, Fin.succ_last, Fin.succ_castSucc,
    Fin.init, ← Fin.castSucc_zero]
  rw [mul_assoc _ (hittingDensity (1 - _) _), mul_div_cancel_of_imp' h0]
  ring

/-- The density of the one-time marginal of the normalized excursion at time `s`:
`2 x² (2π s³ (1 - s)³)^(-1/2) exp (-x² / (2 s (1 - s)))`. Both sides vanish unless
`0 < s < 1`. -/
theorem excursionDensity_fin_one (s x : ℝ) :
    excursionDensity (fun _ : Fin 1 ↦ s) (fun _ ↦ x) =
      2 * x ^ 2 / √(2 * π * (s ^ 3 * (1 - s) ^ 3)) * exp (-x ^ 2 / (2 * (s * (1 - s)))) := by
  rw [excursionDensity, Fin.prod_univ_zero, mul_one]
  by_cases hs : 0 < s ∧ s < 1
  · obtain ⟨hs0, hs1⟩ := hs
    have hsqrt : √(2 * π * s ^ 3) * √(2 * π * (1 - s) ^ 3) =
        √(2 * π) * √(2 * π * (s ^ 3 * (1 - s) ^ 3)) := by
      rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
      ring_nf
    have hne : √(2 * π) ≠ 0 := by positivity
    rw [mul_assoc, hittingDensity_mul_hittingDensity hs0 (sub_pos.2 hs1), hsqrt, add_sub_cancel,
      show -(1 / (2 * s * (1 - s))) * x ^ 2 = -x ^ 2 / (2 * (s * (1 - s))) by ring]
    field_simp
  · -- One of the two cubes is nonpositive and the other nonnegative.
    have hcube : √(2 * π * (s ^ 3 * (1 - s) ^ 3)) = 0 := by
      refine sqrt_eq_zero'.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
      rw [← mul_pow]
      refine Odd.pow_nonpos (by decide) ?_
      rcases le_or_gt s 0 with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos h.le (by linarith [not_lt.1 fun h1 ↦ hs ⟨h, h1⟩])
    rw [hcube, div_zero, zero_mul]
    rcases le_or_gt s 0 with h | h
    · rw [hittingDensity_of_nonpos h, mul_zero, zero_mul]
    · rw [hittingDensity_of_nonpos (sub_nonpos.2 (not_lt.1 fun h1 ↦ hs ⟨h, h1⟩)), mul_zero]

/-- The density of the normalized excursion at time `1 / 2`. -/
theorem excursionDensity_half (x : ℝ) :
    excursionDensity (fun _ : Fin 1 ↦ 1 / 2) (fun _ ↦ x) =
      8 * √2 / √π * x ^ 2 * exp (-2 * x ^ 2) := by
  have hsqrt : √(2 * π * ((1 / 2) ^ 3 * (1 - 1 / 2) ^ 3)) = √2 * √π / 8 := by
    rw [show 2 * π * ((1 / 2 : ℝ) ^ 3 * (1 - 1 / 2) ^ 3) = 2 * π / 8 ^ 2 by ring,
      sqrt_div' _ (by simp), sqrt_sq (by simp), sqrt_mul zero_le_two]
  have h2 : √(2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  rw [excursionDensity_fin_one, hsqrt,
    show -x ^ 2 / (2 * (1 / 2 * (1 - 1 / 2))) = -2 * x ^ 2 by ring]
  field_simp
  linear_combination -x ^ 2 * h2

/-- On `[0, ∞)`, the density of the one-time marginal of the normalized excursion at time `s` is
the chi density with three degrees of freedom and scale `√(s (1 - s))`. Both sides vanish unless
`0 < s < 1`. -/
theorem _root_.Real.excursionDensity_fin_one_eq_chiPDFReal (s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    excursionDensity (fun _ : Fin 1 ↦ s) (fun _ ↦ x) = chiPDFReal 3 √(s * (1 - s)) x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [excursionDensity_fin_one]
  rw [excursionDensity_fin_one, ← mul_pow]
  rcases le_or_gt (s * (1 - s)) 0 with hs | hs
  · rw [chiPDFReal_of_not_pos (by simp [sqrt_eq_zero'.2 hs]), sqrt_eq_zero'.2
      (mul_nonpos_of_nonneg_of_nonpos two_pi_pos.le (Odd.pow_nonpos (by decide) hs)), div_zero,
      zero_mul]
  have hc : 0 < √(s * (1 - s)) := sqrt_pos.2 hs
  rw [chiPDFReal_of_pos three_pos hc hx]
  -- Write the variance `s (1 - s)` as `c ^ 2`, with `c` the scale.
  obtain ⟨c, hcs⟩ : ∃ c, √(s * (1 - s)) = c := ⟨_, rfl⟩
  have hsc : s * (1 - s) = c ^ 2 := by rw [← hcs, sq_sqrt hs.le]
  rw [hcs] at hc ⊢
  have hsqrt : √(2 * π * (c ^ 2) ^ 3) = √2 * √π * c ^ 3 := by
    rw [show 2 * π * (c ^ 2) ^ 3 = 2 * π * (c ^ 3) ^ 2 by ring, sqrt_mul two_pi_pos.le,
      sqrt_sq (by positivity), sqrt_mul zero_le_two]
  have h2 : (2 : ℝ) ^ (1 - 3 / 2 : ℝ) = (√2)⁻¹ := by
    rw [show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg zero_le_two, ← sqrt_eq_rpow]
  have hpow : (x / c) ^ (3 - 1 : ℝ) = (x / c) ^ 2 := by
    rw [show (3 - 1 : ℝ) = 2 by norm_num, rpow_two]
  have hexp : -x ^ 2 / (2 * c ^ 2) = -(x / c) ^ 2 / 2 := by ring
  rw [hsc, hsqrt, Gamma_three_halves, h2, hpow, hexp]
  field_simp

/-- The marginal densities of the normalized excursion are invariant under the time reversal
`t ↦ 1 - t`. -/
theorem excursionDensity_one_sub_rev {p : ℕ} (t x : Fin (p + 1) → ℝ) :
    excursionDensity (fun i ↦ 1 - t i.rev) (fun i ↦ x i.rev) = excursionDensity t x := by
  have hprod : ∏ i : Fin p, killedHeatKernel (1 - t i.succ.rev - (1 - t i.castSucc.rev))
      (x i.castSucc.rev) (x i.succ.rev) =
      ∏ i : Fin p, killedHeatKernel (t i.succ - t i.castSucc) (x i.castSucc) (x i.succ) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
    rw [killedHeatKernel_comm, Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ]
    ring_nf
  rw [excursionDensity, excursionDensity, hprod, Fin.rev_zero, Fin.rev_last, sub_sub_cancel]
  ring

theorem integrableOn_hittingDensity_mul_hittingDensity {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    IntegrableOn (fun x ↦ hittingDensity s x * hittingDensity u x) (Ioi 0) := by
  simp_rw [hittingDensity_mul_hittingDensity hs hu]
  exact ((integrableOn_Ioi_pow_mul_exp_neg_mul_sq_iff 2).2 (by positivity)).const_mul _

/-- `∫_0^∞ q_s(x) q_u(x) dx = (2 √(2π (s + u)³))⁻¹`. At `s + u = 1` this is the statement that the
one-time marginal of the normalized excursion has total mass `1`. -/
theorem integral_hittingDensity_mul_hittingDensity {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    ∫ x in Ioi 0, hittingDensity s x * hittingDensity u x =
      (2 * √(2 * π * (s + u) ^ 3))⁻¹ := by
  set b : ℝ := (s + u) / (2 * s * u) with hb_def
  simp_rw [hittingDensity_mul_hittingDensity hs hu]
  have hm : ∫ x in Ioi 0, x ^ 2 * exp (-b * x ^ 2) = 2 * √(π / b) / (2 ^ 3 * b) := by
    simpa using integral_Ioi_pow_two_mul_mul_exp_neg_mul_sq b 1
  rw [integral_const_mul, ← hb_def, hm]
  -- Both sides are positive; compare their squares.
  have hL : 0 < (√(2 * π * s ^ 3) * √(2 * π * u ^ 3))⁻¹ * (2 * √(π / b) / (2 ^ 3 * b)) := by
    positivity
  refine (sq_eq_sq₀ hL.le (by positivity)).1 ?_
  simp only [mul_pow, inv_pow, div_pow]
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity),
    sq_sqrt (show (0 : ℝ) ≤ 2 * π * (s + u) ^ 3 by positivity), hb_def]
  field_simp

/-- The measure on `(0, ∞)`, seen in `Fin 1 → ℝ`, with the one-time marginal density of the
normalized excursion at time `s` is the chi law with three degrees of freedom and scale
`√(s (1 - s))`. Both sides are zero unless `0 < s < 1`. -/
theorem _root_.Real.withDensity_excursionDensity_fin_one (s : ℝ) :
    (volume.restrict (univ.pi fun _ : Fin 1 ↦ Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (excursionDensity (fun _ ↦ s) x)) =
      (chiMeasure 3 √(s * (1 - s))).map (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
  rw [chiMeasure_eq_withDensity three_pos, MeasurableEquiv.map_withDensity,
    (volume_preserving_funUnique (Fin 1) ℝ).symm.map_eq, MeasurableEquiv.symm_symm,
    ← withDensity_indicator (.univ_pi fun _ ↦ measurableSet_Ioi)]
  congr 1 with x
  have hx : (fun _ ↦ x 0) = x := funext fun i ↦ by rw [Subsingleton.elim i 0]
  by_cases h : 0 < x 0
  · rw [indicator_of_mem (by simpa [Fin.forall_fin_one] using h)]
    simp [chiPDF_eq_ofReal, ← excursionDensity_fin_one_eq_chiPDFReal s h.le, hx]
  · rw [indicator_of_notMem (by simpa [Fin.forall_fin_one] using h)]
    simp [chiPDF_of_nonpos (not_lt.1 h)]

/-- The one-time marginal density of the normalized excursion has total mass `1`:
`∫_0^∞ 2 √(2π) q_s(x) q_{1-s}(x) dx = 1` for `0 < s < 1`. -/
theorem lintegral_excursionDensity_fin_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ x in univ.pi fun _ : Fin 1 ↦ Ioi (0 : ℝ),
      ENNReal.ofReal (excursionDensity (fun _ ↦ s) x) = 1 := by
  have := isProbabilityMeasure_chiMeasure zero_le_three
    (sqrt_pos.2 (mul_pos hs0 (sub_pos.2 hs1)))
  have h := congrArg (· univ) (withDensity_excursionDensity_fin_one s)
  simpa [Measure.map_apply (MeasurableEquiv.measurable _)] using h

/-! ### Normalized excursions -/

theorem isNormalizedExcursion_iff {Ω : Type*} [MeasurableSpace Ω] {e : Ω → C(I, ℝ)}
    {P : Measure Ω} :
    IsNormalizedExcursion e P ↔
      ∀ (p : ℕ) (t : Fin (p + 1) → I), StrictMono t → 0 < (t 0 : ℝ) →
        (t (Fin.last p) : ℝ) < 1 →
        P.map (fun ω i ↦ e ω (t i)) =
          (volume.restrict (univ.pi fun _ ↦ Ioi (0 : ℝ))).withDensity
            fun x ↦ ENNReal.ofReal (excursionDensity (fun i ↦ (t i : ℝ)) x) :=
  Iff.rfl

/-- An almost everywhere measurable `e` is a normalized excursion under `P` exactly when the
coordinate process is a normalized excursion under the law of `e`. -/
theorem isNormalizedExcursion_id_map_iff {Ω : Type*} [MeasurableSpace Ω] {e : Ω → C(I, ℝ)}
    {P : Measure Ω} (hm : AEMeasurable e P) :
    IsNormalizedExcursion id (P.map e) ↔ IsNormalizedExcursion e P := by
  refine forall₄_congr fun p t _ _ ↦ forall_congr' fun _ ↦ ?_
  rw [AEMeasurable.map_map_of_aemeasurable
    (g := fun (ω : C(I, ℝ)) (i : Fin (p + 1)) ↦ id ω (t i))
    (Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)).aemeasurable hm]
  rfl

namespace IsNormalizedExcursion

variable {Ω : Type*} [MeasurableSpace Ω] {e : Ω → C(I, ℝ)} {P : Measure Ω}

/-- **The one-time marginals of the normalized excursion**: for `0 < s < 1`, `e(s)` has the chi law
with three degrees of freedom and scale `√(s (1 - s))`, that is, the law of the Euclidean norm of a
vector of three independent centred Gaussian variables of variance `s (1 - s)`. No measurability of
`e` is needed: the image of `P` under a map that is not almost everywhere measurable is a Dirac
mass, and the marginal has no atoms. -/
theorem hasLaw_eval (he : IsNormalizedExcursion e P) {s : I} (h0 : 0 < s) (h1 : s < 1) :
    HasLaw (fun ω ↦ e ω s) (chiMeasure 3 √(s * (1 - s))) P := by
  have h := he 0 (fun _ ↦ s) (Subsingleton.strictMono (α := Fin 1) _) (coe_pos.2 h0)
    (coe_lt_one.2 h1)
  have hm : AEMeasurable (fun ω (_ : Fin 1) ↦ e ω s) P := by
    refine Measure.aemeasurable_of_forall_map_ne_dirac fun x hx ↦ not_nullSingletonClass_dirac x ?_
    rw [← hx, h]
    infer_instance
  rw [withDensity_excursionDensity_fin_one] at h
  have h' := (MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq _).2 h
  rw [AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.measurable _).aemeasurable hm] at h'
  exact ⟨aemeasurable_pi_iff.1 hm 0, by simpa [Function.comp_def] using h'⟩

/-- A normalized excursion is an almost everywhere measurable random path. This follows from the
marginals, since each evaluation at a time of `(0, 1)` is almost everywhere measurable
(`IsNormalizedExcursion.hasLaw_eval`). -/
theorem aemeasurable (he : IsNormalizedExcursion e P) : AEMeasurable e P :=
  (ContinuousMap.aemeasurable_iff_eval_of_dense dense_Ioo).2 fun _ hs ↦
    (he.hasLaw_eval hs.1 hs.2).aemeasurable

/-- A normalized excursion lives on a probability space, since its one-time marginals are
probability measures. No measurability of `e` is needed, since it follows from the marginals
(`IsNormalizedExcursion.aemeasurable`). -/
theorem isProbabilityMeasure (he : IsNormalizedExcursion e P) : IsProbabilityMeasure P := by
  obtain ⟨s, h0, h1⟩ := exists_between (zero_lt_one (α := I))
  have := isProbabilityMeasure_chiMeasure zero_le_three
    (sqrt_pos.2 (mul_pos (coe_pos.2 h0) (sub_pos.2 (coe_lt_one.2 h1))))
  exact (he.hasLaw_eval h0 h1).isProbabilityMeasure

/-- **The marginals of the normalized excursion are invariant under time reversal**: if `e` is a
normalized excursion, then so is `t ↦ e (1 - t)`. -/
theorem comp_symm (he : IsNormalizedExcursion e P) :
    IsNormalizedExcursion (fun ω ↦ (e ω).comp ⟨σ, continuous_symm⟩) P := by
  intro p t ht h0 h1
  -- The marginal of `e` at the times `1 - t_p < ⋯ < 1 - t₀`.
  have hmarg := he p (fun i ↦ σ (t i.rev))
    (strictAnti_symm.comp (ht.comp_strictAnti Fin.rev_strictAnti))
    (by simpa using h1) (by simpa using h0)
  -- Reversing the order of the coordinates carries it to the marginal of the reversed path.
  let g (x : Fin (p + 1) → ℝ) : ENNReal := .ofReal (excursionDensity (fun i ↦ (t i : ℝ)) x)
  have hg : g ∘ (fun x i ↦ x (Fin.revPerm i)) =
      fun x ↦ .ofReal (excursionDensity (fun i ↦ (σ (t i.rev) : ℝ)) x) := by
    ext1 x
    simpa [g] using congrArg ENNReal.ofReal
      (excursionDensity_one_sub_rev (fun i ↦ (t i : ℝ)) fun i ↦ x i.rev).symm
  have hT := (measurePreserving_pi_comp_equiv
    (fun _ : Fin (p + 1) ↦ (volume : Measure ℝ).restrict (Ioi 0)) Fin.revPerm).withDensity_comp
    (g := g) (measurable_excursionDensity _).ennreal_ofReal.aemeasurable
  rw [← Measure.restrict_pi_pi, ← volume_pi, hg, ← hmarg] at hT
  have hm : AEMeasurable (fun ω i ↦ e ω (σ (t (Fin.rev i)))) P :=
    (Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _).comp_aemeasurable he.aemeasurable
  have h := hT.map_eq
  rw [AEMeasurable.map_map_of_aemeasurable hT.measurable.aemeasurable hm] at h
  simpa [Function.comp_def] using h

/-- **Uniqueness of the law of the normalized excursion**: two almost everywhere measurable
normalized excursions have the same law on `C(I, ℝ)`. The evaluations at the times of `(0, 1)`
generate the Borel σ-algebra of `C(I, ℝ)`, so the finite-dimensional marginals determine the
law. -/
theorem map_eq {Ω' : Type*} [MeasurableSpace Ω'] {e' : Ω' → C(I, ℝ)} {P' : Measure Ω'}
    (he : IsNormalizedExcursion e P) (he' : IsNormalizedExcursion e' P')
    (hm : AEMeasurable e P) (hm' : AEMeasurable e' P') :
    P.map e = P'.map e' := by
  have := he.isProbabilityMeasure
  have := he'.isProbabilityMeasure
  have h := (isNormalizedExcursion_id_map_iff hm).2 he
  have h' := (isNormalizedExcursion_id_map_iff hm').2 he'
  refine TauCeti.continuousMap_measure_ext_of_dense dense_Ioo fun J hJ ↦ ?_
  rcases J.eq_empty_or_nonempty with rfl | hne
  · -- With no times, both marginals are the Dirac mass of total mass `1`.
    have hc : (fun γ : C(I, ℝ) ↦ (∅ : Finset I).restrict (γ : I → ℝ)) =
        fun _ ↦ isEmptyElim := funext fun _ ↦ Subsingleton.elim _ _
    rw [hc, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  -- Otherwise list the times of `J` in increasing order and use the marginal densities.
  obtain ⟨p, hp⟩ : ∃ p, J.card = p + 1 := ⟨J.card - 1, by have := hne.card_pos; omega⟩
  set t := J.orderEmbOfFin hp
  have hmem : ∀ i, t i ∈ J := J.orderEmbOfFin_mem hp
  have hres : ∀ μ : Measure C(I, ℝ), μ.map (fun γ : C(I, ℝ) ↦ J.restrict (γ : I → ℝ)) =
      (μ.map fun (γ : C(I, ℝ)) (i : Fin (p + 1)) ↦ id γ (t i)).map
        fun (x : Fin (p + 1) → ℝ) (j : J) ↦ x ((J.orderIsoOfFin hp).symm j) := by
    intro μ
    have hf : Measurable fun (γ : C(I, ℝ)) (i : Fin (p + 1)) ↦ id γ (t i) :=
      Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)
    have hg : Measurable fun (x : Fin (p + 1) → ℝ) (j : J) ↦ x ((J.orderIsoOfFin hp).symm j) :=
      Measurable.of_eval fun j ↦ measurable_pi_apply _
    rw [Measure.map_map hg hf]
    congr 1
    funext γ j
    simp [t, ← Finset.coe_orderIsoOfFin_apply]
  have h0 := unitInterval.coe_pos.2 (hJ (hmem 0)).1
  have h1 := unitInterval.coe_lt_one.2 (hJ (hmem (Fin.last p))).2
  rw [hres, hres, h p t t.strictMono h0 h1, h' p t t.strictMono h0 h1]

/-- If `e` is a normalized excursion, then the normalized excursions are the random paths with the
same law as `e`. -/
theorem iff_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {e' : Ω' → C(I, ℝ)} {P' : Measure Ω'}
    (he : IsNormalizedExcursion e P) :
    IsNormalizedExcursion e' P' ↔ IdentDistrib e' e P' P := by
  refine ⟨fun he' ↦ ⟨he'.aemeasurable, he.aemeasurable,
    he'.map_eq he he'.aemeasurable he.aemeasurable⟩, fun h ↦ ?_⟩
  rw [← isNormalizedExcursion_id_map_iff h.aemeasurable_fst, h.map_eq]
  exact (isNormalizedExcursion_id_map_iff he.aemeasurable).2 he

end IsNormalizedExcursion

end TauCeti
