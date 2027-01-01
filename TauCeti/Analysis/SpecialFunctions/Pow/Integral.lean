/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
-- `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals` is imported privately: it supplies
-- `not_integrableOn_Ioi_rpow`, used only inside the proof of
-- `TauCeti.lintegral_ofReal_rpow_Ioi`.
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
-- `Mathlib.Analysis.SpecialFunctions.Integrals.Basic` is imported privately: it supplies the
-- interval integral of `t ^ s`, used only inside the proof of
-- `TauCeti.lintegral_ofReal_rpow_Ioo`.
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
-- `TauCeti.Analysis.SpecialFunctions.Pow.Real` is imported privately: it supplies
-- `Real.mul_rpow_of_nonneg_left`, used only inside the proof of
-- `TauCeti.setLIntegral_comp_mul_left_mul_rpow`.
import TauCeti.Analysis.SpecialFunctions.Pow.Real
-- `TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables` is imported privately: it supplies
-- `setLIntegral_comp_preimage_of_map_eq_smul`, used only inside the proof of
-- `TauCeti.setLIntegral_comp_mul_left_mul_rpow`.
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
-- `TauCeti.MeasureTheory.Integral.Lebesgue.Basic` is imported privately: it supplies
-- `exists_measurable_le_lintegral_rpow_eq`, used only inside the proof of
-- `MeasureTheory.Measure.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul`.
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Lower integrals of a real power, and the layer cake formula in `ℝ≥0∞`

This file collects the two lower integrals of `t ↦ t ^ s` on a half-line that the real
interpolation method needs, and uses them to transport Mathlib's layer cake formula from
real-valued to `ℝ≥0∞`-valued functions.

For `-1 < s` the function `t ↦ t ^ s` is integrable near `0` and not integrable near `∞`, and the
two computations below are the two halves of that dichotomy:
`TauCeti.lintegral_ofReal_rpow_Ioo` evaluates `∫⁻ t in (0, a), t ^ s` to the expected
antiderivative for such an `s`, while `TauCeti.lintegral_ofReal_rpow_Ioi` records that
`∫⁻ t in (0, ∞), t ^ s` diverges — the latter for *every* exponent `s`, since a power that is
integrable at the origin is not integrable at infinity and conversely.
For a function `f` with an upper bound `C t ^ p` on `(0, a]` or on `(c, ∞)`,
`TauCeti.setLIntegral_Ioc_ofReal_rpow_mul_le` and `TauCeti.setLIntegral_Ioi_ofReal_rpow_mul_le`
bound the integral of `t ^ s f t` over `(0, a]` and over `(c, ∞)`.

`TauCeti.lintegral_indicator_ofReal_rpow_Ioi` packages the two together as the single formula the
real interpolation method uses: the integral over `(0, ∞)` of `t ^ s` cut off at the height where
`c * t` reaches a threshold `a : ℝ≥0∞`, which is the finite antiderivative when `a` is finite and
`∞` when it is not.

`TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi` is the companion over the complementary region,
where `c * t` has already passed the threshold. There the roles of the two endpoints are
exchanged: the integral converges at infinity and diverges at the origin, so the exponent range is
`s < -1` and the value is `∞` exactly when the threshold is `0`. The two together are what the
real interpolation method between two finite exponents integrates against, the first for the part
of a function above a height and the second for the part below it.
`TauCeti.lintegral_indicator_ofReal_mul_rpow_lt_le` and
`TauCeti.lintegral_indicator_le_ofReal_mul_rpow_le` bound the same two integrals when the linear
threshold `c * t` is replaced by a power `c * t ^ γ` of either sign; this is the height at which
off-diagonal interpolation splits a function.

The layer cake formula `∫⁻ u ^ p = p * ∫⁻ t in (0, ∞), ν {u > t} * t ^ (p - 1)` is in Mathlib as
`MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`, but only for a nonnegative *real-valued*
`u`. Analysis in `ℝ≥0∞` — where the operators of interpolation theory naturally land, since a
supremum of averages such as the Hardy–Littlewood maximal function is defined without any
finiteness hypothesis — needs the version for `u : β → ℝ≥0∞`, which is
`TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul` below. The superlevel sets there are cut
at the `ℝ≥0∞`-valued threshold `ENNReal.ofReal t`, which is what distinguishes the statement from
Mathlib's.

The passage between the two is by `ENNReal.toReal`, which is faithful exactly where `u` is finite.
Where `u = ∞` on a set of positive measure both sides are `∞`: the left because `u ^ p = ∞`
there, and the right because every superlevel set then has measure at least that of `{u = ∞}`,
and `∫⁻ t in (0, ∞), t ^ (p - 1)` diverges. That is where `TauCeti.lintegral_ofReal_rpow_Ioi` is
used, and it is why the statement needs no finiteness hypothesis on `u`.

Finally, for `γ > 1` and a height `K > 0`, the primitive of `γ (min (t⁺, K)) ^ (γ - 1)` is a `C¹`
function with bounded derivative that agrees with `t ^ γ` on `[0, K]`. Composing a Sobolev
function with it is the standard way to raise a truncated positive part to the power `γ` without
leaving the Sobolev space.

## Main declarations

* `TauCeti.lintegral_ofReal_rpow_Ioo`: `∫⁻ t in (0, a), t ^ s = a ^ (s + 1) / (s + 1)` for
  `-1 < s` and `0 ≤ a`.
* `TauCeti.lintegral_ofReal_rpow_Ioo_eq_top`: `∫⁻ t in (0, a), t ^ s = ∞` for `s ≤ -1` and
  `0 < a`.
* `TauCeti.lintegral_ofReal_pow_Ioo`: `∫⁻ t in (0, a), t ^ k = a ^ (k + 1) / (k + 1)` for a natural
  number `k` and `0 ≤ a`.
* `TauCeti.lintegral_ofReal_sub_pow_Ioo`:
  `∫⁻ t in (a, b), (b - t) ^ k = (b - a) ^ (k + 1) / (k + 1)` for a natural number `k` and `a ≤ b`.
* `TauCeti.lintegral_ofReal_sub_rpow_Ioo`:
  `∫⁻ t in (a, b), (b - t) ^ s = (b - a) ^ (s + 1) / (s + 1)` for real `s > -1` and `a ≤ b`.
* `TauCeti.lintegral_Ici_ofReal_sub`: `∫⁻ s in [x, ∞), (y - s)⁺ = ((y - x)⁺)² / 2`.
* `TauCeti.lintegral_Icc_ofReal_sub_sq`: `∫⁻ x in [c - a, c + a], (x - c) ^ 2 = (2 a ^ 3 / 3)⁺`.
* `TauCeti.lintegral_ofReal_rpow_Ioi`: `∫⁻ t in (0, ∞), t ^ s = ∞`, for every `s`.
* `TauCeti.lintegral_ofReal_rpow_Ioi_of_lt`: `∫⁻ t in (c, ∞), t ^ s = -c ^ (s + 1) / (s + 1)` for
  `s < -1` and `0 < c`.
* `TauCeti.lintegral_ofReal_rpow_Ioc` and `TauCeti.lintegral_ofReal_rpow_Ici_of_lt`: the same two
  values over `(0, a]` and over `[c, ∞)`.
* `TauCeti.eLpNorm_indicator_rpow`: the `L^r` norm of `t ^ a` on `(0, ∞)` restricted to a measurable
  set `S` is `(∫_{S ∩ (0, ∞)} t ^ (a r)) ^ (1 / r)`.
* `TauCeti.lintegral_indicator_ofReal_rpow_Ioi`: the same integral truncated at the height where
  `c * t` reaches `a : ℝ≥0∞`, evaluated to `c ^ (-(s + 1)) / (s + 1) * a ^ (s + 1)`.
* `TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi`: the integral over the complementary region,
  where `c * t` is at least `a`, evaluated to `c ^ (-(s + 1)) / (-(s + 1)) * a ^ (s + 1)` for
  `s < -1`.
* `TauCeti.lintegral_indicator_ofReal_mul_rpow_lt_le` and
  `TauCeti.lintegral_indicator_le_ofReal_mul_rpow_le`: the same two integrals cut off by the power
  threshold `c * t ^ γ` instead of `c * t`, for either sign of `γ`.
* `TauCeti.setLIntegral_Ioi_rpow_mul_ite_le`: an upper bound for the kernel `t ^ (-s - 1)`
  restricted by a linear threshold, with constant and linear weights.

* `TauCeti.setLIntegral_Ioo_mul_rpow_le_inv_two_mul_add`: the rescaling step of a good-`λ`
  estimate, bounding `∫₀ᴺ m(t) t^(p-1) dt` by half of itself plus `2^p` times the integral of the
  error term.
* `TauCeti.setLIntegral_Ioc_ite_rpow_le`: an upper-tail bound for a negative power restricted by
  a linear threshold.
* `TauCeti.setLIntegral_Ioc_rpow_mul_ite_le`: the same bound with constant and linear weights.
* `TauCeti.setLIntegral_comp_mul_left_mul_rpow`: the substitution `t = c s` in a lower integral
  against the weight `t ^ q`.
* `TauCeti.lintegral_lintegral_comp_eq_mul_lintegral_rpow`: integrating a monotone kernel
  `K t (f x)` with `∫₀^∞ K t y dt = C y ^ p` in the height `t` gives `C ∫ f ^ p dμ`, on an arbitrary
  measure space.
* `TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul`: the layer cake formula for an
  `ℝ≥0∞`-valued function.
* `MeasureTheory.Measure.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul`:
  the upper layer-cake inequality for an `ℝ≥0∞`-valued function without a measurability assumption.
* `TauCeti.lintegral_ofReal_rpow_le_lintegral_meas_lt_mul`: the upper layer-cake inequality
  specialized to an almost everywhere nonnegative real function without a measurability assumption.
* `TauCeti.lintegral_rpow_le_of_measure_lt_le_rpow_mul`: a power tail bound
  `ν {u > t} ≤ t ^ (-ε) W` above a level `m` bounds `∫⁻ u ^ p` for `p < ε`.
* `TauCeti.lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow`: **Kolmogorov's inequality**
  `∫⁻ u ^ p ∂ν ≤ ε / (ε - p) W ^ (p / ε) ν(univ) ^ (1 - p / ε)` under the tail bound at every
  height.
* `TauCeti.sum_rpow_le_of_forall_mul_card_rpow_le`: the counting-measure form of Kolmogorov's
  inequality, `∑ i ∈ Λ, u i ^ p ≤ B^p (#Λ)^(1 - p/q) / (1 - p/q)` for a nonnegative family
  with weak `ℓ^q` bound `B` and `0 ≤ p < q`.
* `TauCeti.exists_contDiff_deriv_eq_rpow`: a `C¹` primitive of `γ (min (t⁺, K)) ^ (γ - 1)` with
  bounded derivative, vanishing on `(-∞, 0]` and dominating `(min (t⁺, K)) ^ γ`.
* `TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top`: a function with finite positive
  power integral is carried by a σ-finite part of the measure.
* `TauCeti.sigmaFinite_of_lintegral_edist_rpow_ne_top`: a measure against which a
  nonpositive power of the distance to a point has finite integral is σ-finite.

## References

* L. Grafakos, *Classical Fourier Analysis*, Proposition 1.1.4.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {s : ℝ}

/-- The lower integral of `t ^ s` over a bounded interval `(0, a)`, for `-1 < s` and `0 ≤ a`: the
power is integrable at the origin and the value is the expected antiderivative.

Nonnegativity of `a` is needed: for `a < 0` the interval is empty while `a ^ (s + 1)`, a real power
at a negative base, need not vanish. -/
theorem lintegral_ofReal_rpow_Ioo (hs : -1 < s) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (a ^ (s + 1) / (s + 1)) := by
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => t ^ s) (Ioo 0 a) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := a) hs
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha] at h
    exact h.mono_set Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) a)] fun t : ℝ => t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le s
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl hs), Real.zero_rpow hs1.ne',
    sub_zero]

/-- The lower integral over `(0, a)` of `ENNReal.ofReal (t ^ b) ^ p`, for real exponents
`b` and `p`, is `a ^ (b * p + 1) / (b * p + 1)` when `-1 < b * p` and `0 ≤ a`. -/
theorem lintegral_ofReal_rpow_rpow_Ioo {b p a : ℝ} (h : -1 < b * p) (ha : 0 ≤ a) :
    ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ b) ^ p =
      ENNReal.ofReal (a ^ (b * p + 1) / (b * p + 1)) := by
  calc _ = ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ (b * p)) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro t ht
        dsimp only
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht.1 _), ← Real.rpow_mul ht.1.le]
    _ = _ := lintegral_ofReal_rpow_Ioo h ha

/-- The lower integral of `t ^ s` over a bounded interval `(0, a)` diverges for `s ≤ -1` and
`0 < a`: the power is not integrable at the origin. Together with
`TauCeti.lintegral_ofReal_rpow_Ioo` this says that the integral is finite exactly when `-1 < s`. -/
theorem lintegral_ofReal_rpow_Ioo_eq_top (hs : s ≤ -1) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ s) = ∞ := by
  by_contra hne
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) a)] fun t : ℝ => t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le s
  have hint : IntegrableOn (fun t : ℝ => t ^ s) (Ioo 0 a) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).1 hne
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff ha).1 hint |>.not_ge hs

/-- The lower integral of `t ^ k` over `(0, a)` for a natural exponent `k` is
`a ^ (k + 1) / (k + 1)`: the natural-exponent case of `TauCeti.lintegral_ofReal_rpow_Ioo`. -/
theorem lintegral_ofReal_pow_Ioo (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ k) =
      ENNReal.ofReal (a ^ (k + 1) / (k + 1)) := by
  have h := lintegral_ofReal_rpow_Ioo (s := k) (by linarith [k.cast_nonneg (α := ℝ)]) ha
  have ha' : a ^ ((k : ℝ) + 1) = a ^ (k + 1) := by exact_mod_cast Real.rpow_natCast a (k + 1)
  simp_rw [Real.rpow_natCast] at h
  rw [h, ha']

/-- The lower integral of `(b - t) ^ k` over `(a, b)` for a natural exponent `k` is
`(b - a) ^ (k + 1) / (k + 1)`: the reflection of `TauCeti.lintegral_ofReal_pow_Ioo`. -/
theorem lintegral_ofReal_sub_pow_Ioo (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal ((b - t) ^ k) =
      ENNReal.ofReal ((b - a) ^ (k + 1) / (k + 1)) := by
  have h := (Measure.measurePreserving_sub_left volume b).setLIntegral_comp_preimage
    (s := Ioo 0 (b - a)) measurableSet_Ioo (f := fun t ↦ ENNReal.ofReal (t ^ k)) (by fun_prop)
  rwa [preimage_const_sub_Ioo, sub_sub_cancel, sub_zero,
    lintegral_ofReal_pow_Ioo k (sub_nonneg.2 hab)] at h

/-- The lower integral of `(b - t) ^ s` over `(a, b)` for a real exponent `s > -1` is
`(b - a) ^ (s + 1) / (s + 1)`: the reflection of `TauCeti.lintegral_ofReal_rpow_Ioo`. -/
theorem lintegral_ofReal_sub_rpow_Ioo {s : ℝ} (hs : -1 < s) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal ((b - t) ^ s) =
      ENNReal.ofReal ((b - a) ^ (s + 1) / (s + 1)) := by
  have h := (Measure.measurePreserving_sub_left volume b).setLIntegral_comp_preimage
    (s := Ioo 0 (b - a)) measurableSet_Ioo (f := fun t ↦ ENNReal.ofReal (t ^ s)) (by fun_prop)
  rwa [preimage_const_sub_Ioo, sub_sub_cancel, sub_zero,
    lintegral_ofReal_rpow_Ioo hs (sub_nonneg.2 hab)] at h

/-- The area of the triangle `{x ≤ s < t < y}`: `∫_{s ≥ x} (y - s)⁺ ds = ((y - x)⁺)² / 2`. The
integrand vanishes on `[y, ∞)`, so this is the case `k = 1` of
`TauCeti.lintegral_ofReal_sub_pow_Ioo`. -/
theorem lintegral_Ici_ofReal_sub (x y : ℝ) :
    ∫⁻ s in Ici x, ENNReal.ofReal (y - s) = ENNReal.ofReal (max (y - x) 0 ^ 2 / 2) := by
  rcases le_or_gt y x with hyx | hxy
  · rw [max_eq_right (by linarith), setLIntegral_congr_fun measurableSet_Ici
      (fun s hs ↦ by rw [ENNReal.ofReal_of_nonpos (by linarith [mem_Ici.1 hs])])]
    simp
  have hsupp : (fun s ↦ ENNReal.ofReal (y - s)).support ⊆ Iio y := fun s hs ↦ by
    simpa [Function.mem_support] using hs
  rw [← setLIntegral_eq_of_support_subset hsupp, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ici, ← setLIntegral_congr Ioo_ae_eq_Ico, max_eq_left (sub_nonneg.2 hxy.le)]
  simpa [one_add_one_eq_two] using lintegral_ofReal_sub_pow_Ioo 1 hxy.le

/-- The integral of `(x - c) ^ 2` over `[c - a, c + a]` is `2 a ^ 3 / 3`. For `a < 0` the interval
is empty and both sides are `0`. -/
theorem lintegral_Icc_ofReal_sub_sq (c a : ℝ) :
    ∫⁻ x in Icc (c - a) (c + a), ENNReal.ofReal ((x - c) ^ 2) = ENNReal.ofReal (2 * a ^ 3 / 3) := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [Icc_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.ofReal_of_nonpos (by linarith [Odd.pow_neg (n := 3) (by decide) ha])]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - c) ^ 2).integrableOn_Icc)
      (.of_forall fun _ ↦ sq_nonneg _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2), integral_pow]
  congr 1
  ring

/-- The lower integral of `t ^ s` over `(0, ∞)` diverges, for every exponent `s`: the power fails
to be integrable at the origin or at infinity, according as `s ≤ -1` or `-1 < s`. -/
theorem lintegral_ofReal_rpow_Ioi (s : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) = ∞ := by
  by_contra hne
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ => t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg ht.le s
  exact not_integrableOn_Ioi_rpow s
    ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).1 hne)

/-- The lower integral of `t ^ s` over a half-line `(c, ∞)`, for `s < -1` and `0 < c`: the power
is integrable at infinity and the value is `-c ^ (s + 1) / (s + 1)`, as for the Bochner integral
`integral_Ioi_rpow_of_lt`. -/
theorem lintegral_ofReal_rpow_Ioi_of_lt (hs : s < -1) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (-c ^ (s + 1) / (s + 1)) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi c)] fun t : ℝ => t ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hc.trans ht).le s
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hs hc) hnn,
    integral_Ioi_rpow_of_lt hs hc]

/-- The lower integral of `t ^ s` over `(0, a]`, for `-1 < s` and `0 ≤ a`: the half-open form of
`TauCeti.lintegral_ofReal_rpow_Ioo`. -/
theorem lintegral_ofReal_rpow_Ioc (hs : -1 < s) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioc 0 a, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (a ^ (s + 1) / (s + 1)) := by
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_ofReal_rpow_Ioo hs ha]

/-- The lower integral of `t ^ s` over `[c, ∞)`, for `s < -1` and `0 < c`: the closed form of
`TauCeti.lintegral_ofReal_rpow_Ioi_of_lt`. -/
theorem lintegral_ofReal_rpow_Ici_of_lt (hs : s < -1) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ici c, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (-c ^ (s + 1) / (s + 1)) := by
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, lintegral_ofReal_rpow_Ioi_of_lt hs hc]

/-- If `f t ≤ C t ^ p` on `(0, a]`, then `t ^ s f t` has lower integral at most
`C a ^ (s + p + 1) / (s + p + 1)` over `(0, a]`, for `-1 < s + p`. The function `f` need be neither
measurable nor nonnegative: `ENNReal.ofReal` replaces negative values by `0`. -/
theorem setLIntegral_Ioc_ofReal_rpow_mul_le {p C a : ℝ} {f : ℝ → ℝ} (hsp : -1 < s + p)
    (h : ∀ t ∈ Ioc 0 a, f t ≤ C * t ^ p) :
    ∫⁻ t in Ioc 0 a, ENNReal.ofReal (t ^ s * f t) ≤
      ENNReal.ofReal (C * (a ^ (s + p + 1) / (s + p + 1))) := by
  rcases lt_or_ge a 0 with ha | ha
  · simp [Ioc_eq_empty_of_le ha.le]
  calc
    _ ≤ ∫⁻ t in Ioc 0 a, ENNReal.ofReal C * ENNReal.ofReal (t ^ (s + p)) := by
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
      rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg ht.1.le _), Real.rpow_add ht.1, mul_left_comm]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (h t ht) (Real.rpow_nonneg ht.1.le _))
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_rpow_Ioc hsp ha,
        ← ENNReal.ofReal_mul' (div_nonneg (Real.rpow_nonneg ha _) (by linarith))]

/-- If `f t ≤ C t ^ p` on `(c, ∞)`, `c > 0`, then `t ^ s f t` has lower integral at most
`-C c ^ (s + p + 1) / (s + p + 1)` over `(c, ∞)`, for `s + p < -1`. The function `f` need be neither
measurable nor nonnegative. -/
theorem setLIntegral_Ioi_ofReal_rpow_mul_le {p C c : ℝ} {f : ℝ → ℝ} (hsp : s + p < -1)
    (hc : 0 < c) (h : ∀ t ∈ Ioi c, f t ≤ C * t ^ p) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ s * f t) ≤
      ENNReal.ofReal (C * (-c ^ (s + p + 1) / (s + p + 1))) := by
  calc
    _ ≤ ∫⁻ t in Ioi c, ENNReal.ofReal C * ENNReal.ofReal (t ^ (s + p)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := hc.trans ht
      rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg ht0.le _), Real.rpow_add ht0, mul_left_comm]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (h t ht) (Real.rpow_nonneg ht0.le _))
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ofReal_rpow_Ioi_of_lt hsp hc,
        ← ENNReal.ofReal_mul' (div_nonneg_of_nonpos
          (neg_nonpos.2 (Real.rpow_nonneg hc.le _)) (by linarith))]

/-- The `L^r` norm, for `0 < r`, of the power `t ^ a` on `(0, ∞)` restricted to a measurable set
`S` is `(∫_{S ∩ (0, ∞)} t ^ (a r) dt) ^ (1 / r)`. -/
theorem eLpNorm_indicator_rpow {r : ℝ} (hr : 0 < r) {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ) :
    eLpNorm (S.indicator ((Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ a))) (ENNReal.ofReal r) =
      (∫⁻ t in S ∩ Ioi 0, ENNReal.ofReal (t ^ (a * r))) ^ r⁻¹ := by
  have hmeas : Measurable (S.indicator ((Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ a))) :=
    ((by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ a)).indicator
      measurableSet_Ioi).indicator hS
  have hpt : ∀ t, (S.indicator ((Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ a)) t) ^ r =
      (S ∩ Ioi 0).indicator (fun t ↦ ENNReal.ofReal (t ^ (a * r))) t := fun t ↦ by
    rw [indicator_indicator]
    by_cases ht : t ∈ S ∩ Ioi 0
    · have ht0 : 0 ≤ t := (mem_Ioi.1 ht.2).le
      rw [indicator_of_mem ht, indicator_of_mem ht,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht0 a) hr.le, ← Real.rpow_mul ht0]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, ENNReal.zero_rpow_of_pos hr]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top
      hmeas.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le, one_div]
  simp only [eNorm_eq_self, hpt]
  rw [lintegral_indicator (hS.inter measurableSet_Ioi)]

/-- **A finite threshold on `c * t` cuts `(0, ∞)` down to a bounded interval.** For `0 < c` and
`a ≠ ∞`, the indicator of `{t | ENNReal.ofReal (c * t) < a}` agrees at every positive `t` with the
indicator of `(0, a.toReal / c)`, whatever the integrand. -/
private theorem indicator_ofReal_mul_lt_eq_indicator_Ioo {a : ℝ≥0∞} (ha : a ≠ ∞) {c : ℝ}
    (hc : 0 < c) (f : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    {t : ℝ | ENNReal.ofReal (c * t) < a}.indicator f t =
      (Ioo (0 : ℝ) (a.toReal / c)).indicator f t := by
  have ht' : (0 : ℝ) < t := ht
  have hiff : t ∈ {t : ℝ | ENNReal.ofReal (c * t) < a} ↔ t ∈ Ioo (0 : ℝ) (a.toReal / c) := by
    rw [Set.mem_ofPred, Set.mem_Ioo, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) ha,
      lt_div_iff₀ hc, mul_comm c t]
    exact ⟨fun h => ⟨ht', h⟩, fun h => h.2⟩
  simp only [Set.indicator_apply, hiff]

/-- The lower integral of `t ^ s` over `(0, ∞)`, truncated at the height where `c * t` reaches a
threshold `a : ℝ≥0∞`: for `-1 < s` and `0 < c`,

`∫⁻ t in (0, ∞), [c * t < a] * t ^ s = c ^ (-(s + 1)) / (s + 1) * a ^ (s + 1)`.

For a finite `a` the cut-off makes this the integral over `(0, a / c)` evaluated by
`TauCeti.lintegral_ofReal_rpow_Ioo`; for `a = ∞` the cut-off is vacuous and both sides are `∞`, by
`TauCeti.lintegral_ofReal_rpow_Ioi`. This is the inner integral of the real interpolation method,
where `a` is the value of the function being interpolated at a point. -/
theorem lintegral_indicator_ofReal_rpow_Ioi (hs : -1 < s) {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal (c * t) < a}.indicator (fun t => ENNReal.ofReal (t ^ s)) t =
      ENNReal.ofReal (c ^ (-(s + 1)) / (s + 1)) * a ^ (s + 1) := by
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hconst : (0 : ℝ) < c ^ (-(s + 1)) / (s + 1) := by positivity
  rcases eq_or_ne a ∞ with rfl | ha
  · -- The cut-off is vacuous and the integral diverges.
    have hmem : ∀ t : ℝ, t ∈ {t : ℝ | ENNReal.ofReal (c * t) < ∞} := fun t =>
      Set.mem_ofPred.2 ENNReal.ofReal_lt_top
    rw [setLIntegral_congr_fun measurableSet_Ioi
        (fun t _ => Set.indicator_of_mem (hmem t) _),
      lintegral_ofReal_rpow_Ioi, ENNReal.top_rpow_of_pos hs1,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hconst).ne']
  rcases eq_or_ne a 0 with rfl | ha0
  · -- The cut-off is empty and both sides vanish.
    simp [ENNReal.zero_rpow_of_pos hs1]
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (fun t ht => indicator_ofReal_mul_lt_eq_indicator_Ioo ha hc _ ht)]
  -- abbreviate only now: `set` folds `a.toReal`, which the cut-off lemma above spells out
  set b : ℝ := a.toReal
  have hb0 : 0 < b := ENNReal.toReal_pos ha0 ha
  have hab : a = ENNReal.ofReal b := (ENNReal.ofReal_toReal ha).symm
  -- The elementary real identity behind the constant `c ^ (-(s + 1))`.
  have hreal : (b / c) ^ (s + 1) / (s + 1) = c ^ (-(s + 1)) / (s + 1) * b ^ (s + 1) := by
    have hcp : c ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    rw [Real.div_rpow hb0.le hc.le, Real.rpow_neg hc.le]
    field_simp
  rw [lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
    lintegral_ofReal_rpow_Ioo hs (by positivity), hab,
    ENNReal.ofReal_rpow_of_nonneg hb0.le hs1.le, ← ENNReal.ofReal_mul hconst.le, hreal]

/-- **A threshold already passed by `c * t` cuts `(0, ∞)` down to a half-line.** For `0 < c` and
`a ≠ ∞`, the indicator of `{t | a ≤ ENNReal.ofReal (c * t)}` agrees at every positive `t` with the
indicator of `[a.toReal / c, ∞)`, whatever the integrand. -/
private theorem indicator_le_ofReal_mul_eq_indicator_Ici {a : ℝ≥0∞} (ha : a ≠ ∞) {c : ℝ}
    (hc : 0 < c) (f : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    {t : ℝ | a ≤ ENNReal.ofReal (c * t)}.indicator f t =
      (Ici (a.toReal / c)).indicator f t := by
  have ht' : (0 : ℝ) < t := ht
  have hiff : t ∈ {t : ℝ | a ≤ ENNReal.ofReal (c * t)} ↔ t ∈ Ici (a.toReal / c) := by
    rw [Set.mem_ofPred, Set.mem_Ici,
      ENNReal.le_ofReal_iff_toReal_le ha (by positivity), div_le_iff₀ hc, mul_comm c t]
  simp only [Set.indicator_apply, hiff]

/-- The lower integral of `t ^ s` over `(0, ∞)`, restricted to the heights at which `c * t` has
already reached a threshold `a : ℝ≥0∞`: for `s < -1` and `0 < c`,

`∫⁻ t in (0, ∞), [a ≤ c * t] * t ^ s = c ^ (-(s + 1)) / (-(s + 1)) * a ^ (s + 1)`.

For a nonzero `a` this is the convergent tail integral over `[a / c, ∞)`; for `a = 0` the
restriction is vacuous and both sides are `∞`, by `TauCeti.lintegral_ofReal_rpow_Ioi`, while for
`a = ∞` the region is empty and both sides vanish. This is the inner integral that the real
interpolation method pairs with the part of a function *below* the height `c * t`, the exponent
range `s < -1` being the one in which the power is integrable at infinity; the complementary
region is `TauCeti.lintegral_indicator_ofReal_rpow_Ioi`. -/
theorem lintegral_indicator_le_ofReal_rpow_Ioi (hs : s < -1) {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | a ≤ ENNReal.ofReal (c * t)}.indicator (fun t => ENNReal.ofReal (t ^ s)) t =
      ENNReal.ofReal (c ^ (-(s + 1)) / (-(s + 1))) * a ^ (s + 1) := by
  have hs1 : s + 1 < 0 := by linarith
  have hs1' : (0 : ℝ) < -(s + 1) := by linarith
  have hconst : (0 : ℝ) < c ^ (-(s + 1)) / (-(s + 1)) := by positivity
  rcases eq_or_ne a ∞ with rfl | ha
  · -- No positive `t` reaches the threshold, and `∞ ^ (s + 1) = 0`.
    have hempty : ∀ t : ℝ, t ∉ {t : ℝ | (∞ : ℝ≥0∞) ≤ ENNReal.ofReal (c * t)} := fun t ht =>
      absurd (top_le_iff.1 ht) ENNReal.ofReal_ne_top
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (fun t _ => Set.indicator_of_notMem (hempty t) _)]
    simp [ENNReal.top_rpow_of_neg hs1]
  rcases eq_or_ne a 0 with rfl | ha0
  · -- Every positive `t` reaches the threshold, and the integral diverges at the origin.
    have hall : ∀ t : ℝ, t ∈ {t : ℝ | (0 : ℝ≥0∞) ≤ ENNReal.ofReal (c * t)} := fun _ =>
      Set.mem_ofPred.2 zero_le
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun t _ => Set.indicator_of_mem (hall t) _),
      lintegral_ofReal_rpow_Ioi, ENNReal.zero_rpow_of_neg hs1,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hconst).ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (fun t ht => indicator_le_ofReal_mul_eq_indicator_Ici ha hc _ ht)]
  -- abbreviate only now: `set` folds `a.toReal`, which the cut-off lemma above spells out
  set b : ℝ := a.toReal
  have hb0 : 0 < b := ENNReal.toReal_pos ha0 ha
  have hbc : 0 < b / c := by positivity
  have hab : a = ENNReal.ofReal b := (ENNReal.ofReal_toReal ha).symm
  -- The elementary real identity behind the constant `c ^ (-(s + 1))`.
  have hreal : -(b / c) ^ (s + 1) / (s + 1) = c ^ (-(s + 1)) / (-(s + 1)) * b ^ (s + 1) := by
    have hcp : c ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    rw [Real.div_rpow hb0.le hc.le, Real.rpow_neg hc.le]
    field_simp
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Set.inter_eq_self_of_subset_left (Set.Ici_subset_Ioi.2 hbc),
    lintegral_ofReal_rpow_Ici_of_lt hs hbc, hreal, hab,
    ENNReal.ofReal_rpow_of_pos hb0, ← ENNReal.ofReal_mul hconst.le]

/-- At a positive `t`, the power threshold `c * t ^ γ` is the `γ`-th power of the linear threshold
`c ^ γ⁻¹ * t`. -/
private theorem ofReal_mul_rpow_eq_ofReal_mul_rpow {c γ t : ℝ} (hc : 0 < c) (hγ : γ ≠ 0)
    (ht : 0 < t) : ENNReal.ofReal (c * t ^ γ) = ENNReal.ofReal (c ^ γ⁻¹ * t) ^ γ := by
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by positivity) ht.le,
    Real.rpow_inv_rpow hc.le hγ]

/-- Two cut-offs that agree at every positive `t` give the same integral over `(0, ∞)`. -/
private theorem setLIntegral_Ioi_indicator_congr {S S' : Set ℝ}
    (h : ∀ t : ℝ, 0 < t → (t ∈ S ↔ t ∈ S')) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), S.indicator g t = ∫⁻ t in Ioi (0 : ℝ), S'.indicator g t :=
  setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
    by_cases hS : t ∈ S
    · rw [indicator_of_mem hS, indicator_of_mem ((h t ht).1 hS)]
    · rw [indicator_of_notMem hS, indicator_of_notMem (mt (h t ht).2 hS)]

/-- The constant and the power of the level produced by the linear threshold `c ^ γ⁻¹ * t` and the
level `a ^ γ⁻¹`, rewritten in terms of `c` and `a`. -/
private theorem ofReal_rpow_inv_mul_rpow_inv_rpow {c γ : ℝ} (hc : 0 < c) (k : ℝ) (a : ℝ≥0∞) :
    ENNReal.ofReal ((c ^ γ⁻¹) ^ (-(s + 1)) / k) * (a ^ γ⁻¹) ^ (s + 1) =
      ENNReal.ofReal (c ^ (-((s + 1) / γ)) / k) * a ^ ((s + 1) / γ) := by
  have h₁ : γ⁻¹ * -(s + 1) = -((s + 1) / γ) := by ring
  have h₂ : γ⁻¹ * (s + 1) = (s + 1) / γ := by ring
  rw [← Real.rpow_mul hc.le, ← ENNReal.rpow_mul, h₁, h₂]

/-- The lower integral of `t ^ s` over `(0, ∞)`, cut off where the power threshold `c * t ^ γ`
stays below a level `a : ℝ≥0∞`. For `0 < c` and `(s + 1) / γ > 0`,

`∫⁻ t in (0, ∞), [c * t ^ γ < a] * t ^ s ≤ c ^ (-(s + 1) / γ) / |s + 1| * a ^ ((s + 1) / γ)`.

For `γ > 0` the cut-off is the interval `(0, (a / c) ^ (1 / γ))` and `s > -1`; for `γ < 0` it is
the half-line beyond that point and `s < -1`. The case `γ = 1` is
`TauCeti.lintegral_indicator_ofReal_rpow_Ioi`. -/
theorem lintegral_indicator_ofReal_mul_rpow_lt_le {c γ : ℝ} (hc : 0 < c)
    (hsγ : 0 < (s + 1) / γ) (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal (c * t ^ γ) < a}.indicator (fun t => ENNReal.ofReal (t ^ s)) t ≤
      ENNReal.ofReal (c ^ (-((s + 1) / γ)) / |s + 1|) * a ^ ((s + 1) / γ) := by
  have hγ : γ ≠ 0 := by rintro rfl; simp at hsγ
  have hc' : 0 < c ^ γ⁻¹ := Real.rpow_pos_of_pos hc _
  rw [← ofReal_rpow_inv_mul_rpow_inv_rpow hc]
  rcases hγ.lt_or_gt with hγ | hγ
  · -- For `γ < 0` the cut-off is a half-line, where `s < -1`.
    have hs : s + 1 < 0 := by
      by_contra! h
      exact (div_nonpos_of_nonneg_of_nonpos h hγ.le).not_gt hsγ
    rw [setLIntegral_Ioi_indicator_congr (S' := {t | a ^ γ⁻¹ < ENNReal.ofReal (c ^ γ⁻¹ * t)})
      (fun t ht => by simp only [mem_ofPred_eq, ofReal_mul_rpow_eq_ofReal_mul_rpow hc hγ.ne ht,
        ENNReal.rpow_inv_lt_iff_of_neg hγ]), abs_of_neg hs,
      ← lintegral_indicator_le_ofReal_rpow_Ioi (by linarith) hc']
    exact lintegral_mono fun t => indicator_le_indicator_of_subset
      (ofPred_subset_ofPred.2 fun _ h => h.le)
      (fun _ => zero_le) t
  · -- For `γ > 0` the cut-off is a bounded interval, where `s > -1`.
    have hs : 0 < s + 1 := by
      by_contra! h
      exact (div_nonpos_of_nonpos_of_nonneg h hγ.le).not_gt hsγ
    rw [setLIntegral_Ioi_indicator_congr (S' := {t | ENNReal.ofReal (c ^ γ⁻¹ * t) < a ^ γ⁻¹})
      (fun t ht => by simp only [mem_ofPred_eq, ofReal_mul_rpow_eq_ofReal_mul_rpow hc hγ.ne' ht,
        ENNReal.lt_rpow_inv_iff hγ]), abs_of_pos hs,
      lintegral_indicator_ofReal_rpow_Ioi (by linarith) hc']

/-- The lower integral of `t ^ s` over `(0, ∞)`, cut off where the power threshold `c * t ^ γ`
has reached a level `a : ℝ≥0∞`. For `0 < c` and `(s + 1) / γ < 0`,

`∫⁻ t in (0, ∞), [a ≤ c * t ^ γ] * t ^ s ≤ c ^ (-(s + 1) / γ) / |s + 1| * a ^ ((s + 1) / γ)`.

This is the region complementary to `TauCeti.lintegral_indicator_ofReal_mul_rpow_lt_le`; the case
`γ = 1` is `TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi`. -/
theorem lintegral_indicator_le_ofReal_mul_rpow_le {c γ : ℝ} (hc : 0 < c)
    (hsγ : (s + 1) / γ < 0) (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | a ≤ ENNReal.ofReal (c * t ^ γ)}.indicator (fun t => ENNReal.ofReal (t ^ s)) t ≤
      ENNReal.ofReal (c ^ (-((s + 1) / γ)) / |s + 1|) * a ^ ((s + 1) / γ) := by
  have hγ : γ ≠ 0 := by rintro rfl; simp at hsγ
  have hc' : 0 < c ^ γ⁻¹ := Real.rpow_pos_of_pos hc _
  rw [← ofReal_rpow_inv_mul_rpow_inv_rpow hc]
  rcases hγ.lt_or_gt with hγ | hγ
  · -- For `γ < 0` the region is a bounded interval, where `s > -1`. It differs from the strict
    -- cut-off only at the single point where `c ^ γ⁻¹ * t` equals the level.
    have hs : 0 < s + 1 := by
      by_contra! h
      exact (div_nonneg_of_nonpos h hγ.le).not_gt hsγ
    rw [setLIntegral_Ioi_indicator_congr (S' := {t | ENNReal.ofReal (c ^ γ⁻¹ * t) ≤ a ^ γ⁻¹})
      (fun t ht => by simp only [mem_ofPred_eq, ofReal_mul_rpow_eq_ofReal_mul_rpow hc hγ.ne ht,
        ENNReal.le_rpow_inv_iff_of_neg hγ]), abs_of_pos hs,
      ← lintegral_indicator_ofReal_rpow_Ioi (by linarith) hc']
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (Measure.ae_ne volume ((a ^ γ⁻¹).toReal / c ^ γ⁻¹))] with t ht hne
    simp only [indicator_apply, mem_ofPred_eq]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · refine absurd ?_ hne
      have heq : ENNReal.ofReal (c ^ γ⁻¹ * t) = a ^ γ⁻¹ := le_antisymm h₁ (not_lt.1 h₂)
      rw [← heq, ENNReal.toReal_ofReal (mul_pos hc' ht).le]
      field_simp
    · exact zero_le
    · exact le_rfl
  · -- For `γ > 0` the region is a half-line, where `s < -1`.
    have hs : s + 1 < 0 := by
      by_contra! h
      exact (div_nonneg h hγ.le).not_gt hsγ
    rw [setLIntegral_Ioi_indicator_congr (S' := {t | a ^ γ⁻¹ ≤ ENNReal.ofReal (c ^ γ⁻¹ * t)})
      (fun t ht => by simp only [mem_ofPred_eq, ofReal_mul_rpow_eq_ofReal_mul_rpow hc hγ.ne' ht,
        ENNReal.rpow_inv_le_iff hγ]), abs_of_neg hs,
      lintegral_indicator_le_ofReal_rpow_Ioi (by linarith) hc']

/-- The kernel `t ^ (-s - 1)`, integrated against the weight `a * r` over those `t ∈ (0, ∞)` with
`r ≤ t * D`, is at most `D ^ s / s * a * r ^ (1 - s)`, for `0 < s` and `0 ≤ r`. For `0 < D` and
`0 < r` the region is the half-line `[r / D, ∞)` and the bound is attained, the tail integral
`∫_{r / D}^∞ t ^ (-s - 1) dt` being `D ^ s r ^ (-s) / s`; for `D ≤ 0` and `0 < r` the region is
empty. For `r = 0` the weight `a * r` vanishes, so the integral is `0`. -/
theorem setLIntegral_Ioi_rpow_mul_ite_le (hs : 0 < s) (a : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) (D : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-s - 1)) *
        (a * if r ≤ t * D then ENNReal.ofReal r else 0) ≤
      ENNReal.ofReal (D ^ s / s) * (a * ENNReal.ofReal r ^ (1 - s)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rcases le_or_gt D 0 with hD | hD
  · -- No positive `t` reaches the threshold.
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) fun t (ht : 0 < t) => by
      simp [show ¬r ≤ t * D by nlinarith]]
    simp
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-s - 1)) *
      (a * if r ≤ t * D then ENNReal.ofReal r else 0) = a * ENNReal.ofReal r *
        {t : ℝ | ENNReal.ofReal r ≤ ENNReal.ofReal (D * t)}.indicator
          (fun t => ENNReal.ofReal (t ^ (-s - 1))) t := fun t _ => by
    simp only [indicator_apply, mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff', hr.not_ge, or_false,
      mul_comm D t]
    split_ifs <;> ring
  have hmeas : Measurable ({t : ℝ | ENNReal.ofReal r ≤ ENNReal.ofReal (D * t)}.indicator
      fun t => ENNReal.ofReal (t ^ (-s - 1))) :=
    (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-s - 1))).indicator
      (measurableSet_le measurable_const (by fun_prop))
  -- Evaluate the integral with the tail-integral formula.
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul _ hmeas,
    lintegral_indicator_le_ofReal_rpow_Ioi (by linarith) hD]
  -- What remains is algebra; splitting `r ^ (1 - s)` needs `r ≠ 0, ∞` in `ℝ≥0∞`.
  have hsplit : ENNReal.ofReal r ^ (1 - s) = ENNReal.ofReal r * ENNReal.ofReal r ^ (-s) := by
    rw [sub_eq_add_neg, ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top,
      ENNReal.rpow_one]
  simp only [sub_add_cancel, neg_neg, hsplit]
  exact le_of_eq (by ring)

/-- Substituting `t = c s`, for `c > 0`, in a lower integral against the weight `t ^ q` over any set
of reals: the weight is homogeneous of degree `q`, so the substitution costs the factor
`c ^ (-(q + 1))`. Here `T` is the preimage of `S` under `s ↦ c s`. -/
theorem setLIntegral_comp_mul_left_mul_rpow (g : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c)
    {S T : Set ℝ} (hST : ∀ s, s ∈ T ↔ c * s ∈ S) (q : ℝ) :
    ∫⁻ s in T, g (c * s) * ENNReal.ofReal (s ^ q) =
      ENNReal.ofReal (c ^ (-(q + 1))) * ∫⁻ t in S, g t * ENNReal.ofReal (t ^ q) := by
  set e := (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  set G : ℝ → ℝ≥0∞ := fun t => g t * ENNReal.ofReal (t ^ q)
  have he : volume.map e = ENNReal.ofReal |c⁻¹| • volume := Real.map_volume_mul_left hc.ne'
  have h : ∫⁻ s in e ⁻¹' S, G (e s) = ENNReal.ofReal |c⁻¹| * ∫⁻ t in S, G t :=
    setLIntegral_comp_preimage_of_map_eq_smul he G S
  have hT' : e ⁻¹' S = T := by
    ext s
    exact (hST s).symm
  rw [hT'] at h
  simp only [e, G, Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft₀, abs_inv,
    abs_of_pos hc] at h
  have hcongr : ∫⁻ s in T, g (c * s) * ENNReal.ofReal ((c * s) ^ q) =
      ∫⁻ s in T, ENNReal.ofReal (c ^ q) * (g (c * s) * ENNReal.ofReal (s ^ q)) :=
    lintegral_congr fun s => by
      rw [Real.mul_rpow_of_nonneg_left hc.le, ENNReal.ofReal_mul (Real.rpow_nonneg hc.le q)]
      ring
  rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have hinv : ENNReal.ofReal (c ^ (-q)) * ENNReal.ofReal (c ^ q) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hc]
    simp
  calc ∫⁻ s in T, g (c * s) * ENNReal.ofReal (s ^ q)
      = ENNReal.ofReal (c ^ (-q)) *
          (ENNReal.ofReal (c ^ q) * ∫⁻ s in T, g (c * s) * ENNReal.ofReal (s ^ q)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = ENNReal.ofReal (c ^ (-q)) * ENNReal.ofReal c⁻¹ *
          ∫⁻ t in S, g t * ENNReal.ofReal (t ^ q) := by
        rw [h, mul_assoc]
    _ = ENNReal.ofReal (c ^ (-(q + 1))) * ∫⁻ t in S, g t * ENNReal.ofReal (t ^ q) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg_one, ← Real.rpow_add hc,
          neg_add]

/-- The rescaling step of the truncated Fefferman–Stein estimate. If `m (2 s) ≤ c m(s) + τ(s)` for
all `s > 0`, with `2^p c ≤ 1 / 2` and `τ` measurable, then substituting `t = 2 s` bounds
`∫₀ᴺ m(t) t^(p-1) dt` by half of itself plus `2^p ∫₀^∞ τ(s) s^(p-1) ds`. In the good-`λ` inequality
`c` is `K γ` and `τ(s)` is `σ(γ s)`. -/
theorem setLIntegral_Ioo_mul_rpow_le_inv_two_mul_add
    {m τ : ℝ → ℝ≥0∞} {p N : ℝ} {c : ℝ≥0∞} (hτ : Measurable τ)
    (hlevel : ∀ s : ℝ, 0 < s → m (2 * s) ≤ c * m s + τ s)
    (hconst : ENNReal.ofReal (2 ^ p) * c ≤ 2⁻¹) :
    ∫⁻ t in Ioo 0 N, m t * ENNReal.ofReal (t ^ (p - 1)) ≤
      2⁻¹ * (∫⁻ t in Ioo 0 N, m t * ENNReal.ofReal (t ^ (p - 1))) +
        ENNReal.ofReal (2 ^ p) * ∫⁻ s in Ioi (0 : ℝ), τ s * ENNReal.ofReal (s ^ (p - 1)) := by
  rcases le_or_gt N 0 with hN | hN
  · simp [Ioo_eq_empty hN.not_gt]
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 1))
  set I : ℝ → ℝ≥0∞ := fun N => ∫⁻ t in Ioo 0 N, m t * w t
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hscale := setLIntegral_comp_mul_left_mul_rpow m two_pos
    (S := Ioo 0 N) (T := Ioo 0 (N / 2)) (fun s => by
      simp only [mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)
    (p - 1)
  rw [sub_add_cancel] at hscale
  have h2p : ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (2 ^ (-p)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    simp
  have hc : c ≠ ∞ :=
    (ENNReal.lt_top_of_mul_ne_top_right
      (ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) hconst)
      (ENNReal.ofReal_pos.2 (by positivity)).ne').ne
  have hτw : Measurable fun s => τ s * w s := hτ.mul hw
  -- fold the `set` abbreviations `I`, `w` in the goal; `set` cannot abstract under the binder
  change I N ≤ 2⁻¹ * I N + ENNReal.ofReal (2 ^ p) * ∫⁻ s in Ioi (0 : ℝ), τ s * w s
  calc I N = ENNReal.ofReal (2 ^ p) * ∫⁻ s in Ioo 0 (N / 2), m (2 * s) * w s := by
        rw [hscale, ← mul_assoc, h2p, one_mul]
    _ ≤ ENNReal.ofReal (2 ^ p) * ∫⁻ s in Ioo 0 (N / 2), (c * (m s * w s) + τ s * w s) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_)
        rw [← mul_assoc, ← add_mul]
        gcongr
        exact hlevel s hs.1
    _ = ENNReal.ofReal (2 ^ p) * (c * I (N / 2) + ∫⁻ s in Ioo 0 (N / 2), τ s * w s) := by
        rw [lintegral_add_right' _ hτw.aemeasurable, lintegral_const_mul' _ _ hc]
    _ ≤ ENNReal.ofReal (2 ^ p) * (c * I N + ∫⁻ s in Ioi (0 : ℝ), τ s * w s) := by
        gcongr
        · exact lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))
        · exact Ioo_subset_Ioi_self
    _ ≤ 2⁻¹ * I N + ENNReal.ofReal (2 ^ p) * ∫⁻ s in Ioi (0 : ℝ), τ s * w s := by
        rw [mul_add, ← mul_assoc]
        gcongr

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞} {p : ℝ}

/-- A function with a finite `L^p` norm is carried by a σ-finite part of the measure: the
superlevel sets `{f > 1 / (n + 1)}` have finite measure by Chebyshev's inequality applied to
`f ^ p`, and they exhaust `{f > 0}`. -/
theorem sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top (hf : AEMeasurable f μ)
    (hp : 0 < p) (htop : ∫⁻ x, f x ^ p ∂μ ≠ ∞) : SigmaFinite (μ.restrict {x | 0 < f x}) := by
  refine sigmaFinite_restrict_pos_of_measure_lt_ne_top fun n => ?_
  have hne : ((n : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp)
  have hε : ((n : ℝ≥0∞) + 1)⁻¹ ^ p ≠ 0 := (ENNReal.rpow_pos (by simp) hne).ne'
  have hset : {x | ((n : ℝ≥0∞) + 1)⁻¹ < f x} ⊆ {x | ((n : ℝ≥0∞) + 1)⁻¹ ^ p ≤ f x ^ p} :=
    fun x hx => ENNReal.rpow_le_rpow (le_of_lt hx) hp.le
  exact ((measure_mono hset).trans (meas_ge_le_lintegral_div (hf.pow_const p) hε
    (ENNReal.rpow_ne_top_of_nonneg hp.le hne))).trans_lt (ENNReal.div_lt_top htop hε) |>.ne

/-- A measure against which a nonpositive power of the distance to some point has finite integral
is σ-finite. -/
theorem sigmaFinite_of_lintegral_edist_rpow_ne_top {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} {s : ℝ} (hs : s ≤ 0) {x : X}
    (h : ∫⁻ z, edist x z ^ s ∂ν ≠ ∞) : SigmaFinite ν := by
  have hpos : {z : X | 0 < edist x z ^ s} = Set.univ := by
    refine Set.eq_univ_iff_forall.2 fun z ↦ ?_
    by_cases hz : edist x z = 0
    · rcases hs.eq_or_lt with rfl | hs
      · simp
      · simp [hz, ENNReal.zero_rpow_of_neg hs]
    · exact ENNReal.rpow_pos (pos_iff_ne_zero.2 hz) (edist_ne_top x z)
  have hσ := sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top (μ := ν)
    (f := fun z ↦ edist x z ^ s) (p := 1)
    (by fun_prop : Continuous fun z : X ↦ edist x z ^ s).measurable.aemeasurable
    zero_lt_one (by simpa using h)
  rwa [hpos, Measure.restrict_univ] at hσ

/-- A positive power of `f` vanishes off `{f > 0}`, so restricting `μ` to `{f > 0}` changes none
of its set integrals. With `TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top` this
reduces estimates for `f` in `Lᵖ` to a σ-finite measure. -/
theorem setLIntegral_rpow_restrict_pos (hf : Measurable f) {r : ℝ} (hr : 0 < r) (S : Set α) :
    ∫⁻ x in S, f x ^ r ∂(μ.restrict {x | 0 < f x}) = ∫⁻ x in S, f x ^ r ∂μ := by
  have hpos : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const hf
  have hsupp : Function.support (fun x => f x ^ r) ⊆ {x | 0 < f x} := by
    refine Function.support_subset_iff'.2 fun x hx => ?_
    have hx0 : f x = 0 := by simpa [Set.mem_ofPred, nonpos_iff_eq_zero] using hx
    simp [hx0, ENNReal.zero_rpow_of_pos hr]
  rw [Measure.restrict_restrict' hpos, Set.inter_comm, ← Measure.restrict_restrict hpos]
  exact setLIntegral_eq_of_support_subset hsupp

/-- The whole-space case of `TauCeti.setLIntegral_rpow_restrict_pos`: restricting `μ` to
`{f > 0}` does not change the integral of a positive power of `f`. -/
theorem lintegral_rpow_restrict_pos (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, f x ^ r ∂(μ.restrict {x | 0 < f x}) = ∫⁻ x, f x ^ r ∂μ := by
  simpa using setLIntegral_rpow_restrict_pos hf hr univ

/-- The case of `TauCeti.lintegral_lintegral_comp_eq_mul_lintegral_rpow` in which a superlevel set
`{g > c}` with `c ^ p ≠ 0` has infinite measure: both sides are infinite. -/
private theorem lintegral_lintegral_comp_eq_mul_lintegral_rpow_of_measure_eq_top
    {K : ℝ → ℝ≥0∞ → ℝ≥0∞} (hK : Measurable (Function.uncurry K)) (hmono : ∀ t, Monotone (K t))
    {C : ℝ≥0∞} (hC : C ≠ 0) (hp : 0 < p) (hKy : ∀ y, ∫⁻ t in Ioi (0 : ℝ), K t y = C * y ^ p)
    {g : α → ℝ≥0∞} (hg : Measurable g) {c : ℝ≥0∞} (hcp : c ^ p ≠ 0) (hn : μ {x | c < g x} = ∞) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K t (g x) ∂μ = C * ∫⁻ x, g x ^ p ∂μ := by
  have hlower : ∀ F : ℝ≥0∞ → ℝ≥0∞, Monotone F → F c * ∞ ≤ ∫⁻ x, F (g x) ∂μ := fun F hF =>
    hn ▸ (mul_measure_le_setLIntegral₀ (measurableSet_lt measurable_const hg).nullMeasurableSet
      fun x hx => hF hx.le).trans (setLIntegral_le_lintegral _ _)
  have hR : ∫⁻ x, g x ^ p ∂μ = ∞ :=
    top_le_iff.1 <| (ENNReal.mul_top hcp).symm.le.trans
      (hlower (· ^ p) fun _ _ hab => ENNReal.rpow_le_rpow hab hp.le)
  have hL : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K t (g x) ∂μ = ∞ := by
    refine top_le_iff.1 ?_
    calc ∞ = C * c ^ p * ∞ := (ENNReal.mul_top (mul_ne_zero hC hcp)).symm
      _ = ∫⁻ t in Ioi (0 : ℝ), K t c * ∞ := by
        rw [lintegral_mul_const _ hK.of_uncurry_right, hKy]
      _ ≤ _ := lintegral_mono fun t => hlower (K t) (hmono t)
  rw [hL, hR, ENNReal.mul_top hC]

/-- Integrating a monotone kernel `K t` of `f` in the height `t`: if
`∫₀^∞ K t y dt = C y ^ p` for every `y`, then `∫₀^∞ ∫ K t (f x) dμ dt = C ∫ f ^ p dμ` for every
measure `μ`. If `C = 0` or `p = 0`, both sides are `C μ(univ)`, so both vanish when `C = 0`.
Otherwise monotonicity forces `p > 0`, and only the part of `μ` carried by `{f > 0}` enters: when it
is σ-finite this is Tonelli's theorem, and when it is not, some superlevel set `{f > c}` with
`c > 0` has infinite measure, which makes both sides infinite because `C ≠ 0`. -/
theorem lintegral_lintegral_comp_eq_mul_lintegral_rpow {K : ℝ → ℝ≥0∞ → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hmono : ∀ t, Monotone (K t))
    {C : ℝ≥0∞} (hKy : ∀ y, ∫⁻ t in Ioi (0 : ℝ), K t y = C * y ^ p)
    (hf : AEMeasurable f μ) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K t (f x) ∂μ = C * ∫⁻ x, f x ^ p ∂μ := by
  by_cases hconst : ∀ y : ℝ≥0∞, C * y ^ p = C
  · -- If `C = 0` or `p = 0`, squeeze `K t (f x)` between the constants `K t 0` and `K t ∞`.
    have hint : ∀ y, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ _, K t y ∂μ = C * μ univ := fun y => by
      simp_rw [lintegral_const]
      rw [lintegral_mul_const _ hK.of_uncurry_right, hKy, hconst]
    rw [← lintegral_const_mul'' _ (hf.pow_const p)]
    simp_rw [hconst, lintegral_const]
    exact le_antisymm
      ((lintegral_mono fun t => lintegral_mono fun x => hmono t le_top).trans_eq (hint ∞))
      ((hint 0).symm.trans_le (lintegral_mono fun t => lintegral_mono fun x => hmono t bot_le))
  have hC : C ≠ 0 := by rintro rfl; simp at hconst
  have hp0 : p ≠ 0 := by rintro rfl; simp at hconst
  -- For `p < 0` the integral of `K t y` would decrease from `∞` at `y = 0` to `0` at `y = ∞`.
  have hp : 0 < p := by
    refine (le_of_not_gt fun hneg => ?_).lt_of_ne' hp0
    have h := lintegral_mono (μ := volume.restrict (Ioi (0 : ℝ))) fun t =>
      hmono t (bot_le : (0 : ℝ≥0∞) ≤ ∞)
    rw [hKy, hKy] at h
    simp [ENNReal.zero_rpow_of_neg hneg, ENNReal.top_rpow_of_neg hneg, hC] at h
  have hK0 : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), K t 0 = 0 :=
    (lintegral_eq_zero_iff hK.of_uncurry_right).1 (by simp [hKy, hp])
  have hae := hf.ae_eq_mk
  have h₁ : ∀ t, ∫⁻ x, K t (f x) ∂μ = ∫⁻ x, K t (hf.mk f x) ∂μ := fun t =>
    lintegral_congr_ae (hae.mono fun x hx => by simp only [hx])
  have h₂ : ∫⁻ x, f x ^ p ∂μ = ∫⁻ x, hf.mk f x ^ p ∂μ :=
    lintegral_congr_ae (hae.mono fun x hx => by simp only [hx])
  simp_rw [h₁, h₂]
  have hg : Measurable (hf.mk f) := hf.measurable_mk
  generalize hf.mk f = g at hg ⊢
  by_cases hlev : ∀ n : ℕ, μ {x | ((n : ℝ≥0∞) + 1)⁻¹ < g x} ≠ ∞
  · -- Tonelli's theorem on the σ-finite part of `μ` carried by `{g > 0}`.
    have := sigmaFinite_restrict_pos_of_measure_lt_ne_top hlev
    rw [lintegral_congr_ae (hK0.mono fun t ht => (setLIntegral_eq_of_support_subset
      (s := {x | 0 < g x}) <| Function.support_subset_iff'.2 fun x hx => by
        have hx0 : g x = 0 := nonpos_iff_eq_zero.1 (not_lt.1 (mt Set.mem_ofPred.2 hx))
        rw [hx0, ht]).symm), ← lintegral_rpow_restrict_pos (μ := μ) hg hp]
    have hKg : Measurable (Function.uncurry fun (t : ℝ) (x : α) => K t (g x)) :=
      hK.comp (measurable_fst.prodMk (hg.comp measurable_snd))
    rw [lintegral_lintegral_swap hKg.aemeasurable]
    simp_rw [hKy]
    exact lintegral_const_mul _ (hg.pow_const p)
  · obtain ⟨n, hn⟩ := not_forall.1 hlev
    exact lintegral_lintegral_comp_eq_mul_lintegral_rpow_of_measure_eq_top hK hmono hC hp hKy hg
      (ENNReal.rpow_pos (by simp) (by simp)).ne' (not_not.1 hn)

variable {β : Type*} [MeasurableSpace β]

/-- **The layer cake formula** for an `ℝ≥0∞`-valued function: for `0 < p`,

`∫⁻ u ^ p ∂ν = p * ∫⁻ t in (0, ∞), ν {u > t} * t ^ (p - 1)`,

where the superlevel set is cut at the threshold `ENNReal.ofReal t`.

This is `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul` for a function that is allowed to
take the value `∞`; no finiteness hypothesis is needed, because both sides are `∞` as soon as
`{u = ∞}` has positive measure. -/
theorem lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (ν : Measure β) {u : β → ℝ≥0∞}
    (hu : AEMeasurable u ν) {p : ℝ} (hp : 0 < p) :
    ∫⁻ y, u y ^ p ∂ν = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 1)) := by
  rcases eq_or_ne (ν {y | u y = ∞}) 0 with hnull | hnull
  · -- `u` is finite almost everywhere, so `ENNReal.toReal` transports Mathlib's formula.
    have hfin : ∀ᵐ y ∂ν, u y ≠ ∞ := by rw [ae_iff]; simpa using hnull
    have hg : AEMeasurable (fun y => (u y).toReal) ν := hu.ennreal_toReal
    have hnn : 0 ≤ᵐ[ν] fun y => (u y).toReal := .of_forall fun _ => ENNReal.toReal_nonneg
    have hL : ∫⁻ y, u y ^ p ∂ν = ∫⁻ y, ENNReal.ofReal ((u y).toReal ^ p) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfin] with y hy
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hy]
    rw [hL, lintegral_rpow_eq_lintegral_meas_lt_mul ν hnn hg hp]
    refine congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun t ht => congrArg₂ _ ?_ rfl)
    refine measure_congr ?_
    filter_upwards [hfin] with y hy
    exact (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hy).symm
  · -- `u = ∞` on a set of positive measure: both sides are `∞`.
    have hL : ∫⁻ y, u y ^ p ∂ν = ∞ := by
      have hlevel : {y | u y ^ p = ∞} = {y | u y = ∞} :=
        Set.ext fun y => ENNReal.rpow_eq_top_iff_of_pos hp
      refine lintegral_eq_top_of_measure_eq_top_ne_zero (hu.pow_const p) ?_
      rwa [hlevel]
    have hR : ∫⁻ t in Ioi (0 : ℝ), ν {y | ENNReal.ofReal t < u y} *
        ENNReal.ofReal (t ^ (p - 1)) = ∞ := by
      have hsub : ∀ {t : ℝ}, {y | u y = ∞} ⊆ {y | ENNReal.ofReal t < u y} := by
        intro t y (hy : u y = ∞)
        rw [Set.mem_ofPred_eq, hy]
        exact ENNReal.ofReal_lt_top
      refine top_le_iff.1 ?_
      calc (∞ : ℝ≥0∞)
          = ν {y | u y = ∞} * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) := by
            rw [lintegral_ofReal_rpow_Ioi (p - 1), ENNReal.mul_top hnull]
        _ = ∫⁻ t in Ioi (0 : ℝ), ν {y | u y = ∞} * ENNReal.ofReal (t ^ (p - 1)) :=
            (lintegral_const_mul _ (by fun_prop)).symm
        _ ≤ _ := lintegral_mono fun t => mul_le_mul_left (measure_mono hsub) _
    rw [hL, hR, ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne']

/-- For any `u : β → ℝ≥0∞` and `0 < p`, the lower integral of `u ^ p` is at most
`p` times the integral over `t > 0` of the measure of `{x | ENNReal.ofReal t < u x}`
weighted by `t ^ (p - 1)`. The function may take the value `∞` and need not be measurable. -/
theorem _root_.MeasureTheory.Measure.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul
    (ν : Measure β) {u : β → ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, u x ^ p ∂ν ≤ ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), ν {x | ENNReal.ofReal t < u x} * ENNReal.ofReal (t ^ (p - 1)) := by
  obtain ⟨v, hv, hle, hint⟩ := exists_measurable_le_lintegral_rpow_eq (μ := ν) u hp.le
  calc
    ∫⁻ x, u x ^ p ∂ν = ∫⁻ x, v x ^ p ∂ν := hint
    _ = _ := lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hv.aemeasurable hp
    _ ≤ _ := by
      gcongr ENNReal.ofReal p * ?_
      refine setLIntegral_mono' measurableSet_Ioi fun t _ ↦ ?_
      have hsub : {x | ENNReal.ofReal t < v x} ⊆ {x | ENNReal.ofReal t < u x} :=
        fun x hx ↦ hx.trans_le (hle x)
      exact mul_le_mul_left (measure_mono hsub) _

/-- For `f : β → ℝ` almost everywhere nonnegative and `0 < p`, the lower integral of
`ENNReal.ofReal (f x ^ p)` is at most `p` times the integral over `t > 0` of the measure of
`{x | t < f x}` weighted by `t ^ (p - 1)`. The function `f` need not be measurable. -/
theorem lintegral_ofReal_rpow_le_lintegral_meas_lt_mul {ν : Measure β} {f : β → ℝ}
    (hf : 0 ≤ᵐ[ν] f)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂ν ≤ ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ), ν {x | t < f x} * ENNReal.ofReal (t ^ (p - 1)) := by
  calc
    ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂ν = ∫⁻ x, (ENNReal.ofReal (f x)) ^ p ∂ν := by
      refine lintegral_congr_ae (hf.mono fun x hx ↦ ?_)
      exact (ENNReal.ofReal_rpow_of_nonneg hx hp.le).symm
    _ ≤ _ := ν.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul (u := ENNReal.ofReal ∘ f) hp
    _ = _ := by
      refine congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg₂ _ ?_ rfl)
      apply congrArg ν
      exact Set.ext fun _ ↦ ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Set.mem_Ioi.mp ht).le

/-- **A power tail bound gives integrability below its exponent.** Let `0 ≤ p < ε` and `m > 0`,
and suppose that the superlevel sets of `u` above `m` decay like a power,
`ν {u > t} ≤ t ^ (-ε) W` for every `t > m`. Then

`∫⁻ u ^ p ∂ν ≤ m ^ p ν univ + p / (ε - p) m ^ (p - ε) W`.

On a finite measure space this is the quantitative inclusion of weak `L^ε` into `Lᵖ`: below the
level `m` the superlevel sets are bounded by the whole space, above it by the tail bound. No
measurability of `u` is needed. -/
theorem lintegral_rpow_le_of_measure_lt_le_rpow_mul (ν : Measure β) {u : β → ℝ≥0∞}
    {p ε m : ℝ} (hp : 0 ≤ p) (hpε : p < ε) (hm : 0 < m) {W : ℝ≥0∞}
    (h : ∀ t, m < t → ν {y | ENNReal.ofReal t < u y} ≤ ENNReal.ofReal (t ^ (-ε)) * W) :
    ∫⁻ y, u y ^ p ∂ν ≤
      ENNReal.ofReal (m ^ p) * ν univ + ENNReal.ofReal (p / (ε - p) * m ^ (p - ε)) * W := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  refine (ν.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul hp).trans ?_
  rw [← Ioc_union_Ioi_eq_Ioi hm.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  -- Below `m`, the superlevel sets are bounded by the whole space.
  have h₁ : ∫⁻ t in Ioc 0 m, ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ν univ * ENNReal.ofReal (m ^ p / p) := by
    calc _ ≤ ∫⁻ t in Ioc 0 m, ν univ * ENNReal.ofReal (t ^ (p - 1)) :=
          lintegral_mono fun t ↦ by gcongr; exact subset_univ _
      _ = ν univ * ENNReal.ofReal (m ^ p / p) := by
          rw [lintegral_const_mul _ (by fun_prop), setLIntegral_congr Ioo_ae_eq_Ioc.symm,
            lintegral_ofReal_rpow_Ioo (by linarith) hm.le, sub_add_cancel]
  -- Above `m`, they are bounded by the tail bound.
  have h₂ : ∫⁻ t in Ioi m, ν {y | ENNReal.ofReal t < u y} * ENNReal.ofReal (t ^ (p - 1)) ≤
      W * ENNReal.ofReal (m ^ (p - ε) / (ε - p)) := by
    calc _ ≤ ∫⁻ t in Ioi m, W * ENNReal.ofReal (t ^ (p - 1 - ε)) := by
          refine setLIntegral_mono (by fun_prop) fun t ht ↦ ?_
          have ht0 : 0 < t := hm.trans ht
          calc _ ≤ ENNReal.ofReal (t ^ (-ε)) * W * ENNReal.ofReal (t ^ (p - 1)) := by
                gcongr; exact h t ht
            _ = W * ENNReal.ofReal (t ^ (p - 1 - ε)) := by
                rw [mul_comm _ W, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                  ← Real.rpow_add ht0, neg_add_eq_sub]
      _ = W * ENNReal.ofReal (m ^ (p - ε) / (ε - p)) := by
          rw [lintegral_const_mul _ (by fun_prop),
            lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hm,
            show p - 1 - ε + 1 = p - ε by ring, neg_div, ← div_neg, neg_sub]
  calc _ ≤ ENNReal.ofReal p * (ν univ * ENNReal.ofReal (m ^ p / p) +
        W * ENNReal.ofReal (m ^ (p - ε) / (ε - p))) := by gcongr
    _ = ENNReal.ofReal (p * (m ^ p / p)) * ν univ +
        ENNReal.ofReal (p * (m ^ (p - ε) / (ε - p))) * W := by
      rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul hp.le]
      ring
    _ = _ := by rw [mul_div_cancel₀ _ hp.ne', mul_div_assoc', div_mul_eq_mul_div]

/-- The two terms of `TauCeti.lintegral_rpow_le_of_measure_lt_le_rpow_mul` at the level
`m = (w / M) ^ (1 / ε)`, where `m ^ p M = m ^ (p - ε) w`, add up to
`ε / (ε - p) w ^ (p / ε) M ^ (1 - p / ε)`. -/
private theorem balance_level_rpow {p ε w M : ℝ} (hp : 0 < p) (hpε : p < ε) (hw : 0 < w)
    (hM : 0 < M) :
    ENNReal.ofReal (((w / M) ^ (1 / ε)) ^ p) * ENNReal.ofReal M +
        ENNReal.ofReal (p / (ε - p) * ((w / M) ^ (1 / ε)) ^ (p - ε)) * ENNReal.ofReal w =
      ENNReal.ofReal (ε / (ε - p)) * ENNReal.ofReal w ^ (p / ε) *
        ENNReal.ofReal M ^ (1 - p / ε) := by
  have hε : 0 < ε := hp.trans hpε
  have hεp : 0 < ε - p := sub_pos.2 hpε
  have hwM : 0 < w / M := div_pos hw hM
  -- The identity in `ℝ`: collapse the iterated powers, split the powers of `w / M`, and clear
  -- denominators.
  have hreal : ((w / M) ^ (1 / ε)) ^ p * M + p / (ε - p) * ((w / M) ^ (1 / ε)) ^ (p - ε) * w =
      ε / (ε - p) * w ^ (p / ε) * M ^ (1 - p / ε) := by
    have hexp₁ : 1 / ε * p = p / ε := by ring
    have hexp₂ : 1 / ε * (p - ε) = p / ε - 1 := by field_simp
    simp only [← Real.rpow_mul hwM.le, hexp₁, hexp₂]
    simp only [Real.rpow_sub hw, Real.rpow_sub hM, Real.rpow_one, Real.div_rpow hw.le hM.le]
    field_simp
    ring
  -- Both sides are `ENNReal.ofReal` of the two sides of `hreal`, all factors being nonnegative.
  have h₁ : 0 ≤ ((w / M) ^ (1 / ε)) ^ p := by positivity
  have h₂ : 0 ≤ p / (ε - p) * ((w / M) ^ (1 / ε)) ^ (p - ε) :=
    mul_nonneg (div_pos hp hεp).le (by positivity)
  have h₃ : 0 ≤ ε / (ε - p) := (div_pos hε hεp).le
  have h₄ : 0 ≤ ε / (ε - p) * w ^ (p / ε) := mul_nonneg h₃ (by positivity)
  calc _ = ENNReal.ofReal
        (((w / M) ^ (1 / ε)) ^ p * M + p / (ε - p) * ((w / M) ^ (1 / ε)) ^ (p - ε) * w) := by
        simp only [ENNReal.ofReal_add (mul_nonneg h₁ hM.le) (mul_nonneg h₂ hw.le),
          ENNReal.ofReal_mul h₁, ENNReal.ofReal_mul h₂]
    _ = ENNReal.ofReal (ε / (ε - p) * w ^ (p / ε) * M ^ (1 - p / ε)) := by rw [hreal]
    _ = _ := by
        simp only [ENNReal.ofReal_mul h₄, ENNReal.ofReal_mul h₃, ENNReal.ofReal_rpow_of_pos hw,
          ENNReal.ofReal_rpow_of_pos hM]

/-- **Kolmogorov's inequality.** Let `0 ≤ p < ε`, and suppose that the superlevel sets of `u`
decay like `ν {u > t} ≤ t ^ (-ε) W` at every height `t > 0`. Then

`∫⁻ u ^ p ∂ν ≤ ε / (ε - p) W ^ (p / ε) ν(univ) ^ (1 - p / ε)`.

This is `TauCeti.lintegral_rpow_le_of_measure_lt_le_rpow_mul` at the level `m` that balances its
two terms, `m ^ ε = W / ν(univ)`. For `u = ‖f‖` and `ν` the restriction of a measure to a set
`A`, it bounds the `Lᵖ` norm of a weak `L^ε` function on `A` by
`(ε / (ε - p)) ^ (1 / p) |A| ^ (1 / p - 1 / ε) ‖f‖_{ε, ∞}`. No measurability of `u` is needed. -/
theorem lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow (ν : Measure β) {u : β → ℝ≥0∞}
    {p ε : ℝ} (hp : 0 ≤ p) (hpε : p < ε) {W : ℝ≥0∞}
    (h : ∀ t, 0 < t → ν {y | ENNReal.ofReal t < u y} ≤ ENNReal.ofReal (t ^ (-ε)) * W) :
    ∫⁻ y, u y ^ p ∂ν ≤
      ENNReal.ofReal (ε / (ε - p)) * W ^ (p / ε) * ν univ ^ (1 - p / ε) := by
  have hε : 0 < ε := hp.trans_lt hpε
  rcases hp.eq_or_lt with rfl | hp
  · simp [hε.ne']
  have hpε' : 0 < p / ε := div_pos hp hε
  have h1 : 0 < 1 - p / ε := sub_pos.2 ((div_lt_one hε).2 hpε)
  have hc : ENNReal.ofReal (ε / (ε - p)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (div_pos hε (sub_pos.2 hpε))).ne'
  rcases eq_or_ne (ν univ) 0 with hM | hM
  · rw [Measure.measure_univ_eq_zero.1 hM, lintegral_zero_measure]
    exact zero_le
  have hMr : ν univ ^ (1 - p / ε) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hM, h1.not_gt]
  rcases eq_or_ne W 0 with rfl | hW
  · -- Every superlevel set is null, so the layer cake integrand vanishes.
    refine (ν.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul hp).trans (le_of_eq_of_le ?_ zero_le)
    refine mul_eq_zero_of_right _ (setLIntegral_eq_zero measurableSet_Ioi fun t ht => ?_)
    have h0 := h t ht
    rw [mul_zero, nonpos_iff_eq_zero] at h0
    simp [h0]
  rcases eq_or_ne W ∞ with rfl | hWt
  · rw [ENNReal.top_rpow_of_pos hpε', ENNReal.mul_top hc, ENNReal.top_mul hMr]
    exact le_top
  rcases eq_or_ne (ν univ) ∞ with hMt | hMt
  · rw [hMt, ENNReal.top_rpow_of_pos h1, ENNReal.mul_top (mul_ne_zero hc (by
      simp [ENNReal.rpow_eq_zero_iff, hW, hpε'.not_gt]))]
    exact le_top
  -- Balance the two terms at the level `m = (W / ν(univ)) ^ (1 / ε)`.
  obtain ⟨w, hw, rfl⟩ : ∃ w : ℝ, 0 < w ∧ W = ENNReal.ofReal w :=
    ⟨W.toReal, ENNReal.toReal_pos hW hWt, (ENNReal.ofReal_toReal hWt).symm⟩
  obtain ⟨M, hM0, hMM⟩ : ∃ M : ℝ, 0 < M ∧ ν univ = ENNReal.ofReal M :=
    ⟨(ν univ).toReal, ENNReal.toReal_pos hM hMt, (ENNReal.ofReal_toReal hMt).symm⟩
  have hm : 0 < (w / M) ^ (1 / ε) := by positivity
  refine (lintegral_rpow_le_of_measure_lt_le_rpow_mul ν hp.le hpε hm
    fun t ht => h t (hm.trans ht)).trans_eq ?_
  rw [hMM]
  exact balance_level_rpow hp hpε hw hM0

/-- Let `u` be a nonnegative family on a finite set `Λ` that satisfies the weak `ℓ^q` bound
`t (#S)^(1/q) ≤ B` whenever `u` is at least `t` on `S ⊆ Λ`. Then, for `0 ≤ p < q`, the sum of the
`p`-th powers of `u` over `Λ` is at most `B^p (#Λ)^(1 - p/q) / (1 - p/q)`. -/
theorem sum_rpow_le_of_forall_mul_card_rpow_le {ι : Type*} {u : ι → ℝ} {Λ : Finset ι} {B p q : ℝ}
    (hu : ∀ i ∈ Λ, 0 ≤ u i) (hp : 0 ≤ p) (hpq : p < q)
    (h : ∀ S ⊆ Λ, ∀ t : ℝ, (∀ i ∈ S, t ≤ u i) → t * (S.card : ℝ) ^ (1 / q) ≤ B) :
    ∑ i ∈ Λ, u i ^ p ≤ B ^ p * ((Λ.card : ℝ) ^ (1 - p / q) / (1 - p / q)) := by
  classical
  have hq : 0 < q := hp.trans_lt hpq
  have hB : 0 ≤ B := by simpa using h ∅ (Finset.empty_subset Λ) 0 (by simp)
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSingletonClass ι := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hθ : 0 < 1 - p / q := sub_pos.2 ((div_lt_one hq).2 hpq)
  have key := lintegral_rpow_le_mul_rpow_mul_measure_univ_rpow
    (Measure.count.restrict (Λ : Set ι)) (u := fun i ↦ ENNReal.ofReal (u i))
    hp hpq (W := ENNReal.ofReal (B ^ q)) (by
      intro t ht
      let S := Λ.filter fun i ↦ t < u i
      have hS : {i | ENNReal.ofReal t < ENNReal.ofReal (u i)} ∩ (Λ : Set ι) = ↑S := by
        ext i
        simp [S, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le, and_comm]
      rw [Measure.restrict_apply' Λ.measurableSet, hS, Measure.count_apply_finset,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_neg ht.le, ← div_eq_inv_mul, le_div_iff₀' (by positivity),
        ← Real.rpow_inv_rpow (Nat.cast_nonneg (α := ℝ) S.card) hq.ne',
        ← Real.mul_rpow ht.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (by simpa only [one_div] using h S (Finset.filter_subset _ _) t <|
              fun i hi ↦ (Finset.mem_filter.1 hi).2.le) hq.le)
  rw [lintegral_finset, Measure.restrict_apply_univ, Measure.count_apply_finset] at key
  simp only [Measure.count_singleton, mul_one] at key
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ Real.rpow_nonneg (hu i hi) p]
  refine le_trans (Finset.sum_le_sum fun i hi ↦
    (ENNReal.ofReal_rpow_of_nonneg (hu i hi) hp).ge) (key.trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hp hq.le),
    ← Real.rpow_mul hB, mul_div_cancel₀ _ hq.ne', ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show 1 - p / q = (q - p) / q by field_simp, div_div_eq_mul_div]
  ring

/-! ### A `C¹` primitive of a truncated power -/

/-- For `γ > 1` and `K > 0`, the primitive `F` of `γ (min (t⁺, K))^{γ - 1}` vanishing at `0` is a
`C¹` function with bounded derivative, vanishes on `(-∞, 0]` and dominates `(min (t⁺, K))^γ`. It
agrees with `t^γ` on `[0, K]` and continues linearly beyond `K`. -/
theorem exists_contDiff_deriv_eq_rpow (γ : ℝ) (hγ : 1 < γ) {K : ℝ} (hK : 0 < K) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ (∀ t, HasDerivAt F (γ * min (max t 0) K ^ (γ - 1)) t) ∧
      (∀ t ≤ 0, F t = 0) ∧ ∀ t, min (max t 0) K ^ γ ≤ F t := by
  set φ : ℝ → ℝ := fun t => γ * min (max t 0) K ^ (γ - 1)
  have hφc : Continuous φ := continuous_const.mul
    (((continuous_id.max continuous_const).min continuous_const).rpow_const fun _ =>
      Or.inr (by linarith))
  have hφ0 : ∀ t, 0 ≤ φ t := fun t =>
    mul_nonneg (by linarith) (Real.rpow_nonneg (le_min (le_max_right _ _) hK.le) _)
  set F : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, φ τ
  have hFd : ∀ t, HasDerivAt F (φ t) t := fun t => (hφc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hFderiv : deriv F = φ := funext fun t => (hFd t).deriv
  have hFdiff : Differentiable ℝ F := fun t => (hFd t).differentiableAt
  have hF0 : ∀ t ≤ 0, F t = 0 := fun t ht => by
    -- `φ` vanishes on `[t, 0]`, hence so does its integral from `0` to `t`.
    have hφt : EqOn φ (fun _ => 0) (uIcc 0 t) := fun τ hτ => by
      rw [uIcc_of_ge ht] at hτ
      simp only [φ, max_eq_right hτ.2, min_eq_left hK.le, Real.zero_rpow (by linarith : γ - 1 ≠ 0),
        mul_zero]
    exact (intervalIntegral.integral_congr hφt).trans intervalIntegral.integral_zero
  have hFpow : ∀ t, 0 ≤ t → t ≤ K → F t = t ^ γ := fun t ht0 htK => by
    have hd : ∀ τ ∈ uIcc 0 t, HasDerivAt (fun τ => τ ^ γ) (φ τ) τ := fun τ hτ => by
      rw [uIcc_of_le ht0] at hτ
      convert Real.hasDerivAt_rpow_const (x := τ) (Or.inr hγ.le) using 1
      simp only [φ, max_eq_left hτ.1, min_eq_left (hτ.2.trans htK)]
    have hFt : F t = t ^ γ - 0 ^ γ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hφc.intervalIntegrable _ _)
    rw [hFt, Real.zero_rpow (by linarith), sub_zero]
  refine ⟨F, contDiff_one_iff_deriv.2 ⟨hFdiff, hFderiv ▸ hφc⟩, hFd, hF0, fun t => ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht, min_eq_left hK.le, Real.zero_rpow (by linarith), hF0 t ht]
  · rw [max_eq_left ht, ← hFpow _ (le_min ht hK.le) (min_le_right _ _)]
    exact monotone_of_deriv_nonneg hFdiff (fun t => hFderiv ▸ hφ0 t) (min_le_left _ _)

end TauCeti
