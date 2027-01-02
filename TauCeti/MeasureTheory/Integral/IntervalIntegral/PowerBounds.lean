/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating complementary power bounds

A singular integrand can have two useful estimates: a power integrable at zero, and a power
integrable at infinity. Splitting at an arbitrary positive scale gives a bound independent of
the upper integration endpoint. This is useful for Hölder estimates of heat potentials, where
the scale is the square of the spatial separation.

The endpoint-singular form `TauCeti.norm_integral_le_of_ae_norm_le_rpow` reverses time and
specializes the scale to obtain a bound proportional to the spatial separation to the Hölder
exponent.

The one-sided estimates `TauCeti.intervalIntegral.intervalIntegrable_of_norm_le_mul_sub_rpow_right`
and `TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_right` treat `a ≤ b` and a
function with values in a normed group whose norm is bounded almost everywhere on `(a, b]` by
`K * (s - a) ^ u` with `-1 < u`. If the function is a.e. strongly measurable on `(a, b]`, it is
interval integrable; without any measurability assumption, the norm of its integral over `[a, b]`
is at most `K * ((b - a) ^ (u + 1) / (u + 1))`. Both use `TauCeti.intervalIntegrable_sub_const_rpow`
and `TauCeti.integral_sub_const_rpow`. The `_left` forms treat the singularity at `b`, with bound
`K * (b - s) ^ u`, using `TauCeti.intervalIntegrable_sub_rpow` and `TauCeti.integral_sub_rpow`.

For a power integrable at infinity,
`TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_rpow_of_lt_neg_one` bounds the integral
over `[a, b]`, `0 < a ≤ b`, of a function with `‖f s‖ ≤ K * s ^ u`, `u < -1`, by
`K * ∫_a^∞ s ^ u ds = K * (-a ^ (u + 1) / (u + 1))`, uniformly in `b`.

In the other direction, `TauCeti.intervalIntegral.le_sqrt_integral_sq_of_mul_le_abs_sub`
integrates a quadratic lower bound: a function with `w²` interval integrable on `[c - R, c + R]`,
whose increments there satisfy `|w z - w y| ≥ κ (z - y)`, has
`κ ≤ √(3 ∫_{c-R}^{c+R} w² / (2 R³))`. Folding the interval about `c` reduces this to
`w (c + s)² + w (c - s)² ≥ 2 κ² s²` integrated over `0 ≤ s ≤ R`.

`LipschitzOnWith.norm_intervalIntegral_sub_smul_le` integrates the linear bound of a Lipschitz
function: if `f` is `K`-Lipschitz between `a` and `b`, then `∫ x in a..b, f x` differs from
`(b - a) • f a` by at most `K * (b - a) ^ 2 / 2`.

`TauCeti.norm_intervalIntegral_sub_le_of_sub_le` compares two oriented interval integrals, with
respect to any measure on `ℝ`, that start at a common endpoint, by splitting both at a common
point. Each integrand must be interval integrable on its two pieces: from the starting endpoint to
the split point, and from the split point to its own final endpoint. No ordering of the endpoints
is assumed. The norm of the difference of the two integrals is then at most a bound for the
integral of the difference up to the split point plus bounds for the two tails.

`TauCeti.intervalIntegrable_rpow_sub_smul` integrates the endpoint kernel `(x - t)^(μ - 1)`,
`μ > 0`, against a function integrable near `0` and continuous up to `x`;
`TauCeti.intervalIntegrable_rpow_sub_smul_of_continuousOn` is the case of a function locally
integrable on `[0, ∞)` and continuous on `(0, ∞)`. This is the absolute convergence of the
Riemann–Liouville fractional integral `Γ(μ)⁻¹ ∫₀^x (x - t)^(μ - 1) g(t) dt`.
-/

public section

open MeasureTheory Set in
/-- The integral over `a..b` of a function that is `K`-Lipschitz between `a` and `b` differs from
`(b - a) • f a`, its left-endpoint approximation, by at most `K * (b - a) ^ 2 / 2`. No order of
`a` and `b` is assumed. -/
theorem LipschitzOnWith.norm_intervalIntegral_sub_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {K : NNReal} {a b : ℝ}
    (hf : LipschitzOnWith K f (uIcc a b)) :
    ‖(∫ x in a..b, f x) - (b - a) • f a‖ ≤ K * (b - a) ^ 2 / 2 := by
  have hf' : IntervalIntegrable f volume a b := hf.continuousOn.intervalIntegrable
  have hbound (x : ℝ) (hx : x ∈ uIoc a b) : ‖f x - f a‖ ≤ K * |x - a| := by
    simpa [Real.dist_eq, dist_eq_norm] using
      hf.dist_le_mul x (uIoc_subset_uIcc hx) a left_mem_uIcc
  have hlin : ∫ x in uIoc a b, |x - a| = (b - a) ^ 2 / 2 := by
    simpa [one_add_one_eq_two] using integral_pow_abs_sub_uIoc (a := a) (b := b) (n := 1)
  rw [← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub hf' intervalIntegrable_const]
  calc ‖∫ x in a..b, (f x - f a)‖ ≤ ∫ x in uIoc a b, ‖f x - f a‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ x in uIoc a b, K * |x - a| :=
        setIntegral_mono_on (hf'.sub intervalIntegrable_const).norm.def'
          (by fun_prop : Continuous fun x ↦ K * |x - a|).integrableOn_uIoc measurableSet_uIoc hbound
    _ = K * (b - a) ^ 2 / 2 := by rw [integral_const_mul, hlin, mul_div_assoc]

open MeasureTheory Set in
/-- A monotone function divided by the squared argument is integrable on any bounded
interval with positive lower endpoint. -/
theorem MonotoneOn.integrableOn_div_sq {U : ℝ → ℝ} {y b : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasureOnCompacts μ] (hU : MonotoneOn U (Icc y b)) (hy : 0 < y) :
    IntegrableOn (fun z ↦ U z / z ^ 2) (Ioc y b) μ := by
  have hc : ContinuousOn (fun z : ℝ ↦ (z ^ 2)⁻¹) (Icc y b) :=
    (continuousOn_id.pow 2).inv₀ fun z hz ↦ pow_ne_zero _ (hy.trans_le hz.1).ne'
  simp only [div_eq_mul_inv]
  exact ((hU.integrableOn_isCompact isCompact_Icc).mul_continuousOn hc
    isCompact_Icc).mono_set Ioc_subset_Icc_self

open MeasureTheory Set in
/-- Integrating a nonnegative nondecreasing function against `dz / z²` from `y` to
at least `2 * y` captures at least a quarter of `U y / y`. -/
theorem MonotoneOn.div_le_four_mul_setIntegral {U : ℝ → ℝ} {y b : ℝ}
    (hU : MonotoneOn U (Icc y b)) (hy : 0 < y) (hn : 0 ≤ U y) (hb : 2 * y ≤ b) :
    U y / y ≤ 4 * ∫ z in Ioc y b, U z / z ^ 2 := by
  have hi := hU.integrableOn_div_sq (μ := volume) hy
  have hle (z : ℝ) (hz : z ∈ Ioc y b) : U y ≤ U z :=
    hU (left_mem_Icc.mpr (by linarith)) (Ioc_subset_Icc_self hz) hz.1.le
  calc
    _ = 4 * (U y / (2 * y) ^ 2 * volume.real (Ioc y (2 * y))) := by
      rw [Real.volume_real_Ioc_of_le (by linarith)]
      field_simp
      ring
    _ ≤ 4 * ∫ z in Ioc y (2 * y), U z / z ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne
        (fun z hz ↦ ?_) (hi.mono_set (Ioc_subset_Ioc_right hb))
      have hz' := hy.trans hz.1
      have huz := hle z (Ioc_subset_Ioc_right hb hz)
      exact div_le_div₀ (hn.trans huz) huz (by positivity) (pow_le_pow_left₀ hz'.le hz.2 2)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall (Ioc_subset_Ioc_right hb))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact div_nonneg (hn.trans (hle z hz)) (sq_nonneg _)

namespace TauCeti

namespace intervalIntegral

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A function whose norm is bounded almost everywhere on `(a, b]` by `K * (s - a) ^ u` with
`-1 < u` is interval integrable on `[a, b]`, given that it is a.e. strongly measurable there. -/
theorem intervalIntegrable_of_norm_le_mul_sub_rpow_right {f : ℝ → E} {a b K u : ℝ}
    (hu : -1 < u) (hab : a ≤ b) (hmeas : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖f s‖ ≤ K * (s - a) ^ u) :
    IntervalIntegrable f volume a b := by
  rw [← uIoc_of_le hab] at hmeas hbound
  exact ((TauCeti.intervalIntegrable_sub_const_rpow hu a a b).const_mul K).mono_fun' hmeas hbound

/-- A function whose norm is bounded almost everywhere on `(a, b]` by `K * (s - a) ^ u` with
`-1 < u` has integral over `[a, b]` of norm at most `K * ((b - a) ^ (u + 1) / (u + 1))`. -/
theorem norm_integral_le_of_norm_le_mul_sub_rpow_right {f : ℝ → E} {a b K u : ℝ}
    (hu : -1 < u) (hab : a ≤ b)
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖f s‖ ≤ K * (s - a) ^ u) :
    ‖∫ s in a..b, f s‖ ≤ K * ((b - a) ^ (u + 1) / (u + 1)) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    ((ae_restrict_iff' measurableSet_Ioc).mp hbound)
    ((TauCeti.intervalIntegrable_sub_const_rpow hu a a b).const_mul K)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, TauCeti.integral_sub_const_rpow hu]

omit [NormedSpace ℝ E] in
/-- The mirror image of
`TauCeti.intervalIntegral.intervalIntegrable_of_norm_le_mul_sub_rpow_right`: the
singularity is at the right endpoint `b`. -/
theorem intervalIntegrable_of_norm_le_mul_sub_rpow_left {f : ℝ → E} {a b K u : ℝ}
    (hu : -1 < u) (hab : a ≤ b) (hmeas : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖f s‖ ≤ K * (b - s) ^ u) :
    IntervalIntegrable f volume a b := by
  rw [← uIoc_of_le hab] at hmeas hbound
  exact ((TauCeti.intervalIntegrable_sub_rpow hu a b).const_mul K).mono_fun' hmeas hbound

/-- The mirror image of
`TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_right`: the
singularity is at the right endpoint `b`. -/
theorem norm_integral_le_of_norm_le_mul_sub_rpow_left {f : ℝ → E} {a b K u : ℝ}
    (hu : -1 < u) (hab : a ≤ b)
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖f s‖ ≤ K * (b - s) ^ u) :
    ‖∫ s in a..b, f s‖ ≤ K * ((b - a) ^ (u + 1) / (u + 1)) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    ((ae_restrict_iff' measurableSet_Ioc).mp hbound)
    ((TauCeti.intervalIntegrable_sub_rpow hu a b).const_mul K)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, TauCeti.integral_sub_rpow hu]

/-- A function whose norm is bounded almost everywhere on `(a, b]`, `0 < a ≤ b`, by `K * s ^ u`
with `u < -1` and `0 ≤ K` has integral over `[a, b]` of norm at most
`K * ∫_a^∞ s ^ u ds = K * (-a ^ (u + 1) / (u + 1))`, a bound independent of `b`. -/
theorem norm_integral_le_of_norm_le_mul_rpow_of_lt_neg_one {f : ℝ → E} {a b K u : ℝ}
    (hu : u < -1) (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K)
    (hbound : ∀ᵐ s ∂volume.restrict (Ioc a b), ‖f s‖ ≤ K * s ^ u) :
    ‖∫ s in a..b, f s‖ ≤ K * (-a ^ (u + 1) / (u + 1)) := by
  have hint := integrableOn_Ioi_rpow_of_lt hu ha
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    ((ae_restrict_iff' measurableSet_Ioc).mp hbound)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ((hint.mono_set Ioc_subset_Ioi_self).const_mul K))).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
    ← integral_Ioi_rpow_of_lt hu ha]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint ?_
    (Filter.Eventually.of_forall Ioc_subset_Ioi_self)) hK
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : a < s)
  exact Real.rpow_nonneg (ha.trans hs).le u

/-- If `w ^ 2` is interval integrable on `[c - R, c + R]`, with `R > 0`, and `w` has increments
`|w z - w y| ≥ κ (z - y)` for `y ≤ z` in that interval, then
`κ ≤ √(3 ∫_{c-R}^{c+R} w² / (2 R³))`. Indeed
`w (c + s)² + w (c - s)² ≥ (w (c + s) - w (c - s))² / 2 ≥ 2 κ² s²`, and integrating over
`0 ≤ s ≤ R` gives `∫_{c-R}^{c+R} w² ≥ 2 κ² R³ / 3`. -/
theorem le_sqrt_integral_sq_of_mul_le_abs_sub {w : ℝ → ℝ} {c R κ : ℝ}
    (hw : IntervalIntegrable (fun t => w t ^ 2) volume (c - R) (c + R)) (hR : 0 < R)
    (h : ∀ y ∈ Icc (c - R) (c + R), ∀ z ∈ Icc (c - R) (c + R), y ≤ z →
      κ * (z - y) ≤ |w z - w y|) :
    κ ≤ √(3 * (∫ t in (c - R)..(c + R), w t ^ 2) / (2 * R ^ 3)) := by
  rcases lt_or_ge κ 0 with hκ | hκ
  · exact hκ.le.trans (Real.sqrt_nonneg _)
  have hc : c ∈ uIcc (c - R) (c + R) := mem_uIcc_of_le (by linarith) (by linarith)
  have hsub : uIcc 0 R ⊆ uIcc (-R) R :=
    uIcc_subset_uIcc (mem_uIcc_of_le (by linarith) hR.le) right_mem_uIcc
  have hp : IntervalIntegrable (fun s => w (c + s) ^ 2) volume 0 R :=
    (hw.comp_add_left c).mono_set
      (by rwa [show c - R - c = -R by ring, show c + R - c = R by ring])
  have hm : IntervalIntegrable (fun s => w (c - s) ^ 2) volume 0 R :=
    (hw.comp_sub_left c).mono_set
      (by rwa [show c - (c - R) = R by ring, show c - (c + R) = -R by ring, uIcc_comm R])
  -- Fold the integral about the centre `c`.
  have hfold : ∫ t in (c - R)..(c + R), w t ^ 2 =
      ∫ s in (0 : ℝ)..R, (w (c + s) ^ 2 + w (c - s) ^ 2) := by
    rw [intervalIntegral.integral_add hp hm,
      intervalIntegral.integral_comp_add_left (fun t => w t ^ 2),
      intervalIntegral.integral_comp_sub_left (fun t => w t ^ 2), add_zero, sub_zero]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hw.mono_set (uIcc_subset_uIcc_left hc))
      (hw.mono_set (uIcc_subset_uIcc_right hc))).symm.trans (add_comm _ _)
  have hint : 2 * κ ^ 2 * R ^ 3 / 3 ≤ ∫ t in (c - R)..(c + R), w t ^ 2 := by
    rw [hfold]
    calc 2 * κ ^ 2 * R ^ 3 / 3 = ∫ s in (0 : ℝ)..R, 2 * κ ^ 2 * s ^ 2 := by
          simp [integral_pow]
          ring
      _ ≤ _ := by
          refine intervalIntegral.integral_mono_on hR.le
            ((by fun_prop : Continuous fun s : ℝ => 2 * κ ^ 2 * s ^ 2).intervalIntegrable _ _)
            (hp.add hm) fun s hs => ?_
          have hs' := h (c - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (c + s)
            ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith [hs.1])
          have h2 : (2 * κ * s) ^ 2 ≤ (w (c + s) - w (c - s)) ^ 2 := by
            rw [← sq_abs (w (c + s) - w (c - s))]
            exact pow_le_pow_left₀ (by have := hs.1; positivity) (by linarith) 2
          nlinarith [sq_nonneg (w (c + s) + w (c - s))]
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

end intervalIntegral

open MeasureTheory Set Real

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integrate two complementary power bounds by splitting at `d`. The first power is integrable
at zero and the second at infinity; the resulting bound is uniform in the endpoint `t ≥ 0`. -/
theorem norm_intervalIntegral_le_of_rpow_bounds {f : ℝ → F} {a b A B d t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d) (ht : 0 ≤ t)
    (hnear : ∀ᵐ r ∂volume.restrict (Ioo 0 t), ‖f r‖ ≤ A * r ^ (a - 1))
    (hfar : ∀ᵐ r ∂volume.restrict (Ioo 0 t), ‖f r‖ ≤ B * r ^ (-b - 1)) :
    ‖∫ r in 0..t, f r‖ ≤ A / a * d ^ a + B / b * d ^ (-b) := by
  -- A non-integrable function has integral `0`.
  by_cases hf : IntervalIntegrable f volume 0 t
  swap
  · rw [intervalIntegral.integral_undef hf, norm_zero]
    positivity
  have hnear' : ∀ᵐ r ∂volume, r ∈ Ioc 0 t → ‖f r‖ ≤ A * r ^ (a - 1) := by
    rwa [restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioc] at hnear
  have hfar' : ∀ᵐ r ∂volume, r ∈ Ioc 0 t → ‖f r‖ ≤ B * r ^ (-b - 1) := by
    rwa [restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioc] at hfar
  have hsmall {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      ‖∫ r in 0..s, f r‖ ≤ A / a * s ^ a := by
    have hr : -1 < a - 1 := by linarith
    have hsub : Ioc 0 s ⊆ Ioc 0 t := Ioc_subset_Ioc_right hst
    have h := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_right (f := f)
      (a := 0) (b := s) (K := A) hr hs
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (hnear'.mono fun r hr hrs => by simpa using hr (hsub hrs)))
    calc ‖∫ r in 0..s, f r‖ ≤ A * ((s - 0) ^ (a - 1 + 1) / (a - 1 + 1)) := h
      _ = A / a * s ^ a := by
        rw [sub_zero, sub_add_cancel]
        ring
  by_cases htd : t ≤ d
  · exact (hsmall ht le_rfl).trans <| le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (rpow_le_rpow ht htd ha.le) (div_nonneg hA ha.le))
      (by positivity)
  · have hdt : d ≤ t := (lt_of_not_ge htd).le
    -- On `[d, t]`, integrate the second power bound `B * r ^ (-b - 1)`.
    have htail : ‖∫ r in d..t, f r‖ ≤ B / b * d ^ (-b) :=
      (TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_rpow_of_lt_neg_one
        (f := f) (u := -b - 1) (by linarith) hd hdt hB ((ae_restrict_iff' measurableSet_Ioc).mpr
          (hfar'.mono fun r hr hrs => hr ⟨hd.trans hrs.1, hrs.2⟩))).trans_eq
        (by rw [sub_add_cancel, neg_div_neg_eq]; ring)
    have hfd : IntervalIntegrable f volume 0 d := hf.mono_set (by
      rw [uIcc_of_le hd.le, uIcc_of_le ht]
      exact Icc_subset_Icc le_rfl hdt)
    have hft : IntervalIntegrable f volume d t := hf.mono_set (by
      rw [uIcc_of_le hdt, uIcc_of_le ht]
      exact Icc_subset_Icc hd.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hfd hft]
    exact (norm_add_le _ _).trans (add_le_add (hsmall hd.le hdt) htail)

/-- A constant bounding a norm almost everywhere against a function that is positive on
`(0, t)` is nonnegative. -/
private theorem nonneg_of_ae_norm_le_mul {F : Type*} [NormedAddCommGroup F] {Φ : ℝ → F}
    {w : ℝ → ℝ} {t C : ℝ} (ht : 0 < t) (hw : ∀ s ∈ Ioo 0 t, 0 < w s)
    (h : ∀ᵐ s, s ∈ Ioc 0 t → ‖Φ s‖ ≤ C * w s) : 0 ≤ C := by
  have h' : ∀ᵐ _ ∂volume.restrict (Ioo 0 t), 0 ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [h] with s hs hs'
    exact (mul_nonneg_iff_of_pos_right (hw s hs')).1 ((norm_nonneg _).trans (hs ⟨hs'.1, hs'.2.le⟩))
  have : (ae (volume.restrict (Ioo 0 t))).NeBot :=
    ae_neBot.2 (Measure.measure_univ_ne_zero.1 (by simp [ht]))
  exact h'.exists.elim fun _ h => h

open scoped Interval in
/-- Splitting a singular integral at distance `δ²` from its singular endpoint. If the integrand
is `O(A (t - s)^((α - 2)/2))`, which is integrable, and also `O(B δ (t - s)^((α - 3)/2))`, which is
integrable away from `s = t`, then using the first bound on `t - δ² < s < t` and the second on
`0 < s < t - δ²` bounds the integral over `[0, t]` by `(2A/α + 2B/(1 - α)) δ^α`. This is the time
integration behind parabolic Hölder estimates at two points at distance `δ`. -/
theorem norm_integral_le_of_ae_norm_le_rpow {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : ℝ → F} {α δ t A B : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t)
    (hδ : 0 < δ)
    (hΦA : ∀ᵐ s, s ∈ Ioc 0 t → ‖Φ s‖ ≤ A * (t - s) ^ ((α - 2) / 2))
    (hΦB : ∀ᵐ s, s ∈ Ioc 0 t → ‖Φ s‖ ≤ B * (t - s) ^ ((α - 3) / 2) * δ) :
    ‖∫ s in 0..t, Φ s‖ ≤ (2 / α * A + 2 / (1 - α) * B) * δ ^ α := by
  -- Both constants are nonnegative: the bounds hold at some point `s < t`, where `t - s > 0`.
  have hA : 0 ≤ A := nonneg_of_ae_norm_le_mul (Φ := Φ) (w := fun s => (t - s) ^ ((α - 2) / 2)) ht
    (fun _ hs => rpow_pos_of_pos (sub_pos.2 hs.2) _) hΦA
  have hB : 0 ≤ B := by
    refine (mul_nonneg_iff_of_pos_right hδ).1 (nonneg_of_ae_norm_le_mul (Φ := Φ)
      (w := fun s => (t - s) ^ ((α - 3) / 2)) (C := B * δ) ht
      (fun _ hs => rpow_pos_of_pos (sub_pos.2 hs.2) _) ?_)
    filter_upwards [hΦB] with s h hs
    exact (h hs).trans_eq (by ring)
  -- Reverse time to put the singular endpoint at zero, then split at scale `δ²`.
  have hrev : ∀ᵐ r ∂volume.restrict (Ioo 0 t),
      ‖Φ (t - r)‖ ≤ A * r ^ (α / 2 - 1) ∧
        ‖Φ (t - r)‖ ≤ (B * δ) * r ^ (-((1 - α) / 2) - 1) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [((volume : Measure ℝ).measurePreserving_sub_left t).quasiMeasurePreserving.ae
      (hΦA.and hΦB)] with r hr hrI
    have hmem : t - r ∈ Ioc 0 t := ⟨by linarith [hrI.2], by linarith [hrI.1]⟩
    have hnear := hr.1 hmem
    have hfar := hr.2 hmem
    rw [sub_sub_cancel] at hnear hfar
    constructor
    · have hexp : (α - 2) / 2 = α / 2 - 1 := by ring
      simpa only [hexp] using hnear
    · have hexp : (α - 3) / 2 = -((1 - α) / 2) - 1 := by ring
      rw [hexp] at hfar
      exact hfar.trans_eq (by ring)
  have hi := norm_intervalIntegral_le_of_rpow_bounds (by linarith : 0 < α / 2)
    (by linarith : 0 < (1 - α) / 2) hA (mul_nonneg hB hδ.le)
    (sq_pos_of_pos hδ) ht.le
    (hrev.mono fun _ h => h.1) (hrev.mono fun _ h => h.2)
  have heq : (∫ r in 0..t, Φ (t - r)) = ∫ s in 0..t, Φ s := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  rw [heq] at hi
  have hsq : (δ ^ 2) ^ (α / 2) = δ ^ α := by
    rw [← rpow_natCast_mul hδ.le]
    congr 1
    push_cast
    ring
  have hpow : (δ ^ 2) ^ (-((1 - α) / 2)) * δ = δ ^ α := by
    rw [← rpow_natCast_mul hδ.le, ← rpow_add_one hδ.ne']
    congr 1
    push_cast
    ring
  refine hi.trans_eq ?_
  rw [hsq]
  calc
    _ = 2 / α * A * δ ^ α + 2 / (1 - α) * B *
        ((δ ^ 2) ^ (-((1 - α) / 2)) * δ) := by field_simp
    _ = (2 / α * A + 2 / (1 - α) * B) * δ ^ α := by rw [hpow]; ring

/-- **Difference of two integrals over nearby intervals.** Split `∫ₐ^t g₁ ∂μ` and
`∫ₐ^{t'} g₂ ∂μ` at a common point `s₀`, given that `g₁` is interval integrable for `μ` on
`[a, s₀]` and `[s₀, t]` and `g₂` on `[a, s₀]` and `[s₀, t']`. If `‖∫ₐ^{s₀} (g₁ - g₂) ∂μ‖ ≤ D`,
`‖∫_{s₀}^t g₁ ∂μ‖ ≤ B₁` and `‖∫_{s₀}^{t'} g₂ ∂μ‖ ≤ B₂`, then
`‖∫ₐ^t g₁ ∂μ - ∫ₐ^{t'} g₂ ∂μ‖ ≤ D + B₁ + B₂`. The integrals are oriented, and no ordering of `a`,
`s₀`, `t` and `t'` is assumed. -/
theorem norm_intervalIntegral_sub_le_of_sub_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {μ : Measure ℝ} {g₁ g₂ : ℝ → V} {a s₀ t t' D B₁ B₂ : ℝ}
    (hg₁ : IntervalIntegrable g₁ μ a s₀) (hg₁' : IntervalIntegrable g₁ μ s₀ t)
    (hg₂ : IntervalIntegrable g₂ μ a s₀) (hg₂' : IntervalIntegrable g₂ μ s₀ t')
    (hD : ‖∫ s in a..s₀, (g₁ s - g₂ s) ∂μ‖ ≤ D) (h₁ : ‖∫ s in s₀..t, g₁ s ∂μ‖ ≤ B₁)
    (h₂ : ‖∫ s in s₀..t', g₂ s ∂μ‖ ≤ B₂) :
    ‖(∫ s in a..t, g₁ s ∂μ) - ∫ s in a..t', g₂ s ∂μ‖ ≤ D + B₁ + B₂ :=
  calc ‖(∫ s in a..t, g₁ s ∂μ) - ∫ s in a..t', g₂ s ∂μ‖
      = ‖((∫ s in a..s₀, g₁ s ∂μ) - ∫ s in a..s₀, g₂ s ∂μ) + (∫ s in s₀..t, g₁ s ∂μ) -
          ∫ s in s₀..t', g₂ s ∂μ‖ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hg₁ hg₁',
          ← intervalIntegral.integral_add_adjacent_intervals hg₂ hg₂']
        congr 1
        abel
    _ = ‖(∫ s in a..s₀, (g₁ s - g₂ s) ∂μ) + (∫ s in s₀..t, g₁ s ∂μ) -
          ∫ s in s₀..t', g₂ s ∂μ‖ := by
        rw [intervalIntegral.integral_sub hg₁ hg₂]
    _ ≤ D + B₁ + B₂ :=
        (norm_sub_le_of_le (norm_add_le _ _) le_rfl).trans (add_le_add (add_le_add hD h₁) h₂)

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `(t - s) ^ α • v s` is interval integrable on `a..t`, then `v` is integrable on `(a, x]`
for every `x < t`. -/
theorem _root_.IntervalIntegrable.integrableOn_of_rpow_sub_smul
    {μ : Measure ℝ} {a α t x : ℝ} {v : ℝ → E}
    (h : IntervalIntegrable (fun s ↦ (t - s) ^ α • v s) μ a t) (hx : x < t) :
    IntegrableOn v (Ioc a x) μ := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-α)) (Icc a x) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      .inl (sub_pos.2 (hs.2.trans_lt hx)).ne'
  refine ((h.1.mono_set (Ioc_subset_Ioc_right hx.le)).continuousOn_smul_of_subset hcont
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
  have hts : 0 < t - s := sub_pos.2 (hs.2.trans_lt hx)
  simp only [smul_smul]
  rw [← Real.rpow_add hts, neg_add_cancel, Real.rpow_zero, one_smul]

/-- At most one endpoint admits a power-weighted interval integral but has no larger
rational endpoint up to which the unweighted function is integrable. -/
theorem subsingleton_intervalIntegrable_rpow_sub_smul (μ : Measure ℝ) (a α : ℝ) (v : ℝ → E) :
    {t : ℝ | (¬∃ q : ℚ, t < q ∧ IntegrableOn v (Ioc a (q : ℝ)) μ) ∧
      IntervalIntegrable (fun s ↦ (t - s) ^ α • v s) μ a t}.Subsingleton := by
  have hle {t₁ t₂ : ℝ} (h₁ : ¬∃ q : ℚ, t₁ < q ∧ IntegrableOn v (Ioc a (q : ℝ)) μ)
      (h₂ : IntervalIntegrable (fun s ↦ (t₂ - s) ^ α • v s) μ a t₂) : t₂ ≤ t₁ := by
    by_contra! hlt
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
    exact h₁ ⟨q, hq₁, h₂.integrableOn_of_rpow_sub_smul hq₂⟩
  exact fun t₁ h₁ t₂ h₂ ↦ (hle h₂.1 h₁.2).antisymm (hle h₁.1 h₂.2)

/-- A kernel `(x - t)^(μ - 1)` against a function integrable near `0` and continuous up to `x`. -/
theorem intervalIntegrable_rpow_sub_smul {h : ℝ → E} {μ x c : ℝ} (hμ : 0 < μ)
    (hc : 0 < c) (hcx : c < x) (h₀ : IntegrableOn h (Ioc 0 c)) (h₁ : ContinuousOn h (Icc c x)) :
    IntervalIntegrable (fun t ↦ (x - t) ^ (μ - 1) • h t) volume 0 x := by
  refine IntervalIntegrable.trans (b := c) ?_ ?_
  · refine IntervalIntegrable.continuousOn_smul
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).2 h₀) ?_
    refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht ↦ Or.inl ?_
    rw [uIcc_of_le hc.le] at ht
    exact (sub_pos.mpr (ht.2.trans_lt hcx)).ne'
  · refine IntervalIntegrable.smul_continuousOn ?_ (by rwa [uIcc_of_le hcx.le])
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - c)
      (by linarith : -1 < μ - 1)).comp_sub_left x
    simpa using this.symm

/-- If `g` is locally integrable on `[0, ∞)` and continuous on `(0, ∞)`, then the integral
defining `I^μ g(x)`, `μ > 0`, `x > 0`, converges absolutely. -/
theorem intervalIntegrable_rpow_sub_smul_of_continuousOn {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x)
    {g : ℝ → E} (hg : LocallyIntegrableOn g (Ici 0)) (hgc : ContinuousOn g (Ioi 0)) :
    IntervalIntegrable (fun t ↦ (x - t) ^ (μ - 1) • g t) volume 0 x :=
  intervalIntegrable_rpow_sub_smul hμ (half_pos hx) (by linarith)
    ((hg.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self)
    (hgc.mono fun _ ht ↦ (half_pos hx).trans_le ht.1)

end Kernel

end TauCeti
