/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Integrability of real powers: `Lᵖ` near the origin, shifted powers, `|x| ^ p` and `|sin x| ^ p`

For `0 < c`, on `(0, c)`, the power `t ↦ t ^ s` is in `Lᵖ` for a finite exponent `p` exactly when
`-1 < s p` (`TauCeti.memLp_rpow_restrict_Ioo_iff`, and `TauCeti.memLp_rpow_restrict_Icc_iff` for
`[0, c]`), the `Lᵖ` form of Mathlib's `intervalIntegral.integrableOn_Ioo_rpow_iff`; so
`t ↦ t ^ (-a)` is in `Lᵖ` when `a p < 1`
(`TauCeti.memLp_rpow_neg_restrict_Ioo`). For `a = 1 / 2` this shows that the derivative
`(2 √t)⁻¹` of `t ↦ √t` is in `Lᵖ(0, c)` for `p < 2`. With `p = 2` and `c = 1`, the criterion
shows that `t ↦ t ^ r` is in `L²(0, 1)` when `-1/2 < r` (`TauCeti.memLp_two_rpow_restrict_Ioo`).
More generally, the `i`-th derivative of
`t ↦ t ^ s` is `s (s - 1) ⋯ (s - i + 1) t ^ (s - i)`, so it is in `Lᵖ(0, c)` exactly when this
coefficient vanishes or `-1 < (s - i) p`
(`TauCeti.memLp_iteratedFDeriv_rpow_const_restrict_Ioo_iff`). Translating `(0, b - a)` to
`(a, b)` also gives the shifted integrability criterion
`TauCeti.integrableOn_Ioo_sub_rpow_iff`: for `a < b`, `t ↦ (t - a) ^ s` is integrable on `(a, b)`
if and only if `-1 < s`. On an upper ray `(a, ∞)`,
`a > 0`, a power `t ^ p` with `p < -1` stays integrable after multiplication by the fractional part
`{t} ∈ [0, 1)` (`TauCeti.integrableOn_rpow_mul_fract`).

At the origin, comparison with a divergent power detects nonintegrability
(`TauCeti.not_integrableOn_Ioo_of_rpow_le_mul`). In particular, the inverse natural power
`t ↦ t⁻¹ ^ k` has infinite integral over `(0, c)` for `1 ≤ k` and `0 < c`
(`TauCeti.lintegral_Ioo_inv_pow_eq_top`, and `TauCeti.lintegral_Ioo_inv_enorm_pow_eq_top` for the
extended norm `t ↦ ‖t‖ₑ⁻¹ ^ k`). On the ray `(c, ∞)`, the reciprocal `(t ^ k)⁻¹`
is integrable exactly when `2 ≤ k` and `0 < c` (`TauCeti.integrableOn_Ioi_inv_pow_iff`,
with `TauCeti.integrableOn_Ioi_inv_sq_iff` for squares). Both results use the identity
`Real.rpow_neg_natCast_eq_inv_pow`, valid without a sign condition on the base.

No power is integrable on the whole half-line `(0, ∞)`, but for `b < 1 < a` and `A, B ≥ 0` the
minimum of `A z ^ (-a)` and `B z ^ (-b)` is (`TauCeti.integrableOn_Ioi_min_rpow`). Such a minimum is
a common dominating function on `(0, ∞)`.

On bounded intervals, the even power `x ↦ |x| ^ p` is interval integrable for every `p > -1`
(`TauCeti.intervalIntegrable_abs_rpow`), the two-sided form of Mathlib's
`intervalIntegral.intervalIntegrable_rpow'`, and so are its translates `x ↦ |x + h| ^ p`
(`TauCeti.intervalIntegrable_abs_add_rpow`) and the difference `| |x + h| ^ p - |x| ^ p |`
(`TauCeti.intervalIntegrable_abs_abs_add_rpow_sub`). So is `x ↦ |sin x| ^ p`
(`TauCeti.intervalIntegrable_abs_sin_rpow`), whose singularities at the zeros `kπ` of the sine
are of this type by Jordan's inequality. For `p ≤ 0`, the latter dominates, up to a constant
factor, the powers `|z - w| ^ p` of the distance from a point `z` running along a circle about `c`
to a fixed point `w` (`TauCeti.norm_circleMap_sub_rpow_le`).

On the whole real line, `TauCeti.exists_integrable_bound_of_central_of_rpow` combines a bound
on a central interval with a power bound on both tails into an integrable multiple of
`(1 + |t|) ^ p`, for `p < -1`.
-/

public section

open MeasureTheory Set
open scoped Real

/-- On an interval with positive endpoints, interval integrability of `x ^ β • f x`
implies interval integrability of `f`. -/
theorem IntervalIntegrable.of_rpow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ} {a b β : ℝ} {f : ℝ → E}
    (hf : IntervalIntegrable (fun x ↦ x ^ β • f x) μ a b) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable f μ a b := by
  refine (hf.continuousOn_smul
    (TauCeti.continuousOn_rpow_const (p := -β) (.inl (notMem_uIcc_of_lt ha hb)))).congr
    fun x hx ↦ ?_
  have hx0 : 0 < x := (lt_min ha hb).trans_le (uIoc_subset_uIcc hx).1
  rw [Real.rpow_neg hx0.le, inv_smul_smul₀ (Real.rpow_pos_of_pos hx0 β).ne']

namespace TauCeti

/-- On `(0, c)`, the power `t ↦ t ^ s` is in `Lᵖ` for a finite exponent `p` if and only if
`-1 < s p`. For `p = 0` both sides hold. -/
theorem memLp_rpow_restrict_Ioo_iff {s c : ℝ} {p : ENNReal} (hc : 0 < c) (hp : p ≠ ⊤) :
    MemLp (fun t : ℝ => t ^ s) p (volume.restrict (Ioo 0 c)) ↔ -1 < s * p.toReal := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ s) (volume.restrict (Ioo 0 c)) :=
    (by fun_prop : Measurable fun t : ℝ => t ^ s).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [ENNReal.toReal_zero, mul_zero, neg_lt_zero, zero_lt_one, iff_true]
    refine memLp_zero_iff.2 ⟨hmeas, (measure_mono (subset_univ _)).trans_lt ?_⟩
    simp
  rw [← integrable_norm_rpow_iff hmeas hp0 hp, ← intervalIntegral.integrableOn_Ioo_rpow_iff hc]
  refine integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioo
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le]

/-- For `0 < c`, the power `t ↦ t ^ s` is in `Lᵖ[0, c]` for finite `p` if and only if
`-1 < s p`. For `p = 0` both sides hold. -/
theorem memLp_rpow_restrict_Icc_iff {s c : ℝ} {p : ENNReal} (hc : 0 < c) (hp : p ≠ ⊤) :
    MemLp (fun t : ℝ => t ^ s) p (volume.restrict (Icc 0 c)) ↔ -1 < s * p.toReal := by
  rw [← restrict_Ioo_eq_restrict_Icc, memLp_rpow_restrict_Ioo_iff hc hp]

/-- On `(0, b)`, the `i`-th derivative `s (s - 1) ⋯ (s - i + 1) x ^ (s - i)` of `x ^ s` lies in
`Lᵖ` for a finite exponent `p` exactly when its coefficient vanishes or `-1 < (s - i) p`. -/
theorem memLp_iteratedFDeriv_rpow_const_restrict_Ioo_iff {s b : ℝ} {p : ENNReal} (hb : 0 < b)
    (hp : p ≠ ⊤) (i : ℕ) :
    MemLp (iteratedFDeriv ℝ i fun x : ℝ => x ^ s) p (volume.restrict (Ioo 0 b)) ↔
      (descPochhammer ℝ i).eval s = 0 ∨ -1 < (s - i) * p.toReal := by
  set c := (descPochhammer ℝ i).eval s
  have hsmooth : ContDiffOn ℝ i (fun x : ℝ => x ^ s) (Ioo 0 b) := fun x hx =>
    (Real.contDiffAt_rpow_const_of_ne hx.1.ne').contDiffWithinAt
  -- The `i`-th derivative has the norm of `c x ^ (s - i)` (`Real.iter_deriv_rpow_const`).
  rw [memLp_congr_norm (g := fun x : ℝ => c * x ^ (s - i))
    ((ContinuousOn.continuousOn_iteratedFDeriv hsmooth isOpen_Ioo le_rfl).aestronglyMeasurable
      measurableSet_Ioo)
    ((by fun_prop : Measurable fun x : ℝ => c * x ^ (s - i)).aestronglyMeasurable)
    (.of_forall fun x => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_rpow_const])]
  rcases eq_or_ne c 0 with hc | hc
  · simp [hc]
  · rw [← memLp_rpow_restrict_Ioo_iff hb hp]
    simp only [hc, false_or]
    exact ⟨fun h => by simpa [hc] using h.const_mul c⁻¹, fun h => h.const_mul c⟩

/-- On `(0, c)`, the power `t ↦ t ^ (-a)` is in `Lᵖ` for every finite exponent `p` with
`a p < 1`. -/
theorem memLp_rpow_neg_restrict_Ioo {a c : ℝ} {p : ENNReal} (hc : 0 < c) (hp : p ≠ ⊤)
    (hap : a * p.toReal < 1) : MemLp (fun t : ℝ => t ^ (-a)) p (volume.restrict (Ioo 0 c)) :=
  (memLp_rpow_restrict_Ioo_iff hc hp).2 (by linarith [neg_mul a p.toReal])

/-- For `r > -1/2` the power `x ↦ x ^ r` is in `L²(0, 1)`. -/
theorem memLp_two_rpow_restrict_Ioo {r : ℝ} (hr : -1 / 2 < r) :
    MemLp (fun x : ℝ ↦ x ^ r) 2 (volume.restrict (Ioo 0 1)) :=
  (memLp_rpow_restrict_Ioo_iff zero_lt_one ENNReal.ofNat_ne_top).2
    (by rw [ENNReal.toReal_ofNat]; linarith)

/-- On `(a, b)` with `a < b`, the shifted power `t ↦ (t - a) ^ s` is integrable if and only if
`-1 < s`. -/
theorem integrableOn_Ioo_sub_rpow_iff {a b s : ℝ} (hab : a < b) :
    IntegrableOn (fun t : ℝ ↦ (t - a) ^ s) (Ioo a b) ↔ -1 < s := by
  have heq : (fun x : ℝ ↦ x + a) '' Ioo 0 (b - a) = Ioo a b := by
    rw [image_add_const_Ioo, zero_add, sub_add_cancel]
  rw [← heq, (measurePreserving_add_right volume a).integrableOn_image
    (measurableEmbedding_addRight a)]
  simpa [Function.comp_def, add_sub_cancel_right] using
    intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hab)

/-- A function cannot be integrable on `(0, δ)` if a constant multiple dominates `x ^ a`
almost everywhere there for some `a ≤ -1`. No sign condition on `C` is needed. -/
theorem not_integrableOn_Ioo_of_rpow_le_mul {f : ℝ → ℝ} {a δ C : ℝ}
    (ha : a ≤ -1) (hδ : 0 < δ)
    (h : ∀ᵐ x ∂volume.restrict (Ioo 0 δ), x ^ a ≤ C * f x) : ¬ IntegrableOn f (Ioo 0 δ) := by
  intro hf
  apply ha.not_gt
  apply (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp
  refine (hf.const_mul C).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h] with x hx hle
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]

/-- The inverse power `x ↦ (x ^ n)⁻¹` is integrable on `(c, ∞)` if and only if `2 ≤ n` and
`0 < c`. -/
theorem integrableOn_Ioi_inv_pow_iff {n : ℕ} {c : ℝ} :
    IntegrableOn (fun x : ℝ ↦ (x ^ n)⁻¹) (Ioi c) ↔ 2 ≤ n ∧ 0 < c := by
  rw [← funext fun x ↦ Real.rpow_neg_natCast_eq_inv_pow x n]
  by_cases hc : 0 < c
  · rw [integrableOn_Ioi_rpow_iff hc, and_iff_left hc, neg_lt_neg_iff]
    norm_cast
  · simp only [hc, and_false, iff_false]
    exact fun h ↦ not_integrableOn_Ioi_rpow _ (h.mono_set (Ioi_subset_Ioi (le_of_not_gt hc)))

/-- The function `x ↦ (x ^ 2)⁻¹` is integrable on `(c, ∞)` if and only if `0 < c`: the case
`n = 2` of `TauCeti.integrableOn_Ioi_inv_pow_iff`. -/
theorem integrableOn_Ioi_inv_sq_iff {c : ℝ} :
    IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi c) ↔ 0 < c := by
  simpa using integrableOn_Ioi_inv_pow_iff (n := 2) (c := c)

/-- For `b < 1 < a` and `A, B ≥ 0`, the smaller of `A z ^ (-a)` and `B z ^ (-b)` is integrable on
`(0, ∞)`: the second power is integrable at the origin and the first at infinity. -/
theorem integrableOn_Ioi_min_rpow {a b A B : ℝ} (hb : b < 1) (ha : 1 < a) (hA : 0 ≤ A)
    (hB : 0 ≤ B) : IntegrableOn (fun z : ℝ ↦ min (A * z ^ (-a)) (B * z ^ (-b))) (Ioi 0) := by
  have hm : Measurable fun z : ℝ ↦ min (A * z ^ (-a)) (B * z ^ (-b)) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hint : IntegrableOn (fun z : ℝ ↦ B * z ^ (-b)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul B
    refine hint.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have := hz.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact min_le_right _ _
  · have hint : IntegrableOn (fun z : ℝ ↦ A * z ^ (-a)) (Ioi 1) :=
      ((integrableOn_Ioi_rpow_iff one_pos).2 (by linarith)).const_mul A
    refine hint.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 1 < z)
    have : 0 < z := one_pos.trans hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact min_le_left _ _

/-- On `(0, c)` with `0 < c`, the inverse power `t ↦ t⁻¹ ^ k` has infinite integral for `1 ≤ k`. -/
theorem lintegral_Ioo_inv_pow_eq_top {k : ℕ} {c : ℝ} (hk : 1 ≤ k) (hc : 0 < c) :
    ∫⁻ t in Ioo 0 c, ENNReal.ofReal (t⁻¹ ^ k) = ⊤ := by
  by_contra h
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 c)] fun t : ℝ ↦ t⁻¹ ^ k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact pow_nonneg (inv_nonneg.2 ht.1.le) k
  have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹ ^ k) (Ioo 0 c) :=
    ⟨(measurable_inv.pow_const k).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).2 (lt_top_iff_ne_top.2 h)⟩
  have hk' : -(k : ℝ) ≤ -1 := neg_le_neg (by exact_mod_cast hk)
  refine not_integrableOn_Ioo_of_rpow_le_mul (C := 1) hk' hc ?_ hint
  filter_upwards with t
  rw [Real.rpow_neg_natCast_eq_inv_pow, one_mul, inv_pow]

/-- For `0 < a`, the weight `(a ^ k)⁻¹` in `[0, ∞]` is the power `‖a‖ₑ⁻¹ ^ k` of the inverse
extended norm. -/
theorem ofReal_inv_pow_mul_eq_inv_enorm_pow_mul {a : ℝ} (ha : 0 < a) (k : ℕ) (b : ℝ) :
    ENNReal.ofReal ((a ^ k)⁻¹ * b) = ‖a‖ₑ⁻¹ ^ k * ENNReal.ofReal b := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow ha.le, ENNReal.inv_pow, Real.eNorm_eq_ofReal ha.le]

/-- On `(0, c)` with `0 < c`, the power `t ↦ ‖t‖ₑ⁻¹ ^ k` of the inverse extended norm has infinite
integral for `1 ≤ k`. -/
theorem lintegral_Ioo_inv_enorm_pow_eq_top {k : ℕ} {c : ℝ} (hk : 1 ≤ k) (hc : 0 < c) :
    ∫⁻ t in Ioo 0 c, ‖t‖ₑ⁻¹ ^ k = ⊤ := by
  rw [← lintegral_Ioo_inv_pow_eq_top hk hc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  simpa using (ofReal_inv_pow_mul_eq_inv_enorm_pow_mul ht.1 k 1).symm

/-- The fractional part `{t} ∈ [0, 1)` weighted by `t^p` is integrable on `(a, ∞)` for `a > 0`
and `p < -1`. -/
theorem integrableOn_rpow_mul_fract {p a : ℝ} (hp : p < -1) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Int.fract t) (Ioi a) :=
  (integrableOn_Ioi_rpow_of_lt hp ha).mul_bdd measurable_fract.aestronglyMeasurable
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le)

/-- For `p > -1`, the power `x ↦ |x| ^ p` is interval integrable on every bounded interval. -/
theorem intervalIntegrable_abs_rpow {p : ℝ} (hp : -1 < p) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ p) volume a b := by
  -- On `[0, c]` the function is `x ↦ x ^ p` away from `0`; it is even, so `[c, 0]` follows.
  have hpos (c : ℝ) (hc : 0 ≤ c) : IntervalIntegrable (fun x : ℝ ↦ |x| ^ p) volume 0 c :=
    (intervalIntegral.intervalIntegrable_rpow' hp).congr fun x hx ↦ by
      rw [uIoc_of_le hc] at hx
      simp only [abs_of_pos hx.1]
  have h (c : ℝ) : IntervalIntegrable (fun x : ℝ ↦ |x| ^ p) volume 0 c := by
    rcases le_total 0 c with hc | hc
    · exact hpos c hc
    · rw [IntervalIntegrable.iff_comp_neg]
      simpa only [abs_neg, neg_zero] using hpos (-c) (neg_nonneg.2 hc)
  exact (h a).symm.trans (h b)

/-- For `p > -1`, the translate `x ↦ |x + h| ^ p` of `|x| ^ p` is interval integrable on every
bounded interval. -/
theorem intervalIntegrable_abs_add_rpow {p : ℝ} (hp : -1 < p) (h a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x + h| ^ p) volume a b := by
  simpa using (intervalIntegrable_abs_rpow hp (a + h) (b + h)).comp_add_right h

/-- For `p > -1`, the difference `x ↦ | |x + h| ^ p - |x| ^ p |` between `|x| ^ p` and its
translate by `h` is interval integrable on every bounded interval. -/
theorem intervalIntegrable_abs_abs_add_rpow_sub {p : ℝ} (hp : -1 < p) (h a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |(|x + h| ^ p - |x| ^ p)|) volume a b :=
  ((intervalIntegrable_abs_add_rpow hp h a b).sub (intervalIntegrable_abs_rpow hp a b)).abs

/-- For `p > -1`, the power `x ↦ |sin x| ^ p` is interval integrable on every bounded interval,
although it is unbounded near the zeros of the sine when `p < 0`. -/
theorem intervalIntegrable_abs_sin_rpow {p : ℝ} (hp : -1 < p) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |Real.sin x| ^ p) volume a b := by
  rcases le_or_gt 0 p with hp0 | hp0
  · exact (Real.continuous_sin.abs.rpow_const fun _ ↦ Or.inr hp0).intervalIntegrable a b
  -- The function has period `π`; on `[-π/2, π/2]` Jordan's inequality `|sin x| ≥ 2|x|/π`
  -- dominates it by a multiple of `|x| ^ p`.
  have hper : Function.Periodic (fun x : ℝ ↦ |Real.sin x| ^ p) π := fun x ↦ by
    simp only [Real.sin_add_pi, abs_neg]
  refine hper.intervalIntegrable Real.pi_ne_zero (t := -(π / 2)) ?_ a b
  have hle : -(π / 2) ≤ -(π / 2) + π := by linarith [Real.pi_pos]
  refine (((intervalIntegrable_abs_rpow hp _ _).const_mul ((2 / π) ^ p))).mono_fun'
    ((by fun_prop : Measurable fun x : ℝ ↦ |Real.sin x| ^ p).aestronglyMeasurable) ?_
  rw [uIoc_of_le hle]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne volume 0)] with x hx hx0
  have hxπ : |x| ≤ π / 2 := abs_le.2 ⟨hx.1.le, by linarith [hx.2]⟩
  have hpos : 0 < 2 / π * |x| := by positivity
  rw [Real.norm_of_nonneg (by positivity), ← Real.mul_rpow (by positivity) (abs_nonneg x)]
  exact Real.rpow_le_rpow_of_nonpos hpos (Real.mul_abs_le_abs_sin hxπ) hp0.le

/-- The weight `(k ^ ν + 1) ^ 2 k` is integrable at `0` for `ν > -1`. -/
theorem integrableOn_Ioc_rpow_add_one_sq_mul {ν : ℝ} (hν : -1 < ν) (K : ℝ) :
    IntegrableOn (fun k : ℝ ↦ (k ^ ν + 1) ^ 2 * k) (Ioc 0 K) := by
  rcases le_or_gt K 0 with hK | hK
  · simp [Ioc_eq_empty_of_le hK]
  have h (s : ℝ) (hs : -1 < s) : IntegrableOn (fun k : ℝ ↦ k ^ s) (Ioc 0 K) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le).1
      (intervalIntegral.intervalIntegrable_rpow' hs)
  refine IntegrableOn.congr_fun (((h (2 * ν + 1) (by linarith)).add
    ((h (ν + 1) (by linarith)).const_mul 2)).add (h 1 (by norm_num))) (fun k hk ↦ ?_)
    measurableSet_Ioc
  simp only [Pi.add_apply]
  rw [Real.rpow_add hk.1, Real.rpow_add hk.1, Real.rpow_one, two_mul ν, Real.rpow_add hk.1]
  ring
 
/-- If a value is bounded by `K` on `[-T, T]` and by `C |t| ^ p` outside it, with
`0 < T` and `p < -1`, then it is bounded by an integrable multiple of `(1 + |t|) ^ p`. -/
theorem exists_integrable_bound_of_central_of_rpow {T p : ℝ} (K C : ℝ) (hT : 0 < T)
    (hp : p < -1) :
    ∃ M : ℝ, Integrable (fun t : ℝ ↦ M * (1 + |t|) ^ p) ∧
      ∀ y t : ℝ, (|t| ≤ T → y ≤ K) → (T < |t| → y ≤ C * |t| ^ p) →
        y ≤ M * (1 + |t|) ^ p := by
  let A := max K 0 * (1 + T) ^ (-p)
  let D := 1 + T⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  let B := max C 0 * D ^ (-p)
  have hA : 0 ≤ A := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
  have hB : 0 ≤ B := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hD.le _)
  have hint : Integrable (fun t : ℝ ↦ (1 + |t|) ^ p) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := -p) (by
      rw [Module.finrank_self]
      norm_num
      linarith)
    simpa only [neg_neg, Real.norm_eq_abs] using h
  refine ⟨A + B, hint.const_mul _, ?_⟩
  intro y t hK hC
  have ht0 : 0 < 1 + |t| := by positivity
  have hw : 0 ≤ (1 + |t|) ^ p := Real.rpow_nonneg ht0.le _
  by_cases ht : |t| ≤ T
  · have hT0 : 0 < 1 + T := by linarith
    have hdec : (1 + T) ^ p ≤ (1 + |t|) ^ p :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
    have heq : A * (1 + T) ^ p = max K 0 := by
      dsimp [A]
      rw [mul_assoc, ← Real.rpow_add hT0, neg_add_cancel, Real.rpow_zero, mul_one]
    have h1 := mul_le_mul_of_nonneg_left hdec hA
    have h2 := mul_nonneg hB hw
    have h3 := (hK ht).trans (le_max_left K 0)
    nlinarith
  · have ht' : T < |t| := lt_of_not_ge ht
    have hbase : (1 + |t|) / D ≤ |t| := by
      apply (div_le_iff₀ hD).mpr
      have hrat : 1 ≤ |t| / T := (le_div_iff₀ hT).mpr (by simpa using ht'.le)
      dsimp [D]
      rw [mul_add, mul_one, ← div_eq_mul_inv]
      linarith only [hrat]
    have hpow : |t| ^ p ≤ (1 + |t|) ^ p * D ^ (-p) := by
      have h := Real.rpow_le_rpow_of_nonpos (div_pos ht0 hD) hbase (by linarith : p ≤ 0)
      rwa [Real.div_rpow ht0.le hD.le, div_eq_mul_inv, ← Real.rpow_neg hD.le] at h
    have h1 : C * |t| ^ p ≤ max C 0 * |t| ^ p :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
    have h2 := mul_le_mul_of_nonneg_left hpow (le_max_right C 0)
    have h3 : max C 0 * ((1 + |t|) ^ p * D ^ (-p)) = B * (1 + |t|) ^ p := by
      dsimp [B]; ring
    rw [h3] at h2
    have h4 := mul_nonneg hA hw
    have h5 := hC ht'
    nlinarith

end TauCeti
