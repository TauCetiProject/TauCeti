/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
-- Proof-only: convexity of powers of a nonnegative convex function.
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Log-concave functions

A function `f : E → ℝ≥0∞` on a real vector space is *log-concave* if
`f x ^ a * f y ^ b ≤ f (a • x + b • y)` whenever `0 ≤ a`, `0 ≤ b` and `a + b = 1`. For a
positive real-valued function this says exactly that its logarithm is concave
(`TauCeti.logConcave_ofReal_exp_iff`), while the value `0` allowed by `ℝ≥0∞` makes the indicator
of a convex set log-concave.

Taking values in `ℝ≥0∞` is what makes the notion stable under integration: the marginal
`x ↦ ∫⁻ y, f (x, y) ∂ν` of a log-concave function is log-concave whenever `ν` satisfies the
Prékopa–Leindler inequality, with no finiteness hypothesis on the integrals
(`TauCeti.LogConcave.lintegral_prod_right`, in
`TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic`). Marginals of this kind are the measures of
the slices of a convex body, and are the objects of Vaaler's cube-slicing theorem.

## Main definitions

* `TauCeti.LogConcave f`: the function `f : E → ℝ≥0∞` is log-concave.

## Main results

* `TauCeti.logConcave_ofReal_exp_iff`: `x ↦ exp (g x)` is log-concave if and only if `g` is
  concave.
* `TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm`: the Gaussian `x ↦ exp (-c ‖x‖ ^ 2)` is
  log-concave.
* `TauCeti.logConcave_indicator_iff`: the indicator of a set at a nonzero value is log-concave if
  and only if the set is convex.
* `TauCeti.LogConcave.convex_support`, `TauCeti.LogConcave.convex_ge`,
  `TauCeti.LogConcave.convex_gt`: the support and the superlevel sets of a log-concave function
  are convex.
* `TauCeti.LogConcave.mul`, `TauCeti.LogConcave.comp_affineMap`: products and affine
  substitutions (in particular linear maps and translations) preserve log-concavity.
* `TauCeti.LogConcave.concaveOn_log_toReal`: the logarithm of a log-concave function is concave
  where the function is positive and finite.
* `TauCeti.LogConcave.eq_top_of_mem_interior_support`: a log-concave function which takes the
  value `∞` is infinite on the interior of its support.
* `TauCeti.LogConcave.apply_le_apply_zero`: an even log-concave function is largest at the
  origin.
* `TauCeti.LogConcave.mul_le_mul_add_sub`: on `ℝ`, `f s * f t ≤ f u * f (s + t - u)` for
  `s ≤ u ≤ t`; equivalently, `(x, y) ↦ f (x - y)` is totally positive of order two.
* `TauCeti.LogConcave.measurable`: a log-concave function on `ℝ` is measurable, since its strict
  superlevel sets are intervals.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Definition C.3.1 and Remark C.3.2.

The definition and the convexity statements are adapted from the Apache-2.0 formalization of
Vaaler's theorem in `rwst/Subspace-Theorems` (file `ArithmeticHeights/LogConcave.lean`), by
Ralf Stephan.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A function `f : E → ℝ≥0∞` on a real vector space is **log-concave** if
`f x ^ a * f y ^ b ≤ f (a • x + b • y)` for all `x`, `y` and all weights `0 ≤ a`, `0 ≤ b` with
`a + b = 1`. For positive real-valued `f` this says that `Real.log ∘ f` is concave. -/
def LogConcave (f : E → ℝ≥0∞) : Prop :=
  ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 → f x ^ a * f y ^ b ≤ f (a • x + b • y)

theorem logConcave_def {f : E → ℝ≥0∞} :
    LogConcave f ↔ ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f x ^ a * f y ^ b ≤ f (a • x + b • y) :=
  Iff.rfl

namespace LogConcave

variable {f g : E → ℝ≥0∞}

/-- The defining inequality of a log-concave function. -/
theorem rpow_mul_rpow_le (hf : LogConcave f) {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : f x ^ a * f y ^ b ≤ f (a • x + b • y) :=
  hf ha hb hab

/-- The minimum of two values of a log-concave function is at most its value at any convex
combination of the two points. -/
theorem ge_on_segment' (hf : LogConcave f) {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : min (f x) (f y) ≤ f (a • x + b • y) := by
  calc min (f x) (f y) = min (f x) (f y) ^ a * min (f x) (f y) ^ b := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]
    _ ≤ f x ^ a * f y ^ b := by gcongr <;> simp
    _ ≤ f (a • x + b • y) := hf ha hb hab

/-- **Every superlevel set of a log-concave function is convex.** -/
theorem convex_ge (hf : LogConcave f) (r : ℝ≥0∞) : Convex ℝ {x | r ≤ f x} :=
  fun _ hx _ hy _ _ ha hb hab ↦ (le_min hx hy).trans (hf.ge_on_segment' ha hb hab)

/-- **Every strict superlevel set of a log-concave function is convex.** -/
theorem convex_gt (hf : LogConcave f) (r : ℝ≥0∞) : Convex ℝ {x | r < f x} :=
  fun _ hx _ hy _ _ ha hb hab ↦ (lt_min hx hy).trans_le (hf.ge_on_segment' ha hb hab)

/-- **The support of a log-concave function is convex** (Bombieri–Gubler, Remark C.3.2). -/
theorem convex_support (hf : LogConcave f) : Convex ℝ (Function.support f) := by
  simpa only [Function.support, pos_iff_ne_zero] using hf.convex_gt 0

/-- A product of log-concave functions is log-concave. -/
protected theorem mul (hf : LogConcave f) (hg : LogConcave g) : LogConcave (f * g) := by
  intro x y a b ha hb hab
  simp only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb]
  rw [mul_mul_mul_comm]
  exact mul_le_mul' (hf ha hb hab) (hg ha hb hab)

/-- Composing a log-concave function with an affine map gives a log-concave function. This
covers linear substitutions (`LinearMap.toAffineMap`) and translations. -/
theorem comp_affineMap {G H : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]
    {f : G → ℝ≥0∞} (hf : LogConcave f) (L : H →ᵃ[ℝ] G) : LogConcave (f ∘ L) := by
  intro x y a b ha hb hab
  simpa only [Function.comp_apply, Convex.combo_affine_apply hab] using
    hf (x := L x) (y := L y) ha hb hab

/-- **An even log-concave function is largest at the origin.** Applied to the measures of the
parallel slices of a symmetric convex body, this says that the central slice is the largest. -/
theorem apply_le_apply_zero {G : Type*} [AddCommGroup G] [Module ℝ G] {f : G → ℝ≥0∞}
    (hf : LogConcave f) (hfe : f.Even) (x : G) : f x ≤ f 0 := by
  have h := hf.ge_on_segment' (x := x) (y := -x) (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  rwa [hfe x, min_self, show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • -x = 0 by module] at h

/-- The logarithm of a log-concave function is concave on a convex set where the function is
positive and finite. -/
theorem concaveOn_log_toReal (hf : LogConcave f) {s : Set E} (hs : Convex ℝ s)
    (h0 : ∀ x ∈ s, f x ≠ 0) (htop : ∀ x ∈ s, f x ≠ ∞) :
    ConcaveOn ℝ s fun x ↦ Real.log (f x).toReal := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hpos {t : E} (ht : t ∈ s) : 0 < (f t).toReal := ENNReal.toReal_pos (h0 t ht) (htop t ht)
  have h := ENNReal.toReal_mono (htop _ (hs hx hy ha hb hab)) (hf.rpow_mul_rpow_le ha hb hab)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h
  simp only [smul_eq_mul]
  rw [← Real.log_rpow (hpos hx), ← Real.log_rpow (hpos hy),
    ← Real.log_mul (Real.rpow_pos_of_pos (hpos hx) _).ne' (Real.rpow_pos_of_pos (hpos hy) _).ne']
  exact Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos (hpos hx) _) (Real.rpow_pos_of_pos (hpos hy) _)) h

/-- A log-concave function which is infinite at some point is infinite on the whole interior of its
support. -/
theorem eq_top_of_mem_interior_support {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [ContinuousAdd G] [ContinuousSMul ℝ G] {f : G → ℝ≥0∞}
    (hf : LogConcave f) {x y : G} (hx : f x = ∞) (hy : y ∈ interior (Function.support f)) :
    f y = ∞ := by
  -- Move slightly from `y` away from `x`, staying in the support.
  have hlim : Tendsto (fun s : ℝ ↦ y + s • (y - x)) (𝓝[>] 0) (𝓝 y) :=
    (Continuous.tendsto' (by fun_prop) 0 y (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨s, hsupp, (hs : 0 < s)⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hy)).and
    self_mem_nhdsWithin).exists
  have h := hf.rpow_mul_rpow_le (x := x) (y := y + s • (y - x)) (a := s / (1 + s))
    (b := 1 / (1 + s)) (by positivity) (by positivity) (by field_simp; ring)
  have heq : (s / (1 + s)) • x + (1 / (1 + s)) • (y + s • (y - x)) = y := by
    match_scalars
    · field_simp
      ring
    · field_simp
  rw [heq, hx, ENNReal.top_rpow_of_pos (by positivity), ENNReal.top_mul] at h
  · exact top_le_iff.1 h
  · simp only [ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and]
    exact ⟨fun h0 ↦ absurd h0 hsupp, fun _ ↦ by simpa using by positivity⟩

end LogConcave

/-- A constant function is log-concave. -/
theorem logConcave_const (c : ℝ≥0∞) : LogConcave fun _ : E ↦ c := fun _ _ _ _ ha hb hab ↦ by
  rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]

/-- The indicator of a convex set is log-concave, at any value. -/
theorem _root_.Convex.logConcave_indicator {s : Set E} (hs : Convex ℝ s) (c : ℝ≥0∞) :
    LogConcave (s.indicator fun _ ↦ c) := by
  intro x y a b ha hb hab
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem (hs hx hy ha hb hab),
        ← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]
    · rcases hb.eq_or_lt with rfl | hb
      · simp_all
      · simp [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hb]
  · rcases ha.eq_or_lt with rfl | ha
    · simp_all
    · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ha]

/-- The indicator of a set at a nonzero value is log-concave if and only if the set is convex. -/
theorem logConcave_indicator_iff {s : Set E} {c : ℝ≥0∞} (hc : c ≠ 0) :
    LogConcave (s.indicator fun _ ↦ c) ↔ Convex ℝ s :=
  ⟨fun h ↦ by simpa [Function.support_const hc] using h.convex_support,
    fun hs ↦ hs.logConcave_indicator c⟩

/-- A function `x ↦ exp (g x)` is log-concave if and only if `g` is concave. -/
theorem logConcave_ofReal_exp_iff {g : E → ℝ} :
    LogConcave (fun x ↦ ENNReal.ofReal (Real.exp (g x))) ↔ ConcaveOn ℝ univ g := by
  -- Turns each weighted product of exponentials into a single exponential.
  have key (t a : ℝ) : ENNReal.ofReal (Real.exp t) ^ a = ENNReal.ofReal (Real.exp (a * t)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos t), ← Real.exp_mul, mul_comm]
  simp only [logConcave_def, ConcaveOn, key, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp,
    smul_eq_mul, convex_univ, mem_univ, true_and, forall_const]

/-- The Gaussian `x ↦ exp (-c ‖x‖ ^ 2)` on a real normed space is log-concave for `0 ≤ c`. -/
theorem logConcave_ofReal_exp_neg_mul_sq_norm {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] {c : ℝ} (hc : 0 ≤ c) :
    LogConcave fun x : G ↦ ENNReal.ofReal (Real.exp (-c * ‖x‖ ^ 2)) := by
  refine logConcave_ofReal_exp_iff.2 ?_
  have h := ((convexOn_norm (convex_univ (𝕜 := ℝ) (E := G))).pow
    (fun x _ ↦ norm_nonneg x) 2).neg.smul hc
  convert h using 2 with x
  simp [neg_mul, smul_eq_mul]

namespace LogConcave

variable {f : ℝ → ℝ≥0∞}

/-- **Total positivity of order two.** For a log-concave `f` on `ℝ` and `s ≤ u ≤ t`, the pair
`(u, s + t - u)`, which has the same sum as `(s, t)` and lies between its entries, has the larger
product: `f s * f t ≤ f u * f (s + t - u)`. Equivalently, `(x, y) ↦ f (x - y)` is totally
positive of order two. -/
theorem mul_le_mul_add_sub (hf : LogConcave f) {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) :
    f s * f t ≤ f u * f (s + t - u) := by
  rcases (hsu.trans hut).eq_or_lt with rfl | hst
  · obtain rfl : u = s := le_antisymm hut hsu
    simp
  -- `u = a s + b t` and `s + t - u = b s + a t` with `a = (t - u) / (t - s)`, `b = 1 - a`.
  have hts : 0 < t - s := sub_pos.2 hst
  set a := (t - u) / (t - s)
  set b := (u - s) / (t - s)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hut) hts.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 hsu) hts.le
  have hab : a + b = 1 := by
    simp only [a, b]
    field_simp
    ring
  have h₁ : a • s + b • t = u := by
    simp only [a, b, smul_eq_mul]
    field_simp
    ring
  have h₂ : b • s + a • t = s + t - u := by
    simp only [a, b, smul_eq_mul]
    field_simp
    ring
  calc f s * f t = (f s ^ a * f t ^ b) * (f s ^ b * f t ^ a) := by
        rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ ha hb, mul_comm (f t ^ b),
          ← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one, ENNReal.rpow_one]
    _ ≤ f u * f (s + t - u) := by
        gcongr
        · exact h₁ ▸ hf ha hb hab
        · exact h₂ ▸ hf hb ha (by rw [add_comm, hab])

/-- A log-concave function on `ℝ` is measurable: its strict superlevel sets are convex, hence
intervals. -/
theorem measurable (hf : LogConcave f) : Measurable f :=
  measurable_of_Ioi fun r ↦ (convex_iff_ordConnected.1 (hf.convex_gt r)).measurableSet

end LogConcave

end TauCeti
