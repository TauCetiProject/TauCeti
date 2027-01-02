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
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
-- Proof-only: continuity of concave functions, convexity of powers and upgrading midpoint
-- convexity via boundedness.
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Quasiconvex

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
* `TauCeti.LogConcave.mul`, `TauCeti.LogConcave.finsetProd`,
  `TauCeti.LogConcave.comp_affineMap`: products and affine substitutions (in particular linear
  maps and translations) preserve log-concavity.
* `TauCeti.LogConcave.apply_smul_le_apply_smul`: an even log-concave function decreases along rays
  from the origin.
* `TauCeti.LogConcave.concaveOn_log_toReal`: the logarithm of a log-concave function is concave
  where the function is positive and finite.
* `TauCeti.LogConcave.eq_top_of_mem_interior_support`: a log-concave function which takes the
  value `∞` is infinite on the interior of its support.
* `TauCeti.LogConcave.continuousOn_interior_support`: a log-concave function on a
  finite-dimensional space is continuous on the interior of its support.
* `TauCeti.LogConcave.apply_le_apply_zero`: an even log-concave function is largest at the
  origin.
* `TauCeti.LogConcave.mul_le_mul_add_sub`: on `ℝ`, `f s * f t ≤ f u * f (s + t - u)` for
  `s ≤ u ≤ t`; equivalently, `(x, y) ↦ f (x - y)` is totally positive of order two.
* `TauCeti.LogConcave.measurable`: a log-concave function on `ℝ` is measurable, since its strict
  superlevel sets are intervals.
* `Antitone.logConcave_of_midpoint`: an antitone, midpoint log-concave function on `ℝ` is
  log-concave.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press, 2006,
  Definition C.3.1 and Remark C.3.2.

The definition and the convexity statements are adapted from the Apache-2.0 formalization of
Vaaler's theorem in `rwst/Subspace-Theorems` (file `ArithmeticHeights/LogConcave.lean`), by
Ralf Stephan.
-/

public section

open Set
open scoped ENNReal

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

/-- A finite product of log-concave functions is log-concave. -/
theorem finsetProd {ι : Type*} {s : Finset ι} {f : ι → E → ℝ≥0∞}
    (hf : ∀ i ∈ s, LogConcave (f i)) : LogConcave (∏ i ∈ s, f i) :=
  Finset.prod_induction f LogConcave (fun _ _ ↦ .mul) (fun _ _ _ _ _ _ _ ↦ by simp) hf

/-- Composing a log-concave function with an affine map gives a log-concave function. This
covers linear substitutions (`LinearMap.toAffineMap`) and translations. -/
theorem comp_affineMap {G H : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]
    {f : G → ℝ≥0∞} (hf : LogConcave f) (L : H →ᵃ[ℝ] G) : LogConcave (f ∘ L) := by
  intro x y a b ha hb hab
  simpa only [Function.comp_apply, Convex.combo_affine_apply hab] using
    hf (x := L x) (y := L y) ha hb hab

/-- **An even log-concave function decreases along rays from the origin.** Its value at `b • x` is
at most its value at `a • x` when `|a| ≤ |b|`. -/
theorem apply_smul_le_apply_smul {G : Type*} [AddCommGroup G] [Module ℝ G] {f : G → ℝ≥0∞}
    (hf : LogConcave f) (hfe : f.Even) {a b : ℝ} (hab : |a| ≤ |b|) (x : G) :
    f (b • x) ≤ f (a • x) :=
  (convex_univ.quasiconcaveOn_of_convex_ge hf.convex_ge).apply_smul_le_apply_smul hfe hab x

/-- **An even log-concave function is largest at the origin.** Applied to the measures of the
parallel slices of a symmetric convex body, this says that the central slice is the largest. -/
theorem apply_le_apply_zero {G : Type*} [AddCommGroup G] [Module ℝ G] {f : G → ℝ≥0∞}
    (hf : LogConcave f) (hfe : f.Even) (x : G) : f x ≤ f 0 := by
  simpa using hf.apply_smul_le_apply_smul hfe (a := 0) (b := 1) (by simp) x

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
  -- Extend the segment from `x` to `y` slightly beyond `y`, staying in the support.
  obtain ⟨z, hz, a, b, ha, hb, hab, rfl⟩ :=
    exists_mem_and_mem_openSegment_of_mem_intrinsicInterior (interior_subset_intrinsicInterior hy)
      (subset_affineSpan ℝ (Function.support f) (show f x ≠ 0 by simp [hx]))
  have h := hf.rpow_mul_rpow_le (x := x) (y := z) ha.le hb.le hab
  rw [hx, ENNReal.top_rpow_of_pos ha, ENNReal.top_mul] at h
  · exact top_le_iff.1 h
  · simp only [ne_eq, ENNReal.rpow_eq_zero_iff, not_or, not_and]
    exact ⟨fun h0 ↦ absurd h0 hz, fun _ ↦ hb.le.not_gt⟩

/-- A log-concave function on a finite-dimensional real normed space is continuous on the interior
of its support, as a function with values in `[0, ∞]`. -/
theorem continuousOn_interior_support {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {f : G → ℝ≥0∞} (hf : LogConcave f) :
    ContinuousOn f (interior (Function.support f)) := by
  -- Either `f = ∞` on the whole interior, or `f` is finite there.
  by_cases hinf : ∃ x ∈ interior (Function.support f), f x = ∞
  · obtain ⟨x₀, -, hx₀⟩ := hinf
    exact (continuousOn_const (c := ∞)).congr fun z hz ↦ hf.eq_top_of_mem_interior_support hx₀ hz
  · push Not at hinf
    -- `log f` is concave, hence continuous, so `f = ofReal (exp (log f))` is too.
    have hlog := (hf.concaveOn_log_toReal hf.convex_support.interior
      (fun _ hx ↦ interior_subset hx) hinf).continuousOn isOpen_interior
    refine (ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hlog)).congr fun x hx ↦ ?_
    simp [Real.exp_log (ENNReal.toReal_pos (interior_subset hx) (hinf x hx)),
      ENNReal.ofReal_toReal (hinf x hx)]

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

/-- If an antitone midpoint log-concave function takes `∞` at `x` and is nonzero at `y ≥ x`, then
it takes `∞` at every convex combination `a * x + b * y` with `a > 0`. -/
private theorem eq_top_of_antitone_midpoint {f : ℝ → ℝ≥0∞} (hf : Antitone f)
    (hmid : ∀ x y : ℝ, f x ^ (1 / 2 : ℝ) * f y ^ (1 / 2 : ℝ) ≤ f (midpoint ℝ x y))
    {x y a b : ℝ} (hxy : x ≤ y) (ha : 0 < a) (hab : a + b = 1) (hfx : f x = ∞)
    (hy0 : f y ≠ 0) : f (a * x + b * y) = ∞ := by
  have hbis : ∀ n : ℕ, f (y - (y - x) / 2 ^ n) = ∞ := by
    intro n
    induction n with
    | zero => simpa using hfx
    | succ n ih =>
      have hstep := hmid (y - (y - x) / 2 ^ n) y
      rw [midpoint_eq_add_div_two, ih, ENNReal.top_rpow_of_pos (by norm_num),
        ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hy0) (by norm_num)).ne']
        at hstep
      have heq : (y - (y - x) / 2 ^ n + y) / 2 = y - (y - x) / 2 ^ (n + 1) := by
        rw [pow_succ]; ring
      exact top_le_iff.mp (heq ▸ hstep)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1 / 2 : ℝ) < 1)
  have hle : a * x + b * y ≤ y - (y - x) / 2 ^ n := by
    have hmul : (y - x) * (1 / 2 : ℝ) ^ n ≤ (y - x) * a :=
      mul_le_mul_of_nonneg_left hn.le (sub_nonneg.mpr hxy)
    have hpow : (y - x) / (2 : ℝ) ^ n = (y - x) * (1 / 2 : ℝ) ^ n := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    have hcomb : y - (a * x + b * y) = (y - x) * a := by
      rw [show b = 1 - a by linarith]; ring
    linarith
  exact top_le_iff.mp (hbis n ▸ hf hle)

/-- **Midpoint log-concavity for antitone functions.** An antitone function `f : ℝ → ℝ≥0∞` that is
midpoint log-concave is log-concave. No finiteness assumption is needed. -/
theorem _root_.Antitone.logConcave_of_midpoint {f : ℝ → ℝ≥0∞} (hf : Antitone f)
    (hmid : ∀ x y : ℝ, f x ^ (1 / 2 : ℝ) * f y ^ (1 / 2 : ℝ) ≤ f (midpoint ℝ x y)) :
    LogConcave f := by
  intro x y a b ha hb hab
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha
  · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb
  · simp [show a = 1 by linarith]
  rcases eq_or_ne (f x) 0 with hx0 | hx0
  · simp [hx0, ENNReal.zero_rpow_of_pos ha]
  rcases eq_or_ne (f y) 0 with hy0 | hy0
  · simp [hy0, ENNReal.zero_rpow_of_pos hb]
  wlog hxy : x ≤ y generalizing x y a b
  · simpa only [mul_comm, add_comm] using
      this hb.le ha.le (by linarith) hb ha hy0 hx0 (le_of_not_ge hxy)
  by_cases hfx : f x = ∞
  · exact le_top.trans_eq (eq_top_of_antitone_midpoint hf hmid hxy ha hab hfx hy0).symm
  -- On `Ici x ∩ {z | f z ≠ 0}`, `f` is positive and finite, so `-log (f ·).toReal` is monotone
  -- and midpoint-convex, hence convex by `Convex.convexOn_of_bddAbove_of_midpoint`.
  set s : Set ℝ := Ici x ∩ {z : ℝ | f z ≠ 0}
  have hs : Convex ℝ s := (convex_Ici x).inter <| convex_iff_ordConnected.2 <|
    IsLowerSet.ordConnected fun _ _ huv hu h0 ↦ hu (le_antisymm (h0 ▸ hf huv) zero_le)
  have hfin : ∀ z ∈ s, f z ≠ ∞ := fun z hz ↦ ne_top_of_le_ne_top hfx (hf hz.left)
  have hpos : ∀ z ∈ s, 0 < (f z).toReal := fun z hz ↦ ENNReal.toReal_pos hz.right (hfin z hz)
  have hg : ConvexOn ℝ s fun z ↦ -Real.log (f z).toReal := by
    refine hs.convexOn_of_bddAbove_of_midpoint
      (fun u hu v hv ↦ ⟨-Real.log (f (max u v)).toReal, ?_⟩) fun u hu v hv ↦ ?_
    · rintro _ ⟨w, hw, rfl⟩
      have hmax : max u v ∈ s := by rcases le_total u v with h | h <;> simp [h, hu, hv]
      exact neg_le_neg <| Real.log_le_log (hpos _ hmax) <|
        ENNReal.toReal_mono (hfin _ (hs.segment_subset hu hv hw))
          (hf (mem_Icc.mp (segment_eq_uIcc u v ▸ hw)).right)
    · have h1 := ENNReal.toReal_mono (hfin _ (hs.midpoint_mem hu hv)) (hmid u v)
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h1
      have h2 := Real.log_le_log (by positivity [hpos u hu, hpos v hv]) h1
      rw [Real.log_mul (by positivity [hpos u hu]) (by positivity [hpos v hv]),
        Real.log_rpow (hpos u hu), Real.log_rpow (hpos v hv)] at h2
      linarith
  have hz : a * x + b * y ∈ s := hs ⟨le_rfl, hx0⟩ ⟨hxy, hy0⟩ ha.le hb.le hab
  have hcomb := hg.right ⟨le_rfl, hx0⟩ ⟨hxy, hy0⟩ ha.le hb.le hab
  simp only [smul_eq_mul] at hcomb
  have hfeq : ∀ z ∈ s, f z = ENNReal.ofReal (Real.exp (Real.log (f z).toReal)) := fun z hz ↦ by
    rw [Real.exp_log (hpos z hz), ENNReal.ofReal_toReal (hfin z hz)]
  rw [hfeq x ⟨le_rfl, hx0⟩, hfeq y ⟨hxy, hy0⟩, hfeq _ hz,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← Real.exp_mul, ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

end TauCeti
