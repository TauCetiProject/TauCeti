/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv
public import TauCeti.Analysis.SpecialFunctions.ConcaveTruncation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# The primitive of the smooth transition function

For the smooth transition function `ψ = Real.smoothTransition`, which vanishes on `(-∞, 0]` and is
one on `[1, ∞)`, its primitive `G(t) = ∫₀ᵗ ψ` (`TauCeti.smoothTransitionIntegral`) is a smooth
function that vanishes on `(-∞, 0]` and has slope one on `[1, ∞)`, where it is `t - 1 + G(1)`; it
is nondecreasing, since `ψ ≥ 0`, and convex, since `ψ` is nondecreasing. It interpolates between
the constant `0` and the identity up to a shift: `t - 1 ≤ G(t) ≤ max t 0`. Composed with a
coordinate, it gives exponents whose derivative is a cutoff: an exponential weight `exp (λ G(s))`
has logarithmic derivative `λ ψ(s)`, which is zero for `s ≤ 0` and `λ` for `s ≥ 1`. Such weights
conjugate an operator `d/ds + λ ψ(s)` to `d/ds`.

## Main declarations

* `TauCeti.smoothTransitionIntegral`: the primitive `G(t) = ∫₀ᵗ ψ`.
* `TauCeti.hasDerivAt_smoothTransitionIntegral` and `TauCeti.deriv_smoothTransitionIntegral`:
  `G' = ψ`.
* `TauCeti.contDiff_smoothTransitionIntegral`: `G` is smooth.
* `TauCeti.smoothTransitionIntegral_of_nonpos`, `TauCeti.smoothTransitionIntegral_eq_zero_iff`:
  `G` vanishes exactly on `(-∞, 0]`.
* `TauCeti.smoothTransitionIntegral_of_one_le`: `G(t) = t - 1 + G(1)` on `[1, ∞)`.
* `TauCeti.monotone_smoothTransitionIntegral` and `TauCeti.convexOn_smoothTransitionIntegral`:
  `G` is nondecreasing and convex.
* `TauCeti.smoothTransitionIntegral_nonneg`, `TauCeti.sub_one_le_smoothTransitionIntegral` and
  `TauCeti.smoothTransitionIntegral_le_max`: `max (t - 1) 0 ≤ G(t) ≤ max t 0`.
* `TauCeti.exists_contDiff_monotone_convexOn_concaveOn_step`: the difference `G(s) - G(s - 1)`,
  rescaled, is a smooth step from `0` to `h` across `[a, b]`, convex on the first half and concave
  on the second.
-/

public section

open Set

namespace TauCeti

/-- The primitive `G(t) = ∫₀ᵗ ψ` of the smooth transition function `ψ`. It vanishes on `(-∞, 0]`
and has slope `1` on `[1, ∞)`. -/
noncomputable def smoothTransitionIntegral (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition s

theorem smoothTransitionIntegral_def (t : ℝ) :
    smoothTransitionIntegral t = ∫ s in (0 : ℝ)..t, Real.smoothTransition s :=
  (rfl)

/-- The derivative of the primitive is the smooth transition function. -/
theorem hasDerivAt_smoothTransitionIntegral (t : ℝ) :
    HasDerivAt smoothTransitionIntegral (Real.smoothTransition t) t :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem differentiable_smoothTransitionIntegral : Differentiable ℝ smoothTransitionIntegral :=
  fun t ↦ (hasDerivAt_smoothTransitionIntegral t).differentiableAt

theorem continuous_smoothTransitionIntegral : Continuous smoothTransitionIntegral :=
  differentiable_smoothTransitionIntegral.continuous

@[simp]
theorem deriv_smoothTransitionIntegral : deriv smoothTransitionIntegral = Real.smoothTransition :=
  funext fun t ↦ (hasDerivAt_smoothTransitionIntegral t).deriv

/-- The primitive is smooth, since its derivative `ψ` is. -/
theorem contDiff_smoothTransitionIntegral {n : ℕ∞} : ContDiff ℝ n smoothTransitionIntegral :=
  (contDiff_infty_iff_deriv.2 ⟨differentiable_smoothTransitionIntegral, by
    rw [deriv_smoothTransitionIntegral]
    exact Real.smoothTransition.contDiff⟩).of_le (mod_cast le_top)

/-- The primitive vanishes on `(-∞, 0]`, where the smooth transition does. -/
theorem smoothTransitionIntegral_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    smoothTransitionIntegral t = 0 := by
  have h : EqOn Real.smoothTransition (fun _ ↦ (0 : ℝ)) (uIcc 0 t) := fun s hs ↦ by
    rw [uIcc_of_ge ht] at hs
    exact Real.smoothTransition.zero_of_nonpos hs.2
  rw [smoothTransitionIntegral, intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

/-- The primitive is positive on `(0, ∞)`, where the smooth transition is. -/
theorem smoothTransitionIntegral_pos {t : ℝ} (ht : 0 < t) : 0 < smoothTransitionIntegral t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (Real.smoothTransition.continuous.intervalIntegrable 0 t)
    (fun _ hs ↦ Real.smoothTransition.pos_of_pos hs.1) ht

/-- The primitive vanishes exactly on `(-∞, 0]`. -/
@[simp]
theorem smoothTransitionIntegral_eq_zero_iff {t : ℝ} : smoothTransitionIntegral t = 0 ↔ t ≤ 0 :=
  ⟨fun h ↦ not_lt.1 fun ht ↦ (smoothTransitionIntegral_pos ht).ne' h,
    smoothTransitionIntegral_of_nonpos⟩

/-- On `[1, ∞)`, where the smooth transition is `1`, the primitive is `t - 1 + G(1)`. -/
theorem smoothTransitionIntegral_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    smoothTransitionIntegral t = t - 1 + smoothTransitionIntegral 1 := by
  have hint (a b : ℝ) : IntervalIntegrable Real.smoothTransition MeasureTheory.volume a b :=
    Real.smoothTransition.continuous.intervalIntegrable a b
  have h1 : EqOn Real.smoothTransition (fun _ ↦ (1 : ℝ)) (uIcc 1 t) := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs
    exact Real.smoothTransition.one_of_one_le hs.1
  rw [smoothTransitionIntegral, smoothTransitionIntegral,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 t),
    intervalIntegral.integral_congr h1]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- Symmetry of the transition gives its primitive the value `1 / 2` at `1`. -/
@[simp]
theorem smoothTransitionIntegral_one : smoothTransitionIntegral 1 = 1 / 2 := by
  have hreflect :
      (∫ x in (0 : ℝ)..1, Real.smoothTransition (1 - x)) =
        ∫ x in (0 : ℝ)..1, Real.smoothTransition x := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) Real.smoothTransition 1)
  simp_rw [Real.smoothTransition.one_sub] at hreflect
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Real.smoothTransition.continuous.intervalIntegrable _ _)] at hreflect
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hreflect
  rw [smoothTransitionIntegral_def]
  linarith

/-- Express the concave truncation using the primitive of the smooth transition. -/
theorem concaveTruncation_eq_sub_smoothTransitionIntegral (a b t : ℝ) :
    concaveTruncation a b t = t - (b - a) * smoothTransitionIntegral ((t - a) / (b - a)) := by
  have h : Continuous fun x : ℝ ↦ Real.smoothTransition ((x - a) / (b - a)) := by fun_prop
  rw [concaveTruncation_def, intervalIntegral.integral_sub intervalIntegrable_const
    (h.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, mul_one]
  by_cases hab : b - a = 0
  · simp [hab, Real.smoothTransition.zero]
  rw [intervalIntegral.integral_comp_sub_right
    (f := fun x ↦ Real.smoothTransition (x / (b - a))) a,
    intervalIntegral.integral_comp_div Real.smoothTransition hab, sub_self, zero_div,
    smul_eq_mul, ← smoothTransitionIntegral_def]
  ring

/-- The constant value of the concave truncation after the transition is the midpoint. -/
theorem concaveTruncation_right {a b : ℝ} (hab : a < b) :
    concaveTruncation a b b = (a + b) / 2 := by
  rw [concaveTruncation_eq_sub_smoothTransitionIntegral, div_self (sub_ne_zero.mpr hab.ne'),
    smoothTransitionIntegral_one]
  ring

/-- The primitive is nondecreasing, since `ψ ≥ 0`. -/
theorem monotone_smoothTransitionIntegral : Monotone smoothTransitionIntegral :=
  monotone_of_deriv_nonneg differentiable_smoothTransitionIntegral fun t ↦ by
    rw [deriv_smoothTransitionIntegral]
    exact Real.smoothTransition.nonneg t

/-- The primitive is convex, since its derivative `ψ` is nondecreasing. -/
theorem convexOn_smoothTransitionIntegral : ConvexOn ℝ univ smoothTransitionIntegral :=
  Monotone.convexOn_univ_of_deriv differentiable_smoothTransitionIntegral
    (deriv_smoothTransitionIntegral ▸ Real.smoothTransition.monotone)

theorem smoothTransitionIntegral_nonneg (t : ℝ) : 0 ≤ smoothTransitionIntegral t := by
  rcases le_total t 0 with ht | ht
  · rw [smoothTransitionIntegral_of_nonpos ht]
  · exact intervalIntegral.integral_nonneg ht fun s _ ↦ Real.smoothTransition.nonneg s

/-- The primitive lies above the line of slope one through its value at `1`. -/
theorem sub_half_le_smoothTransitionIntegral (t : ℝ) : t - 1 / 2 ≤ smoothTransitionIntegral t := by
  rcases le_total t 1 with ht | ht
  · have h := image_sub_le_mul_sub_of_deriv_le differentiable_smoothTransitionIntegral
      (fun x ↦ by simpa only [deriv_smoothTransitionIntegral] using
        Real.smoothTransition.le_one x) ht
    rw [smoothTransitionIntegral_one, one_mul] at h
    linarith only [h]
  · rw [smoothTransitionIntegral_of_one_le ht, smoothTransitionIntegral_one]
    linarith

/-- On `[0, 1]`, convexity bounds the primitive by the chord between its endpoint values. -/
theorem smoothTransitionIntegral_le_div_two {t : ℝ} (ht : t ∈ Icc 0 1) :
    smoothTransitionIntegral t ≤ t / 2 := by
  have h := convexOn_smoothTransitionIntegral.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, smoothTransitionIntegral_of_nonpos le_rfl,
    smoothTransitionIntegral_one, div_eq_mul_inv, one_mul] using h

/-- Since `ψ = 1` on `[1, ∞)`, the primitive grows at unit speed there. -/
theorem sub_one_le_smoothTransitionIntegral (t : ℝ) : t - 1 ≤ smoothTransitionIntegral t := by
  linarith only [sub_half_le_smoothTransitionIntegral t]

/-- Since `ψ ≤ 1`, the primitive is at most `max t 0`. -/
theorem smoothTransitionIntegral_le_max (t : ℝ) : smoothTransitionIntegral t ≤ max t 0 := by
  rcases le_total t 0 with ht | ht
  · rw [smoothTransitionIntegral_of_nonpos ht]
    exact le_max_right t 0
  calc smoothTransitionIntegral t ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht
          (Real.smoothTransition.continuous.intervalIntegrable _ _) intervalIntegrable_const
          fun s _ ↦ Real.smoothTransition.le_one s
    _ = t := by simp
    _ ≤ max t 0 := le_max_left t 0

/-- The derivative of the rescaled difference `h (G(s) - G(s - 1))`, `s = k (t - a)`. -/
private theorem hasDerivAt_smoothTransitionIntegral_sub (k a h t : ℝ) :
    HasDerivAt (fun t ↦ h * (smoothTransitionIntegral (k * (t - a)) -
        smoothTransitionIntegral (k * (t - a) - 1)))
      (h * (k * (Real.smoothTransition (k * (t - a)) -
        Real.smoothTransition (k * (t - a) - 1)))) t := by
  have hs : HasDerivAt (fun t ↦ k * (t - a)) k t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul k
  have h1 := (hasDerivAt_smoothTransitionIntegral (k * (t - a))).comp t hs
  have h2 := (hasDerivAt_smoothTransitionIntegral (k * (t - a) - 1)).comp t (hs.sub_const 1)
  exact ((h1.sub h2).const_mul h).congr_deriv (by ring)

/-- **A smooth step with one convex and one concave bend.** For `a < b` and `h ≥ 0` there is a
smooth nondecreasing function that is `0` on `(-∞, a]` and `h` on `[b, ∞)`, convex on the first
half `[a, (a + b) / 2]` and concave on the second half `[(a + b) / 2, b]`. It is
`h (G(s) - G(s - 1))` in the coordinate `s = 2 (t - a) / (b - a)`: its derivative is a multiple of
`ψ(s) - ψ(s - 1)`, which is `ψ(s)`, nondecreasing, on the first half and `1 - ψ(s - 1)`,
nonincreasing, on the second. -/
theorem exists_contDiff_monotone_convexOn_concaveOn_step {a b h : ℝ} (hab : a < b) (hh : 0 ≤ h) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ Monotone φ ∧ (∀ t ≤ a, φ t = 0) ∧
      (∀ t, b ≤ t → φ t = h) ∧ ConvexOn ℝ (Icc a ((a + b) / 2)) φ ∧
      ConcaveOn ℝ (Icc ((a + b) / 2) b) φ := by
  set k := 2 / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  have hk : 0 < k := div_pos two_pos hba
  -- The coordinate `s = k (t - a)` is at most `1` exactly on the first half.
  have hmid (t : ℝ) : k * (t - a) ≤ 1 ↔ t ≤ (a + b) / 2 := by
    rw [div_mul_eq_mul_div, div_le_one hba]; constructor <;> intro h <;> linarith
  set ψ : ℝ → ℝ := Real.smoothTransition
  set φ : ℝ → ℝ := fun t ↦
    h * (smoothTransitionIntegral (k * (t - a)) - smoothTransitionIntegral (k * (t - a) - 1))
  have hdiff : Differentiable ℝ φ := fun t ↦
    (hasDerivAt_smoothTransitionIntegral_sub k a h t).differentiableAt
  have hφ' : deriv φ = fun t ↦ h * (k * (ψ (k * (t - a)) - ψ (k * (t - a) - 1))) :=
    funext fun t ↦ (hasDerivAt_smoothTransitionIntegral_sub k a h t).deriv
  refine ⟨φ, ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · exact contDiff_const.mul ((contDiff_smoothTransitionIntegral.comp (by fun_prop)).sub
      (contDiff_smoothTransitionIntegral.comp (by fun_prop)))
  · refine monotone_of_deriv_nonneg hdiff fun t ↦ ?_
    rw [hφ']
    exact mul_nonneg hh (mul_nonneg hk.le (sub_nonneg.2 (Real.smoothTransition.monotone
      (by linarith))))
  · have hs : k * (t - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)
    simp [φ, smoothTransitionIntegral_of_nonpos hs,
      smoothTransitionIntegral_of_nonpos (show k * (t - a) - 1 ≤ 0 by linarith)]
  · have hs : 2 ≤ k * (t - a) := by rw [div_mul_eq_mul_div, le_div_iff₀ hba]; linarith
    simp only [φ, smoothTransitionIntegral_of_one_le (show 1 ≤ k * (t - a) by linarith),
      smoothTransitionIntegral_of_one_le (show 1 ≤ k * (t - a) - 1 by linarith)]
    ring
  · -- On the first half `ψ(s - 1) = 0`, so `φ' = h k ψ(s)` is nondecreasing.
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    rw [interior_Icc, hφ']
    intro x hx y hy hxy
    have hx1 : k * (x - a) - 1 ≤ 0 := by linarith [(hmid x).2 hx.2.le]
    have hy1 : k * (y - a) - 1 ≤ 0 := by linarith [(hmid y).2 hy.2.le]
    simp only [ψ, Real.smoothTransition.zero_of_nonpos hx1,
      Real.smoothTransition.zero_of_nonpos hy1, sub_zero]
    gcongr
    exact Real.smoothTransition.monotone (by gcongr)
  · -- On the second half `ψ(s) = 1`, so `φ' = h k (1 - ψ(s - 1))` is nonincreasing.
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hdiff.continuous.continuousOn
      hdiff.differentiableOn ?_
    rw [interior_Icc, hφ']
    intro x hx y hy hxy
    have hx1 : 1 ≤ k * (x - a) := not_lt.1 fun h ↦ hx.1.not_ge ((hmid x).1 h.le)
    have hy1 : 1 ≤ k * (y - a) := not_lt.1 fun h ↦ hy.1.not_ge ((hmid y).1 h.le)
    simp only [ψ, Real.smoothTransition.one_of_one_le hx1, Real.smoothTransition.one_of_one_le hy1]
    gcongr
    exact Real.smoothTransition.monotone (by gcongr)

end TauCeti
