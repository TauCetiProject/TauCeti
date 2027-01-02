/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Legendre.EssentiallySmooth
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# The entropy functions are of Legendre type

This file computes the Legendre–Fenchel conjugates of the exponential function, of the entropy
function `x log x - x` and of `-log`, as functions `ℝ → EReal` with the value `⊤` off their
effective domains, and shows that they are of Legendre type (`TauCeti.IsLegendre`).

* The functions `exp` on `ℝ` and `x log x - x` on `[0, ∞)`, with value `0` at `0`, are conjugate to
  each other. The derivative `log` of the second one is a bijection from `(0, ∞)` onto `ℝ`.
* The functions `-log x` on `(0, ∞)` and `-1 - log (-y)` on `(-∞, 0)` are conjugate to each other.
  The derivative `-x⁻¹` of the first one is a bijection from `(0, ∞)` onto `(-∞, 0)`.

## Main results

* `TauCeti.fenchelConjugate_exp`, `TauCeti.fenchelConjugate_mul_log_sub_self`,
  `TauCeti.fenchelConjugate_neg_log`, `TauCeti.fenchelConjugate_neg_one_sub_log_neg`: the
  conjugates.
* `TauCeti.isLegendre_exp`, `TauCeti.isLegendre_mul_log_sub_self`, `TauCeti.isLegendre_neg_log`,
  `TauCeti.isLegendre_neg_one_sub_log_neg`: the four functions are of Legendre type.
* `TauCeti.closedProperConvex_exp`, `TauCeti.closedProperConvex_mul_log_sub_self`,
  `TauCeti.closedProperConvex_neg_log`, `TauCeti.closedProperConvex_neg_one_sub_log_neg`: the
  four functions are closed, proper and convex.
* `TauCeti.gradient_mul_log_sub_self`, `TauCeti.gradient_neg_log`: the gradients `log` and `-x⁻¹`.
* `TauCeti.bijOn_gradient_mul_log_sub_self`, `TauCeti.bijOn_gradient_neg_log`: the gradients are
  bijections between the interiors of the effective domains.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §§12 and 26.
* J. M. Borwein and J. D. Vanderwerff, *Convex Functions: Constructions, Characterizations and
  Counterexamples*, Cambridge University Press, 2010, §7.3.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-! ### The exponential function and the entropy function -/

/-- The conjugate of the exponential function is `y log y - y` on `[0, ∞)`, with value `0` at `0`,
and `⊤` on `(-∞, 0)`. -/
@[simp] theorem fenchelConjugate_exp :
    fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (Real.exp x : EReal)) =
      fun y ↦ if y ∈ Ici (0 : ℝ) then ((y * Real.log y - y : ℝ) : EReal) else ⊤ := by
  funext y
  have hle (x : ℝ) : ((y * x - Real.exp x : ℝ) : EReal) ≤
      fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (Real.exp x : EReal)) y := by
    simpa using sub_le_fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ (Real.exp x : EReal)) x y
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · -- The values `y * x - exp x` are unbounded as `x → -∞`.
    rw [ite_eq_right (notMem_Ici.2 hy), EReal.eq_top_iff_forall_lt]
    intro r
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) (hle ((|r| + 2) / y))
    have hexp : Real.exp ((|r| + 2) / y) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonneg_of_nonpos (by positivity) hy.le)
    rw [mul_div_cancel₀ _ hy.ne]
    linarith [le_abs_self r]
  · -- The values `-exp x` tend to `0` as `x → -∞`.
    rw [ite_eq_left self_mem_Ici, zero_mul, sub_zero]
    refine le_antisymm (fenchelConjugate_le _ fun x ↦ ?_) (le_of_tendsto' (x := atBot) ?_ hle)
    · simpa using mod_cast (Real.exp_pos x).le
    · have h : Tendsto (fun x : ℝ ↦ 0 * x - Real.exp x) atBot (𝓝 0) := by
        simpa using Real.tendsto_exp_atBot.neg
      exact (continuous_coe_real_ereal.tendsto 0).comp h
  · rw [ite_eq_left (mem_Ici.2 hy.le)]
    refine le_antisymm (fenchelConjugate_le _ fun x ↦ ?_) ?_
    · suffices y * x - Real.exp x ≤ y * Real.log y - y by simpa using mod_cast this
      have h := Real.mul_log_sub_mul_log_ge (Real.exp_pos x) hy.le
      rw [Real.log_exp] at h
      linarith
    · simpa [Real.exp_log hy] using hle (Real.log y)

/-- The exponential function is closed, proper and convex. -/
theorem closedProperConvex_exp :
    ClosedProperConvex fun x : ℝ ↦ (Real.exp x : EReal) :=
  convexOn_exp.closedProperConvex_coe Real.continuous_exp.lowerSemicontinuous

/-- The entropy function `x log x - x` on `[0, ∞)`, with value `⊤` on `(-∞, 0)`, is closed, proper
and convex. -/
theorem closedProperConvex_mul_log_sub_self :
    ClosedProperConvex fun x : ℝ ↦
      if x ∈ Ici (0 : ℝ) then ((x * Real.log x - x : ℝ) : EReal) else ⊤ :=
  fenchelConjugate_exp ▸ closedProperConvex_exp.fenchelConjugate_innerₗ

/-- The conjugate of the entropy function `x log x - x` on `[0, ∞)` is the exponential function. -/
@[simp↓]
theorem fenchelConjugate_mul_log_sub_self :
    fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦
        if x ∈ Ici (0 : ℝ) then ((x * Real.log x - x : ℝ) : EReal) else ⊤) =
      fun y ↦ (Real.exp y : EReal) := by
  have h := closedProperConvex_exp
  rw [← fenchelConjugate_exp, fenchelConjugate_innerₗ_fenchelConjugate_innerₗ h.convex_epigraph
    h.lowerSemicontinuous h.ne_bot]

/-- The exponential function is of Legendre type. -/
theorem isLegendre_exp : IsLegendre fun x : ℝ ↦ (Real.exp x : EReal) :=
  Real.differentiable_exp.isLegendre_coe strictConvexOn_exp

/-- The entropy function `x log x - x` on `[0, ∞)`, with value `⊤` on `(-∞, 0)`, is of Legendre
type. -/
theorem isLegendre_mul_log_sub_self :
    IsLegendre fun x : ℝ ↦
      if x ∈ Ici (0 : ℝ) then ((x * Real.log x - x : ℝ) : EReal) else ⊤ :=
  fenchelConjugate_exp ▸ isLegendre_exp.fenchelConjugate closedProperConvex_exp

/-- The gradient of the entropy function `x log x - x` at `x > 0` is `log x`. -/
@[simp↓]
theorem gradient_mul_log_sub_self {x : ℝ} (hx : 0 < x) :
    gradient (fun x : ℝ ↦
      (if x ∈ Ici (0 : ℝ) then ((x * Real.log x - x : ℝ) : EReal) else ⊤).toReal) x =
        Real.log x := by
  have hd : HasDerivAt (fun x ↦ x * Real.log x - x) (Real.log x + 1 - 1) x :=
    (Real.hasDerivAt_mul_log hx.ne').fun_sub (hasDerivAt_id' x)
  rw [gradient_toReal_ite (Ici_mem_nhds hx), gradient_eq_deriv', hd.deriv, add_sub_cancel_right]

/-- The gradient of the entropy function `x log x - x` is a bijection from `(0, ∞)` onto `ℝ`. -/
theorem bijOn_gradient_mul_log_sub_self :
    BijOn (gradient fun x : ℝ ↦
      (if x ∈ Ici (0 : ℝ) then ((x * Real.log x - x : ℝ) : EReal) else ⊤).toReal)
        (Ioi 0) univ := by
  have h := isLegendre_mul_log_sub_self.bijOn_gradient closedProperConvex_mul_log_sub_self
  rwa [setOf_ite_ne_top, interior_Ici, fenchelConjugate_mul_log_sub_self,
    eq_univ_of_forall (s := {y : ℝ | (Real.exp y : EReal) ≠ ⊤}) fun _ ↦ EReal.coe_ne_top _,
    interior_univ] at h

/-! ### The logarithm -/

/-- The conjugate of `x ↦ b - log (a x)` on the half-line `a x > 0` is
`y ↦ -1 - b - log (-a⁻¹ y)` on the half-line `-a⁻¹ y > 0`. -/
private theorem fenchelConjugate_sub_log_mul {a : ℝ} (ha : a ≠ 0) (b y : ℝ) :
    fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ if 0 < a * x then ((b - Real.log (a * x) : ℝ) : EReal) else ⊤) y =
      if 0 < -a⁻¹ * y then ((-1 - b - Real.log (-a⁻¹ * y) : ℝ) : EReal) else ⊤ := by
  have hle {t : ℝ} (ht : 0 < t) : ((a⁻¹ * y * t - b + Real.log t : ℝ) : EReal) ≤
      fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ if 0 < a * x then ((b - Real.log (a * x) : ℝ) : EReal) else ⊤) y := by
    have h := sub_le_fenchelConjugate (innerₗ ℝ)
      (fun x : ℝ ↦ if 0 < a * x then ((b - Real.log (a * x) : ℝ) : EReal) else ⊤) (a⁻¹ * t) y
    rw [mul_inv_cancel_left₀ ha, ite_eq_left ht, ← EReal.coe_sub] at h
    have hinner : innerₗ ℝ (a⁻¹ * t) y = y * (a⁻¹ * t) := by simp
    rw [hinner] at h
    exact le_of_eq_of_le (congrArg _ (by ring)) h
  split_ifs with hy
  · set s := -a⁻¹ * y with hs
    refine le_antisymm (fenchelConjugate_le _ fun x ↦ ?_) ?_
    · split_ifs with hx
      · have hinner : innerₗ ℝ x y = y * x := by simp
        rw [hinner, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hyx : s * (a * x) = -(y * x) := by
          rw [hs]
          field_simp
        linarith [Real.log_le_mul_sub_log_sub_one hx hy]
      · simp
    · -- The supremum is attained at the point `x` with `a * x = s⁻¹`.
      refine le_of_eq_of_le (congrArg _ ?_) (hle (inv_pos.2 hy))
      have h : a⁻¹ * y * s⁻¹ = -1 := by
        rw [show a⁻¹ * y = -s by rw [hs]; ring, neg_mul, mul_inv_cancel₀ hy.ne']
      rw [h, Real.log_inv]
      ring
  · -- The values with `a * x = t` are at least `log t - b`, hence unbounded as `t → ∞`.
    rw [EReal.eq_top_iff_forall_lt]
    intro r
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) (hle (Real.exp_pos (r + b + 1)))
    have h : 0 ≤ a⁻¹ * y * Real.exp (r + b + 1) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    rw [Real.log_exp]
    linarith

/-- The conjugate of `-log` on `(0, ∞)`, with value `⊤` on `(-∞, 0]`, is `-1 - log (-y)` on
`(-∞, 0)`, and `⊤` on `[0, ∞)`. -/
@[simp↓]
theorem fenchelConjugate_neg_log :
    fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ if x ∈ Ioi (0 : ℝ) then ((-Real.log x : ℝ) : EReal) else ⊤) =
      fun y ↦ if y ∈ Iio (0 : ℝ) then ((-1 - Real.log (-y) : ℝ) : EReal) else ⊤ := by
  funext y
  simpa using fenchelConjugate_sub_log_mul one_ne_zero 0 y

/-- The conjugate of `-1 - log (-y)` on `(-∞, 0)`, with value `⊤` on `[0, ∞)`, is `-log` on
`(0, ∞)`, and `⊤` on `(-∞, 0]`. -/
@[simp↓]
theorem fenchelConjugate_neg_one_sub_log_neg :
    fenchelConjugate (innerₗ ℝ)
        (fun y : ℝ ↦ if y ∈ Iio (0 : ℝ) then ((-1 - Real.log (-y) : ℝ) : EReal) else ⊤) =
      fun x ↦ if x ∈ Ioi (0 : ℝ) then ((-Real.log x : ℝ) : EReal) else ⊤ := by
  funext x
  simpa using fenchelConjugate_sub_log_mul (neg_ne_zero.2 one_ne_zero) (-1) x

/-- The function `-log` on `(0, ∞)`, with value `⊤` on `(-∞, 0]`, is closed, proper and convex. -/
theorem closedProperConvex_neg_log :
    ClosedProperConvex fun x : ℝ ↦
      if x ∈ Ioi (0 : ℝ) then ((-Real.log x : ℝ) : EReal) else ⊤ := by
  rw [← fenchelConjugate_neg_one_sub_log_neg]
  refine closedProperConvex_fenchelConjugate_innerₗ (x := -1) (y := 1) ?_ ?_
  · rw [ite_eq_left (mem_Iio.2 neg_one_lt_zero)]
    exact EReal.coe_ne_top _
  · rw [congrFun fenchelConjugate_neg_one_sub_log_neg 1, ite_eq_left (mem_Ioi.2 one_pos)]
    exact EReal.coe_ne_top _

/-- The conjugate of `-log`, equal to `-1 - log (-y)` on `(-∞, 0)` and `⊤` elsewhere, is closed,
proper and convex. -/
theorem closedProperConvex_neg_one_sub_log_neg :
    ClosedProperConvex fun y : ℝ ↦
      if y ∈ Iio (0 : ℝ) then ((-1 - Real.log (-y) : ℝ) : EReal) else ⊤ :=
  fenchelConjugate_neg_log ▸ closedProperConvex_neg_log.fenchelConjugate_innerₗ

/-- The function `-log` on `(0, ∞)`, with value `⊤` on `(-∞, 0]`, is of Legendre type. -/
theorem isLegendre_neg_log :
    IsLegendre fun x : ℝ ↦ if x ∈ Ioi (0 : ℝ) then ((-Real.log x : ℝ) : EReal) else ⊤ :=
  isOpen_Ioi.isLegendre_ite nonempty_Ioi
    (fun _ hx ↦ (Real.differentiableAt_log (ne_of_gt hx)).neg.differentiableWithinAt)
    strictConcaveOn_log_Ioi.neg

/-- The function `-1 - log (-y)` on `(-∞, 0)`, with value `⊤` on `[0, ∞)`, is of Legendre type. -/
theorem isLegendre_neg_one_sub_log_neg :
    IsLegendre fun y : ℝ ↦
      if y ∈ Iio (0 : ℝ) then ((-1 - Real.log (-y) : ℝ) : EReal) else ⊤ :=
  fenchelConjugate_neg_log ▸ isLegendre_neg_log.fenchelConjugate closedProperConvex_neg_log

/-- The gradient of `-log` at `x > 0` is `-x⁻¹`. -/
@[simp↓]
theorem gradient_neg_log {x : ℝ} (hx : 0 < x) :
    gradient (fun x : ℝ ↦
      (if x ∈ Ioi (0 : ℝ) then ((-Real.log x : ℝ) : EReal) else ⊤).toReal) x = -x⁻¹ := by
  rw [gradient_toReal_ite (Ioi_mem_nhds hx), gradient_eq_deriv',
    (Real.hasDerivAt_log hx.ne').fun_neg.deriv]

/-- The gradient of `-log` is a bijection from `(0, ∞)` onto `(-∞, 0)`. -/
theorem bijOn_gradient_neg_log :
    BijOn (gradient fun x : ℝ ↦
      (if x ∈ Ioi (0 : ℝ) then ((-Real.log x : ℝ) : EReal) else ⊤).toReal) (Ioi 0) (Iio 0) := by
  have h := isLegendre_neg_log.bijOn_gradient closedProperConvex_neg_log
  rwa [setOf_ite_ne_top, interior_Ioi, fenchelConjugate_neg_log, setOf_ite_ne_top,
    interior_Iio] at h

end TauCeti
