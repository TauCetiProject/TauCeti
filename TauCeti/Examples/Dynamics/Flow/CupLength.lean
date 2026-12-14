/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Dynamics.Flow
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Circle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Checks: the cup-length bound for flows is sharp on the circle

A flow on a nonempty compact space with a continuous Lyapunov function, strictly decreasing along
every nonconstant orbit, has at least `cl + 1` rest points, where `cl` is the cup length of
Alexander–Spanier cohomology (`Flow.cupLength_add_one_le_encard`). This file checks that the bound
is attained on the circle, by the gradient flow of the height function.

The circle `S¹ ⊂ ℂ` has cup length one in real cohomology: its angle class is nonzero, and it is
the union of two compact contractible arcs (`TauCeti.AlexanderSpanier.cupLength_addCircle`).

The **height flow** (`TauCeti.Examples.CircleHeightFlow.heightFlow`) moves `z ∈ S¹` by the real
Möbius transformations

`φ_t(z) = ((eᵗ + 1) z + (eᵗ - 1)) / ((eᵗ - 1) z + (eᵗ + 1))`,

the Möbius action of the hyperbolic matrices `[[cosh (t/2), sinh (t/2)], [sinh (t/2), cosh (t/2)]]`,
a one-parameter group of automorphisms of the unit disc fixing `±1`. Its velocity at `w = φ_t(z)`
is `1 - (Re w) w` (`hasDerivAt_heightFlow`), the orthogonal projection to the tangent line `i ℝ w`
of the gradient `1` of the height `Re : ℂ → ℝ`. So it is the gradient flow of the height function
`Re z` of the circle: in the angle `z = e^{iθ}` it reads `θ' = -sin θ`, the derivative of `cos θ`.

* Its rest points are exactly `1` and `-1`, the maximum and the minimum of the height
  (`setOf_forall_heightFlow_eq_self`).
* The height strictly increases along every nonconstant orbit (`re_lt_re_heightFlow`), so `-Re` is
  a continuous Lyapunov function and the bound applies.
* Hence `cl(S¹) + 1 = 1 + 1 = 2` is exactly the number of rest points
  (`cupLength_add_one_eq_encard_heightFlow`).

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open Complex Set TauCeti.AlexanderSpanier

namespace TauCeti.Examples.CircleHeightFlow

/-- The real Möbius transformation `z ↦ ((s + 1) z + (s - 1)) / ((s - 1) z + (s + 1))` with
`s = eᵗ`, which carries the unit circle to itself. -/
private def mob (t : ℝ) (z : ℂ) : ℂ :=
  (((Real.exp t : ℂ) + 1) * z + ((Real.exp t : ℂ) - 1)) /
    (((Real.exp t : ℂ) - 1) * z + ((Real.exp t : ℂ) + 1))

private lemma mob_apply (t : ℝ) (z : ℂ) :
    mob t z = (((Real.exp t : ℂ) + 1) * z + ((Real.exp t : ℂ) - 1)) /
      (((Real.exp t : ℂ) - 1) * z + ((Real.exp t : ℂ) + 1)) :=
  (rfl)

/-- On the unit circle, `(s - 1) z + (s + 1) ≠ 0` for `s > 0`, since `|s - 1| < s + 1`. -/
private lemma den_ne_zero {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : normSq z = 1) :
    ((s : ℂ) - 1) * z + ((s : ℂ) + 1) ≠ 0 := by
  intro h
  have h₁ : (s - 1) * z.re + (s + 1) = 0 := by simpa using congrArg re h
  have h₂ : (s - 1) * z.im = 0 := by simpa using congrArg im h
  rw [normSq_apply] at hz
  rcases mul_eq_zero.1 h₂ with h₃ | h₃
  · rw [h₃, zero_mul, zero_add] at h₁
    linarith
  · rw [h₃, mul_zero, add_zero, mul_self_eq_one_iff] at hz
    rcases hz with hz | hz <;> rw [hz] at h₁ <;> linarith

/-- On the unit circle, the numerator and denominator of `mob t z` have the same norm. -/
private lemma normSq_num_eq_normSq_den (s : ℝ) {z : ℂ} (hz : normSq z = 1) :
    normSq (((s : ℂ) + 1) * z + ((s : ℂ) - 1)) = normSq (((s : ℂ) - 1) * z + ((s : ℂ) + 1)) := by
  rw [normSq_apply] at hz
  simp only [normSq_apply, add_re, mul_re, add_im, mul_im, sub_re, sub_im, ofReal_re, ofReal_im,
    one_re, one_im]
  linear_combination (4 * s) * hz

/-- The transformation `mob t` carries the unit circle to itself. -/
private lemma normSq_mob (t : ℝ) {z : ℂ} (hz : normSq z = 1) : normSq (mob t z) = 1 := by
  rw [mob, map_div₀, normSq_num_eq_normSq_den _ hz,
    div_self (normSq_eq_zero.not.2 (den_ne_zero (Real.exp_pos t) hz))]

/-- At time `0` the transformation `mob 0` is the identity. -/
private lemma mob_zero (z : ℂ) : mob 0 z = z := by
  rw [mob_apply, Real.exp_zero, ofReal_one]
  ring

/-- The transformations `mob t` form a one-parameter group on the unit circle. -/
private lemma mob_add (s t : ℝ) {z : ℂ} (hz : normSq z = 1) :
    mob (s + t) z = mob s (mob t z) := by
  have hD := den_ne_zero (Real.exp_pos t) hz
  -- Composing two Möbius transformations multiplies their matrices.
  have hnum : ((Real.exp s : ℂ) + 1) * mob t z + ((Real.exp s : ℂ) - 1) =
      2 * (((Real.exp s : ℂ) * Real.exp t + 1) * z + ((Real.exp s : ℂ) * Real.exp t - 1)) /
        (((Real.exp t : ℂ) - 1) * z + ((Real.exp t : ℂ) + 1)) := by
    rw [eq_div_iff hD, add_mul, mul_assoc, mob_apply t, div_mul_cancel₀ _ hD]
    ring
  have hden : ((Real.exp s : ℂ) - 1) * mob t z + ((Real.exp s : ℂ) + 1) =
      2 * (((Real.exp s : ℂ) * Real.exp t - 1) * z + ((Real.exp s : ℂ) * Real.exp t + 1)) /
        (((Real.exp t : ℂ) - 1) * z + ((Real.exp t : ℂ) + 1)) := by
    rw [eq_div_iff hD, add_mul, mul_assoc, mob_apply t, div_mul_cancel₀ _ hD]
    ring
  rw [mob_apply s, hnum, hden, div_div_div_cancel_right₀ hD, mul_div_mul_left _ _ two_ne_zero,
    mob_apply, Real.exp_add, ofReal_mul]

/-- The **height flow** of the circle `S¹ ⊂ ℂ`, by the real Möbius transformations
`φ_t(z) = ((eᵗ + 1) z + (eᵗ - 1)) / ((eᵗ - 1) z + (eᵗ + 1))`: the gradient flow of the height
`Re z` (`TauCeti.Examples.CircleHeightFlow.hasDerivAt_heightFlow`). -/
def heightFlow : Flow ℝ Circle where
  toFun t z := ⟨mob t z, mem_sphere_zero_iff_norm.2 <|
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
      rw [← normSq_eq_norm_sq, normSq_mob t (Circle.normSq_coe z)]⟩
  cont' := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_) _
    exact den_ne_zero (Real.exp_pos x.1) (Circle.normSq_coe x.2)
  map_add' s t z := Circle.ext (mob_add s t (Circle.normSq_coe z))
  map_zero' z := Circle.ext (mob_zero z)

/-- The explicit formula of the height flow. -/
theorem coe_heightFlow (t : ℝ) (z : Circle) :
    (heightFlow t z : ℂ) = (((Real.exp t : ℂ) + 1) * z + ((Real.exp t : ℂ) - 1)) /
      (((Real.exp t : ℂ) - 1) * z + ((Real.exp t : ℂ) + 1)) :=
  (rfl)

/-- **The height flow is the gradient flow of the height.** Its velocity at `w = φ_t(z)` is
`1 - (Re w) w`, the orthogonal projection to the tangent line `i ℝ w` of the circle of the
gradient `1` of the height `Re : ℂ → ℝ`. -/
theorem hasDerivAt_heightFlow (t : ℝ) (z : Circle) :
    HasDerivAt (fun s ↦ (heightFlow s z : ℂ))
      (1 - ((heightFlow t z : ℂ).re : ℂ) * heightFlow t z) t := by
  have he : HasDerivAt (fun s : ℝ ↦ (Real.exp s : ℂ)) (Real.exp t : ℂ) t :=
    (Real.hasDerivAt_exp t).ofReal_comp
  have hd := den_ne_zero (Real.exp_pos t) (Circle.normSq_coe z)
  have h := (((he.add_const 1).mul_const (z : ℂ)).add (he.sub_const 1)).fun_div
    (((he.sub_const 1).mul_const (z : ℂ)).add (he.add_const 1)) hd
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, coe_heightFlow]
  -- On the unit circle `1 - (Re w) w = (1 - w²) / 2`, which is the derivative of the quotient.
  have hw : ((heightFlow t z : ℂ).re : ℂ) * heightFlow t z =
      ((heightFlow t z : ℂ) ^ 2 + 1) / 2 := by
    have h₁ := Circle.normSq_coe (heightFlow t z)
    rw [normSq_apply] at h₁
    apply Complex.ext
    · simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, div_ofNat_re, add_re, one_re,
        sq]
      linear_combination (1 / 2 : ℝ) * h₁
    · simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, div_ofNat_im, add_im, one_im,
        sq]
      ring
  simp only [Pi.add_apply]
  have hd₂ := pow_ne_zero 2 hd
  rw [hw, coe_heightFlow, div_pow, div_add_one hd₂, div_div,
    one_sub_div (mul_ne_zero hd₂ two_ne_zero), div_eq_div_iff hd₂ (mul_ne_zero hd₂ two_ne_zero)]
  ring

/-- **The rest points of the height flow** are its two critical points, the maximum `1` and the
minimum `-1` of the height. -/
theorem setOf_forall_heightFlow_eq_self : {z : Circle | ∀ t, heightFlow t z = z} = {1, -1} := by
  ext z
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    -- At time `log 2`, `z = (3 z + 1) / (z + 3)`, so `z² = 1`.
    have h₂ := congrArg ((↑) : Circle → ℂ) (h (Real.log 2))
    have hd := den_ne_zero (Real.exp_pos (Real.log 2)) (Circle.normSq_coe z)
    rw [coe_heightFlow, div_eq_iff hd, Real.exp_log two_pos] at h₂
    have hz : (z : ℂ) * z = 1 := by push_cast at h₂; linear_combination -h₂
    rcases mul_self_eq_one_iff.1 hz with hz | hz
    · exact Or.inl (Circle.ext (by simpa using hz))
    · exact Or.inr (Circle.ext (by simpa using hz))
  · rintro (rfl | rfl) t <;> apply Circle.ext <;> rw [coe_heightFlow]
    · have hd := den_ne_zero (Real.exp_pos t) (Circle.normSq_coe 1)
      rw [Circle.coe_one] at hd ⊢
      rw [div_eq_one_iff_eq hd]
      ring
    · have hd := den_ne_zero (Real.exp_pos t) (Circle.normSq_coe (-1))
      rw [Circle.coe_neg, Circle.coe_one] at hd ⊢
      rw [div_eq_iff hd]
      ring

/-- **The height increases along the height flow.** On every orbit that moves by time `t > 0`, the
height `Re z` strictly increases, so `-Re` is a continuous Lyapunov function of the height flow. -/
theorem re_lt_re_heightFlow {t : ℝ} (ht : 0 < t) {z : Circle} (hz : heightFlow t z ≠ z) :
    (z : ℂ).re < (heightFlow t z : ℂ).re := by
  -- `z ≠ ±1`, as these are rest points, so `Im z ≠ 0`.
  have him : (z : ℂ).im ≠ 0 := by
    intro h0
    have h₁ := Circle.normSq_coe z
    rw [normSq_apply, h0, mul_zero, add_zero, mul_self_eq_one_iff] at h₁
    have hrest : z ∈ {z : Circle | ∀ t, heightFlow t z = z} := by
      rw [setOf_forall_heightFlow_eq_self]
      rcases h₁ with h₁ | h₁
      · exact Or.inl (Circle.ext (Complex.ext (by simpa using h₁) (by simpa using h0)))
      · exact Or.inr (Circle.ext (Complex.ext (by simpa using h₁) (by simpa using h0)))
    exact hz (hrest t)
  have hd := den_ne_zero (Real.exp_pos t) (Circle.normSq_coe z)
  have h₁ := Circle.normSq_coe z
  rw [normSq_apply] at h₁
  have hs : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
  set s := Real.exp t
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  -- `Re φ_t(z) - Re z = 2 (s² - 1) y² / |(s - 1) z + (s + 1)|²`.
  have key : ((s + 1) * x + (s - 1)) * ((s - 1) * x + (s + 1)) + (s + 1) * y * ((s - 1) * y) -
      x * (((s - 1) * x + (s + 1)) * ((s - 1) * x + (s + 1)) + (s - 1) * y * ((s - 1) * y)) =
      2 * (s ^ 2 - 1) * y ^ 2 := by
    linear_combination (-((s ^ 2 - 1) + (s - 1) ^ 2 * x)) * h₁
  rw [coe_heightFlow, div_re, ← add_div, lt_div_iff₀ (normSq_pos.2 hd)]
  simp only [normSq_apply, add_re, mul_re, add_im, mul_im, sub_re, sub_im, ofReal_re, ofReal_im,
    one_re, one_im]
  have : 0 < 2 * (s ^ 2 - 1) * y ^ 2 := by
    have : 1 < s ^ 2 := one_lt_pow₀ hs two_ne_zero
    positivity
  nlinarith

/-- **The cup-length bound is sharp on the circle.** The height flow has exactly
`cl(S¹) + 1 = 2` rest points, the least number `Flow.cupLength_add_one_le_encard` allows for a flow
on the circle with a Lyapunov function, here `-Re` (`re_lt_re_heightFlow`). -/
theorem cupLength_add_one_eq_encard_heightFlow (R : Type*) [CommRing R] [Algebra R ℝ] :
    cupLength R Circle ℝ + 1 = {z : Circle | ∀ t, heightFlow t z = z}.encard := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [setOf_forall_heightFlow_eq_self, encard_pair (Circle.neg_ne_self 1).symm,
    ← AddCircle.homeomorphCircle'.cupLength_eq R ℝ, cupLength_addCircle R, one_add_one_eq_two]

end TauCeti.Examples.CircleHeightFlow
