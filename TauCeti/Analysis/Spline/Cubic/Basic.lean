/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Calculus.IteratedDeriv.Within
public import TauCeti.Analysis.Calculus.Deriv.Polynomial
public import TauCeti.Order.Fin.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Cubic splines, the class `K²` and end conditions

A cubic spline on increasing breakpoints `x 0 < x 1 < ⋯ < x n` is a function of class `C²` on
`[x 0, x n]` that is a cubic polynomial on each `[x i, x (i + 1)]` (Stoer–Bulirsch, (2.4.1.1)).
The class `K²[a, b]` consists of the functions with absolutely continuous derivative and square
integrable second derivative on `[a, b]`, and the bending energy of `f` is `∫_a^b f''²`
(Stoer–Bulirsch, (2.4.1.3)). Derivatives on `[a, b]` are taken within `[a, b]`, so that the
values of a function outside `[a, b]` do not matter. The three classical end conditions are the
natural, the periodic and the complete one (Stoer–Bulirsch, (2.4.1.2)).

On each piece `[x i, x (i + 1)]` the first and second derivatives of a cubic spline within
`[x 0, x n]`, including their values at the breakpoints, are those of the cubic polynomial of
that piece.

## Main definitions

* `TauCeti.IsCubicSpline x s`: `s` is a cubic spline on the breakpoints `x`.
* `TauCeti.IsK2 a b f`: `f` lies in the class `K²[a, b]`.
* `TauCeti.bendingEnergy a b f`: the bending energy `∫_a^b f''²`.
* `TauCeti.EndCondition`, `TauCeti.EndCondition.Holds`: the natural, periodic and complete end
  conditions.

## Main statements

* `TauCeti.IsCubicSpline.eqOn_derivWithin`, `TauCeti.IsCubicSpline.eqOn_iteratedDerivWithin_two`:
  the derivatives of a cubic spline on a piece are those of its polynomial.
* `TauCeti.IsCubicSpline.iteratedDeriv_three_eq`: inside a piece the third derivative is the
  slope of the second derivative across the piece.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §2.4.1, pp. 97–100.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped Interval Topology

namespace TauCeti

variable {n : ℕ}

/-- A cubic spline on the breakpoints `x`: of class `C²` on `[x 0, x n]` and a cubic polynomial
on each `[x i, x (i + 1)]`. -/
def IsCubicSpline (x : Fin (n + 1) → ℝ) (s : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 s (Icc (x 0) (x (Fin.last n))) ∧
    ∀ i : Fin n, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      ∀ y ∈ Icc (x i.castSucc) (x i.succ), s y = p.eval y

/-- The defining property of `IsCubicSpline`. -/
theorem isCubicSpline_iff {x : Fin (n + 1) → ℝ} {s : ℝ → ℝ} :
    IsCubicSpline x s ↔ ContDiffOn ℝ 2 s (Icc (x 0) (x (Fin.last n))) ∧
      ∀ i : Fin n, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
        ∀ y ∈ Icc (x i.castSucc) (x i.succ), s y = p.eval y :=
  (Iff.rfl)

/-- A cubic spline is of class `C²` on `[x 0, x n]`. -/
theorem IsCubicSpline.contDiffOn {x : Fin (n + 1) → ℝ} {s : ℝ → ℝ} (hs : IsCubicSpline x s) :
    ContDiffOn ℝ 2 s (Icc (x 0) (x (Fin.last n))) :=
  hs.1

/-- A cubic spline is a cubic polynomial on each piece. -/
theorem IsCubicSpline.exists_eq_eval {x : Fin (n + 1) → ℝ} {s : ℝ → ℝ} (hs : IsCubicSpline x s)
    (i : Fin n) : ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      ∀ y ∈ Icc (x i.castSucc) (x i.succ), s y = p.eval y :=
  hs.2 i

/-- The class `K²[a, b]`: `f'` absolutely continuous and `f''` square integrable. -/
structure IsK2 (a b : ℝ) (f : ℝ → ℝ) : Prop where
  /-- `f` is continuously differentiable on `[a, b]`. -/
  contDiffOn : ContDiffOn ℝ 1 f (Icc a b)
  /-- The derivative of `f` within `[a, b]` is absolutely continuous on `[a, b]`. -/
  absolutelyContinuous : AbsolutelyContinuousOnInterval (derivWithin f (Icc a b)) a b
  /-- The second derivative of `f` is square integrable on `[a, b]`. -/
  intervalIntegrable_sq :
    IntervalIntegrable (fun y => deriv (derivWithin f (Icc a b)) y ^ 2) volume a b

/-- The bending energy `∫_a^b f''²`. -/
noncomputable def bendingEnergy (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ y in a..b, deriv (derivWithin f (Icc a b)) y ^ 2

/-- The defining formula of `bendingEnergy`. -/
theorem bendingEnergy_def (a b : ℝ) (f : ℝ → ℝ) :
    bendingEnergy a b f = ∫ y in a..b, deriv (derivWithin f (Icc a b)) y ^ 2 := (rfl)

/-- Bending energy is nonnegative on an ordered interval. -/
theorem bendingEnergy_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    0 ≤ bendingEnergy a b f := by
  rw [bendingEnergy_def]
  exact intervalIntegral.integral_nonneg hab fun y _ => sq_nonneg _

/-- The bending energy of a `C²` function is the integral of the square of its second derivative
within `[a, b]`. -/
theorem bendingEnergy_eq_integral {a b : ℝ} {s : ℝ → ℝ} (hab : a < b)
    (hs : ContDiffOn ℝ 2 s (Icc a b)) :
    bendingEnergy a b s = ∫ y in a..b, iteratedDerivWithin 2 s (Icc a b) y ^ 2 := by
  rw [bendingEnergy_def]
  refine intervalIntegral.integral_congr_Ioo_of_le hab.le fun y hyo => ?_
  have hd := hs.hasDerivAt_iteratedDerivWithin (k := 1) (by norm_num)
    (Icc_mem_nhds hyo.1 hyo.2)
  simpa only [iteratedDerivWithin_one] using congrArg (fun z : ℝ => z ^ 2) hd.deriv

end TauCeti

/-- A twice continuously differentiable function on a nondegenerate compact interval belongs to
`K²`: its first derivative is absolutely continuous and its second derivative is square
integrable. -/
theorem ContDiffOn.isK2 {a b : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hab : a < b) : TauCeti.IsK2 a b f := by
  refine ⟨hf.of_le (by norm_num), ?_, ?_⟩
  · exact ((hf.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)).mono
      (uIcc_of_le hab.le).subset).absolutelyContinuousOnInterval
  · have hc := hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)
    refine ((hc.pow 2).mono (uIcc_of_le hab.le).subset).intervalIntegrable.congr_uIoo ?_
    rw [uIoo_of_lt hab]
    intro y hyo
    have hd := hf.hasDerivAt_iteratedDerivWithin (k := 1) (by norm_num)
      (Icc_mem_nhds hyo.1 hyo.2)
    simpa only [iteratedDerivWithin_one, Pi.pow_apply] using
      congrArg (fun z : ℝ => z ^ 2) hd.deriv.symm

namespace TauCeti

/-- The three end conditions of cubic spline interpolation. -/
inductive EndCondition
  /-- The natural end condition `s''(a) = s''(b) = 0`. -/
  | natural
  /-- The periodic end condition `s'(a) = s'(b)`, `s''(a) = s''(b)`. -/
  | periodic
  /-- The complete end condition `s'(a) = α`, `s'(b) = β`. -/
  | complete (α β : ℝ)

/-- Satisfaction of an end condition by `s`, with derivatives taken within `[a, b]`. -/
def EndCondition.Holds (a b : ℝ) (s : ℝ → ℝ) : EndCondition → Prop
  | .natural =>
    iteratedDerivWithin 2 s (Icc a b) a = 0 ∧ iteratedDerivWithin 2 s (Icc a b) b = 0
  | .periodic =>
    derivWithin s (Icc a b) a = derivWithin s (Icc a b) b ∧
      iteratedDerivWithin 2 s (Icc a b) a = iteratedDerivWithin 2 s (Icc a b) b
  | .complete α β => derivWithin s (Icc a b) a = α ∧ derivWithin s (Icc a b) b = β

/-- The natural end condition. -/
@[simp]
theorem EndCondition.holds_natural {a b : ℝ} {s : ℝ → ℝ} :
    EndCondition.natural.Holds a b s ↔
      iteratedDerivWithin 2 s (Icc a b) a = 0 ∧ iteratedDerivWithin 2 s (Icc a b) b = 0 :=
  (Iff.rfl)

/-- The periodic end condition. -/
@[simp]
theorem EndCondition.holds_periodic {a b : ℝ} {s : ℝ → ℝ} :
    EndCondition.periodic.Holds a b s ↔
      derivWithin s (Icc a b) a = derivWithin s (Icc a b) b ∧
        iteratedDerivWithin 2 s (Icc a b) a = iteratedDerivWithin 2 s (Icc a b) b :=
  (Iff.rfl)

/-- The complete end condition. -/
@[simp]
theorem EndCondition.holds_complete {a b α β : ℝ} {s : ℝ → ℝ} :
    (EndCondition.complete α β).Holds a b s ↔
      derivWithin s (Icc a b) a = α ∧ derivWithin s (Icc a b) b = β :=
  (Iff.rfl)

variable {n : ℕ} {x : Fin (n + 1) → ℝ} {s : ℝ → ℝ}

/-- On a piece, the derivative of a cubic spline within `[x 0, x n]` is the derivative of the
polynomial of the piece. -/
theorem IsCubicSpline.eqOn_derivWithin (hx : StrictMono x) (hs : IsCubicSpline x s) (i : Fin n)
    {p : ℝ[X]} (hp : ∀ y ∈ Icc (x i.castSucc) (x i.succ), s y = p.eval y) :
    EqOn (derivWithin s (Icc (x 0) (x (Fin.last n)))) (fun y => p.derivative.eval y)
      (Icc (x i.castSucc) (x i.succ)) := fun y hy =>
  derivWithin_eq_eval_derivative_of_eqOn (hx.monotone.Icc_castSucc_succ_subset i)
    (uniqueDiffOn_Icc (hx i.castSucc_lt_succ) y hy) hy
    ((hs.1.differentiableOn (by norm_num)) y (hx.monotone.Icc_castSucc_succ_subset i hy)) hp

/-- On a piece, the second derivative of a cubic spline within `[x 0, x n]` is the second
derivative of the polynomial of the piece. -/
theorem IsCubicSpline.eqOn_iteratedDerivWithin_two (hx : StrictMono x) (hs : IsCubicSpline x s)
    (i : Fin n) {p : ℝ[X]} (hp : ∀ y ∈ Icc (x i.castSucc) (x i.succ), s y = p.eval y) :
    EqOn (iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))))
      (fun y => p.derivative.derivative.eval y) (Icc (x i.castSucc) (x i.succ)) := by
  intro y hy
  have hsub := hx.monotone.Icc_castSucc_succ_subset i
  have hab : x 0 < x (Fin.last n) :=
    hx.zero_lt_last (Nat.zero_lt_of_lt i.isLt)
  have hd : DifferentiableOn ℝ (derivWithin s (Icc (x 0) (x (Fin.last n))))
      (Icc (x 0) (x (Fin.last n))) :=
    (hs.1.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)).differentiableOn
      (by norm_num)
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
  exact derivWithin_eq_eval_derivative_of_eqOn hsub (uniqueDiffOn_Icc (hx i.castSucc_lt_succ) y hy)
    hy (hd y (hsub hy)) (hs.eqOn_derivWithin hx i hp)

/-- In the interior of a piece, the third derivative of a cubic spline is the slope of its second
derivative within `[x 0, x n]` across the piece. -/
theorem IsCubicSpline.iteratedDeriv_three_eq (hx : StrictMono x) (hs : IsCubicSpline x s)
    (i : Fin n) {y : ℝ} (hy : y ∈ Ioo (x i.castSucc) (x i.succ)) :
    iteratedDeriv 3 s y =
      (iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x i.succ) -
        iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))) (x i.castSucc)) /
        (x i.succ - x i.castSucc) := by
  obtain ⟨p, hp3, hp⟩ := hs.exists_eq_eval i
  have hi := hx i.castSucc_lt_succ
  have hev : s =ᶠ[𝓝 y] fun z ↦ p.eval z :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hy.1 hy.2) hp
  rw [hev.iteratedDeriv_eq, hs.eqOn_iteratedDerivWithin_two hx i hp (right_mem_Icc.2 hi.le),
    hs.eqOn_iteratedDerivWithin_two hx i hp (left_mem_Icc.2 hi.le)]
  have hd (q : ℝ[X]) : deriv (fun z ↦ q.eval z) = fun z ↦ q.derivative.eval z :=
    funext fun z ↦ q.deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd]
  have hdeg : p.derivative.derivative.natDegree ≤ 1 := by
    have := natDegree_derivative_le p
    have := natDegree_derivative_le p.derivative
    omega
  obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
  rw [hab]
  simp only [derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one, add_zero,
    eval_add, eval_mul, eval_C, eval_X]
  field_simp [sub_ne_zero.2 hi.ne']
  ring

end TauCeti
