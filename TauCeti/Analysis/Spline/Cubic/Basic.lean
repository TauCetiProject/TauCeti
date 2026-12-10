/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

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

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  §2.4.1, pp. 97–100.
-/

public section

open MeasureTheory Polynomial Set

namespace TauCeti

section Definitions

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

/-- The three end conditions of cubic spline interpolation. -/
inductive EndCondition
  /-- The natural end condition `s''(a) = s''(b) = 0`. -/
  | natural
  /-- The periodic end condition `s'(a) = s'(b)`, `s''(a) = s''(b)`. -/
  | periodic
  /-- The complete end condition `s'(a) = α`, `s'(b) = β`. -/
  | complete (α β : ℝ)

/-- The end condition `e` for `s` on `[a, b]`. -/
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

end Definitions

/-- If `g` is differentiable within `[a, b]` at `y` and agrees with a polynomial `P` on a
nondegenerate interval `[c, d] ⊆ [a, b]` containing `y`, then its derivative within `[a, b]` at
`y` is `P' y`. -/
theorem derivWithin_Icc_eq_eval_derivative {a b c d y : ℝ} {g : ℝ → ℝ} {P : ℝ[X]} (hcd : c < d)
    (hsub : Icc c d ⊆ Icc a b) (hy : y ∈ Icc c d)
    (hg : DifferentiableWithinAt ℝ g (Icc a b) y) (hgP : EqOn g (fun z => P.eval z) (Icc c d)) :
    derivWithin g (Icc a b) y = P.derivative.eval y := by
  have hu := uniqueDiffOn_Icc hcd y hy
  rw [← derivWithin_subset hsub hu hg, derivWithin_congr hgP (hgP hy),
    P.differentiableAt.derivWithin hu, Polynomial.deriv]

variable {n : ℕ} {x : Fin (n + 1) → ℝ} {s : ℝ → ℝ}

/-- Every piece `[x i, x (i + 1)]` lies in `[x 0, x n]`. -/
theorem Icc_castSucc_succ_subset (hx : Monotone x) (i : Fin n) :
    Icc (x i.castSucc) (x i.succ) ⊆ Icc (x 0) (x (Fin.last n)) :=
  Icc_subset_Icc (hx (Fin.zero_le _)) (hx (Fin.le_last _))

/-- On a piece, the derivative of a cubic spline within `[x 0, x n]` is the derivative of the
polynomial of the piece. -/
theorem IsCubicSpline.eqOn_derivWithin (hx : StrictMono x) (hs : IsCubicSpline x s) (i : Fin n)
    {p : ℝ[X]} (hp : ∀ y ∈ Icc (x i.castSucc) (x i.succ), s y = p.eval y) :
    EqOn (derivWithin s (Icc (x 0) (x (Fin.last n)))) (fun y => p.derivative.eval y)
      (Icc (x i.castSucc) (x i.succ)) := fun y hy =>
  derivWithin_Icc_eq_eval_derivative (hx i.castSucc_lt_succ)
    (Icc_castSucc_succ_subset hx.monotone i) hy
    ((hs.1.differentiableOn (by norm_num)) y (Icc_castSucc_succ_subset hx.monotone i hy)) hp

/-- On a piece, the second derivative of a cubic spline within `[x 0, x n]` is the second
derivative of the polynomial of the piece. -/
theorem IsCubicSpline.eqOn_iteratedDerivWithin_two (hx : StrictMono x) (hs : IsCubicSpline x s)
    (i : Fin n) {p : ℝ[X]} (hp : ∀ y ∈ Icc (x i.castSucc) (x i.succ), s y = p.eval y) :
    EqOn (iteratedDerivWithin 2 s (Icc (x 0) (x (Fin.last n))))
      (fun y => p.derivative.derivative.eval y) (Icc (x i.castSucc) (x i.succ)) := by
  intro y hy
  have hsub := Icc_castSucc_succ_subset hx.monotone i
  have hab : x 0 < x (Fin.last n) :=
    (hx.monotone (Fin.zero_le _)).trans_lt
      ((hx i.castSucc_lt_succ).trans_le (hx.monotone (Fin.le_last _)))
  have hd : DifferentiableOn ℝ (derivWithin s (Icc (x 0) (x (Fin.last n))))
      (Icc (x 0) (x (Fin.last n))) :=
    (hs.1.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)).differentiableOn
      (by norm_num)
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
  exact derivWithin_Icc_eq_eval_derivative (hx i.castSucc_lt_succ) hsub hy (hd y (hsub hy))
    (hs.eqOn_derivWithin hx i hp)

end TauCeti
