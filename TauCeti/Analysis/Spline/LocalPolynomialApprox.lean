/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.Analysis.SpecialFunctions.Integrals.Monomial
import TauCeti.Data.ENNReal.Inv
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Triangle
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Taylor representation and local polynomial approximation in `Lᵖ`

`TauCeti.taylorRep m a d u` is Taylor's formula of order `m` at `a` with integral remainder,
representing `W^{m,p}[a, b]` for `m ≥ 1` and `u ∈ Lᵖ[a, b]`; `TauCeti.taylorRepPoly m a d` is its
Taylor polynomial of degree `< m`. By Schur's test (`TauCeti.eLpNorm_lintegral_mul_le`) on
`1_{s ≤ x} (x - s) ^ (m - 1) / (m - 1)!`, for all `1 ≤ m` and `1 ≤ p ≤ ∞` we obtain the sharp bound
`‖taylorRep m α d u - (taylorRepPoly m α d).eval‖_{Lᵖ[α, β]} ≤ ((β - α) ^ m / m !) * ‖u‖_{Lᵖ[α, β]}`
(attained at `p = ∞` by `x ↦ (x - α) ^ m`), together with basepoint shifting, an integral
recurrence via Fubini's theorem on a triangle, pointwise and almost-everywhere derivatives, and
local polynomial approximation in `Lᵖ[α, β]` for all lower derivatives `r < m` with no
integrability hypotheses.

## Main declarations

* `TauCeti.taylorRep`, `TauCeti.taylorRepPoly`, `TauCeti.taylorRep_changeBase`,
  `TauCeti.continuousOn_taylorRep`, `TauCeti.taylorRep_succ_eq_integral`,
  `TauCeti.hasDerivAt_taylorRep`, `TauCeti.iteratedDeriv_taylorRep_of_mem_Ioo`,
  `TauCeti.iteratedDeriv_taylorRep_ae_eq`, `TauCeti.eLpNorm_taylorRep_sub_taylorRepPoly_le`,
  `TauCeti.eLpNorm_taylorRep_sub_taylorRepPoly_changeBase_le`,
  `TauCeti.exists_polynomial_eLpNorm_taylorRep_sub_le`,
  `TauCeti.exists_polynomial_eLpNorm_iteratedDeriv_taylorRep_sub_le`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Ch. 7, (7.12).
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge Univ. Press, 2007, Ch. 6.
-/

public section

noncomputable section

open Polynomial Set Filter Topology MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-! ### Taylor representation and its polynomial part -/

/-- Taylor's formula of order `m` with integral remainder at `a`. -/
def taylorRep (m : ℕ) (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, d j * (x - a) ^ j / j.factorial +
    ∫ s in a..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s

/-- The polynomial part of `taylorRep m a d u`, of degree `< m` when `1 ≤ m`. -/
def taylorRepPoly (m : ℕ) (a : ℝ) (d : ℕ → ℝ) : ℝ[X] :=
  open scoped Classical in
  Polynomial.taylor (-a) (Polynomial.ofFn m fun j => d j / j.val.factorial)

/-- Unfolding `taylorRep`. -/
theorem taylorRep_def (m : ℕ) (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    taylorRep m a d u x = ∑ j ∈ Finset.range m, d j * (x - a) ^ j / j.factorial +
      ∫ s in a..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s := (rfl)

/-- Evaluating `taylorRepPoly m a d` at `x` gives the polynomial sum in `taylorRep`. -/
@[simp] theorem taylorRepPoly_eval (m : ℕ) (a : ℝ) (d : ℕ → ℝ) (x : ℝ) :
    (taylorRepPoly m a d).eval x = ∑ j ∈ Finset.range m, d j * (x - a) ^ j / j.factorial := by
  open scoped Classical in
  rw [taylorRepPoly, Polynomial.taylor_eval, Polynomial.eval_ofFn, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ => by rw [sub_eq_add_neg]; ring

/-- The degree of `taylorRepPoly m a d` is strictly less than `m`. -/
theorem degree_taylorRepPoly_lt (m : ℕ) (a : ℝ) (d : ℕ → ℝ) : (taylorRepPoly m a d).degree < m := by
  open scoped Classical in
  rw [taylorRepPoly, Polynomial.degree_taylor]
  exact Polynomial.ofFn_degree_lt _

/-- The natural degree of `taylorRepPoly m a d` is at most `m - 1`. -/
theorem natDegree_taylorRepPoly_le (m : ℕ) (a : ℝ) (d : ℕ → ℝ) :
    (taylorRepPoly m a d).natDegree ≤ m - 1 := by
  open scoped Classical in
  rw [taylorRepPoly, Polynomial.natDegree_taylor]
  exact Polynomial.natDegree_ofFn_le_sub_one _

/-- For `1 ≤ m`, the natural degree of `taylorRepPoly m a d` is strictly less than `m`. -/
theorem natDegree_taylorRepPoly_lt {m : ℕ} (hm : 1 ≤ m) (a : ℝ) (d : ℕ → ℝ) :
    (taylorRepPoly m a d).natDegree < m := by
  open scoped Classical in
  rw [taylorRepPoly, Polynomial.natDegree_taylor]
  exact Polynomial.ofFn_natDegree_lt hm _

/-- Subtracting `taylorRepPoly` from `taylorRep` isolates the integral remainder. -/
theorem taylorRep_sub_taylorRepPoly_eval (m : ℕ) (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    taylorRep m a d u x - (taylorRepPoly m a d).eval x =
      ∫ s in a..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s := by
  rw [taylorRep_def, taylorRepPoly_eval, add_sub_cancel_left]

/-- With zero top derivative, `taylorRep` equals the evaluation of `taylorRepPoly`. -/
@[simp] theorem taylorRep_zero_deriv (m : ℕ) (a : ℝ) (d : ℕ → ℝ) (x : ℝ) :
    taylorRep m a d 0 x = (taylorRepPoly m a d).eval x := by simp [taylorRep_def]

/-- For `1 ≤ m`, `taylorRep m a d u` evaluates to `d 0` at its basepoint `a`. -/
@[simp] theorem taylorRep_self {m : ℕ} (hm : 1 ≤ m) (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) :
    taylorRep m a d u a = d 0 := by
  rw [taylorRep_def, intervalIntegral.integral_same, add_zero, Finset.sum_eq_single 0
    (fun _ _ hj => by simp [zero_pow hj]) fun h0 => (h0 (Finset.mem_range.mpr hm)).elim]; simp

/-- Scaling both `d` and `u` scales `taylorRep` by the same scalar. -/
theorem taylorRep_smul (m : ℕ) (a r : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    taylorRep m a (r • d) (r • u) x = r * taylorRep m a d u x := by
  simp only [taylorRep_def, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  rw [← intervalIntegral.integral_const_mul]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
    (intervalIntegral.integral_congr fun _ _ => by ring)

/-- Additivity of `taylorRep` in `(d, u)` when both top derivatives are interval-integrable. -/
theorem taylorRep_add {m : ℕ} {a x : ℝ} {d₁ d₂ : ℕ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IntervalIntegrable u₁ volume a x) (hu₂ : IntervalIntegrable u₂ volume a x) :
    taylorRep m a (d₁ + d₂) (u₁ + u₂) x = taylorRep m a d₁ u₁ x + taylorRep m a d₂ u₂ x := by
  have hk : ContinuousOn (fun s : ℝ => (x - s) ^ (m - 1) / (m - 1).factorial) (uIcc a x) :=
    (by fun_prop : Continuous fun s : ℝ => (x - s) ^ (m - 1) / (m - 1).factorial).continuousOn
  simp only [taylorRep_def, Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    intervalIntegral.integral_add (hu₁.continuousOn_mul hk) (hu₂.continuousOn_mul hk)]
  ring

/-- Subtractivity of `taylorRep` in `(d, u)` when both top derivatives are interval-integrable. -/
theorem taylorRep_sub {m : ℕ} {a x : ℝ} {d₁ d₂ : ℕ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IntervalIntegrable u₁ volume a x) (hu₂ : IntervalIntegrable u₂ volume a x) :
    taylorRep m a (d₁ - d₂) (u₁ - u₂) x = taylorRep m a d₁ u₁ x - taylorRep m a d₂ u₂ x := by
  have hk : ContinuousOn (fun s : ℝ => (x - s) ^ (m - 1) / (m - 1).factorial) (uIcc a x) :=
    (by fun_prop : Continuous fun s : ℝ => (x - s) ^ (m - 1) / (m - 1).factorial).continuousOn
  simp only [taylorRep_def, Pi.sub_apply, sub_mul, sub_div, Finset.sum_sub_distrib, mul_sub,
    intervalIntegral.integral_sub (hu₁.continuousOn_mul hk) (hu₂.continuousOn_mul hk)]
  ring

/-- `taylorRep m a d u x` depends only on `d j` for `j < m` and on `u` a.e. on `uIoc a x`. -/
theorem taylorRep_congr_ae {m : ℕ} {a x : ℝ} {d₁ d₂ : ℕ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hd : ∀ j < m, d₁ j = d₂ j) (hu : u₁ =ᵐ[volume.restrict (uIoc a x)] u₂) :
    taylorRep m a d₁ u₁ x = taylorRep m a d₂ u₂ x :=
  congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => by rw [hd j (Finset.mem_range.mp hj)])
    (intervalIntegral.integral_congr_ae_restrict (hu.mono fun _ hs => by dsimp only; rw [hs]))

/-! ### Basepoint change, continuity, integral recurrence, and derivatives -/

private theorem taylorRepPoly_changeBase_sum (m : ℕ) (a c x : ℝ) (d : ℕ → ℝ) :
    ∑ r ∈ Finset.range m, (∑ k ∈ Finset.range (m - r), d (k + r) * (c - a) ^ k / k.factorial) *
        (x - c) ^ r / r.factorial = ∑ j ∈ Finset.range m, d j * (x - a) ^ j / j.factorial := by
  calc _ = ∑ r ∈ Finset.range m, ∑ k ∈ Finset.range (m - r),
          d (k + r) * ((x - c) ^ r / r.factorial * ((c - a) ^ k / k.factorial)) :=
        Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range (j + 1),
          d (j - r + r) * ((x - c) ^ r / r.factorial * ((c - a) ^ (j - r) / (j - r).factorial)) :=
        (Finset.sum_range_diag_flip m fun r k =>
          d (k + r) * ((x - c) ^ r / r.factorial * ((c - a) ^ k / k.factorial))).symm
    _ = ∑ j ∈ Finset.range m, d j * ∑ r ∈ Finset.range (j + 1),
          (x - c) ^ r / r.factorial * ((c - a) ^ (j - r) / (j - r).factorial) :=
        Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r hr => by
            rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
    _ = _ := Finset.sum_congr rfl fun _ _ => by
        rw [Nat.sum_range_pow_div_factorial_mul_pow_div_factorial, sub_add_sub_cancel]; ring

private theorem taylorRepRemainder_changeBase {m : ℕ} (hm : 1 ≤ m) {a c x : ℝ} {u : ℝ → ℝ}
    (hu₁ : IntervalIntegrable u volume a c) (hu₂ : IntervalIntegrable u volume c x) :
    (∑ r ∈ Finset.range m, (∫ s in a..c, (c - s) ^ (m - r - 1) / (m - r - 1).factorial * u s) *
        (x - c) ^ r / r.factorial) + ∫ s in c..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s =
      ∫ s in a..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hsum : ∑ r ∈ Finset.range (n + 1),
      (∫ s in a..c, (c - s) ^ (n + 1 - r - 1) / (n + 1 - r - 1).factorial * u s) *
        (x - c) ^ r / r.factorial = ∫ s in a..c, (x - s) ^ n / n.factorial * u s := by
    calc _ = ∑ r ∈ Finset.range (n + 1),
            ∫ s in a..c, (x - c) ^ r / r.factorial * ((c - s) ^ (n - r) / (n - r).factorial) *
              u s := Finset.sum_congr rfl fun r _ => by
          rw [mul_div_assoc, mul_comm _ ((x - c) ^ r / _), ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ => by
            rw [Nat.sub_right_comm, Nat.add_sub_cancel]; ring
      _ = ∫ s in a..c, ∑ r ∈ Finset.range (n + 1),
            (x - c) ^ r / r.factorial * ((c - s) ^ (n - r) / (n - r).factorial) * u s :=
          (intervalIntegral.integral_finsetSum fun r _ => hu₁.continuousOn_mul (by fun_prop :
            Continuous fun s : ℝ =>
              (x - c) ^ r / r.factorial * ((c - s) ^ (n - r) / (n - r).factorial)).continuousOn
            ).symm
      _ = ∫ s in a..c, (x - s) ^ n / n.factorial * u s :=
          intervalIntegral.integral_congr fun _ _ => by
            rw [← Finset.sum_mul, Nat.sum_range_pow_div_factorial_mul_pow_div_factorial,
              sub_add_sub_cancel]
  rw [Nat.add_sub_cancel, hsum]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hu₁.continuousOn_mul (by fun_prop : Continuous fun s : ℝ => (x - s) ^ n / n.factorial
      ).continuousOn)
    (hu₂.continuousOn_mul (by fun_prop : Continuous fun s : ℝ => (x - s) ^ n / n.factorial
      ).continuousOn)

/-- Shifting the basepoint of `taylorRep` from `a` to `c` preserves the function and its top
derivative `u`, with new Taylor coefficients `r ↦ taylorRep (m - r) a (fun k => d (k + r)) u c`. -/
theorem taylorRep_changeBase {m : ℕ} (hm : 1 ≤ m) {a c x : ℝ} {d : ℕ → ℝ} {u : ℝ → ℝ}
    (hu₁ : IntervalIntegrable u volume a c) (hu₂ : IntervalIntegrable u volume c x) :
    taylorRep m a d u x =
      taylorRep m c (fun r => taylorRep (m - r) a (fun k => d (k + r)) u c) u x := by
  symm; simp only [taylorRep_def, add_mul, add_div, Finset.sum_add_distrib]
  rw [add_assoc, taylorRepPoly_changeBase_sum, taylorRepRemainder_changeBase hm hu₁ hu₂]

private theorem continuousOn_taylorRemainder (n : ℕ) {a b : ℝ} {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a b) :
    ContinuousOn (fun x => ∫ s in a..x, (x - s) ^ n / n.factorial * u s) (uIcc a b) :=
  ContinuousOn.congr (continuousOn_finsetSum _ fun k _ => ContinuousOn.mul
    (by fun_prop : ContinuousOn (fun x : ℝ => x ^ k * (n.choose k / (n.factorial : ℝ))) (uIcc a b))
    (intervalIntegral.continuousOn_primitive_interval' (hu.continuousOn_mul
      (by fun_prop : Continuous fun s : ℝ => (-s) ^ (n - k)).continuousOn) left_mem_uIcc))
    fun x hx => by
      have hsplit : ∫ s in a..x, (x - s) ^ n / n.factorial * u s =
          ∫ s in a..x, ∑ k ∈ Finset.range (n + 1),
            (x ^ k * (n.choose k / (n.factorial : ℝ))) * ((-s) ^ (n - k) * u s) :=
        intervalIntegral.integral_congr fun _ _ => by
          rw [sub_eq_add_neg, add_pow, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      calc ∫ s in a..x, (x - s) ^ n / n.factorial * u s
          = ∫ s in a..x, ∑ k ∈ Finset.range (n + 1),
              (x ^ k * (n.choose k / (n.factorial : ℝ))) * ((-s) ^ (n - k) * u s) := hsplit
        _ = ∑ k ∈ Finset.range (n + 1),
              ∫ s in a..x, (x ^ k * (n.choose k / (n.factorial : ℝ))) * ((-s) ^ (n - k) * u s) :=
            intervalIntegral.integral_finsetSum fun k _ => by
              simpa only [mul_assoc] using (hu.mono_set (uIcc_subset_uIcc_left hx)).continuousOn_mul
                (by fun_prop : Continuous fun s : ℝ =>
                  (x ^ k * (n.choose k / (n.factorial : ℝ))) * (-s) ^ (n - k)).continuousOn
        _ = _ := Finset.sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _

/-- If `u` is interval-integrable on `a..b`, `taylorRep m a d u` is continuous on `uIcc a b`. -/
theorem continuousOn_taylorRep (m : ℕ) {a b : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a b) : ContinuousOn (taylorRep m a d u) (uIcc a b) :=
  (by fun_prop : ContinuousOn (fun x => ∑ j ∈ Finset.range m, d j * (x - a) ^ j / j.factorial)
    (uIcc a b)).add (continuousOn_taylorRemainder (m - 1) hu)

private theorem taylorRemainder_succ_eq_integral (n : ℕ) {a x : ℝ} {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a x) :
    ∫ t in a..x, (∫ s in a..t, (t - s) ^ n / n.factorial * u s) =
      ∫ s in a..x, (x - s) ^ (n + 1) / (n + 1).factorial * u s := by
  have hu_uIcc : IntegrableOn u (uIcc a x) volume := by
    rw [IntegrableOn, uIcc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact intervalIntegrable_iff.mp hu
  have hu_sq : IntegrableOn (fun p : ℝ × ℝ => u p.snd) (uIcc a x ×ˢ uIcc a x) volume := by
    rw [IntegrableOn, uIcc, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hu_uIcc.comp_snd (volume.restrict (Icc (a ⊓ x) (a ⊔ x)))
  have hg : IntegrableOn (Function.uncurry fun t s => (t - s) ^ n / n.factorial * u s)
      (uIcc a x ×ˢ uIcc a x) volume :=
    hu_sq.continuousOn_mul (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (p.fst - p.snd) ^ n / n.factorial).continuousOn (isCompact_uIcc.prod isCompact_uIcc)
  calc ∫ t in a..x, (∫ s in a..t, (t - s) ^ n / n.factorial * u s)
      = ∫ s in a..x, (∫ t in s..x, (t - s) ^ n / n.factorial * u s) :=
        intervalIntegral.integral_integral_swap_triangle hg
    _ = ∫ s in a..x, (x - s) ^ (n + 1) / (n + 1).factorial * u s := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        calc ∫ t in s..x, (t - s) ^ n / n.factorial * u s
            = (∫ t in s..x, (t - s) ^ n / n.factorial) * u s :=
              intervalIntegral.integral_mul_const _ _
          _ = (∫ t in (0 : ℝ)..(x - s), t ^ n / n.factorial) * u s := by
              rw [intervalIntegral.integral_comp_sub_right (fun t => t ^ n / n.factorial) s,
                sub_self]
          _ = (x - s) ^ (n + 1) / (n + 1).factorial * u s := by
              rw [TauCeti.intervalIntegral.integral_pow_div_factorial]

/-- Integral recurrence for `taylorRep`: for `1 ≤ m` and `u` interval-integrable on `a..x`,
`taylorRep (m + 1) a d u x = d 0 + ∫ t in a..x, taylorRep m a (fun k => d (k + 1)) u t`. -/
theorem taylorRep_succ_eq_integral {m : ℕ} (hm : 1 ≤ m) {a x : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a x) :
    taylorRep (m + 1) a d u x = d 0 + ∫ t in a..x, taylorRep m a (fun k => d (k + 1)) u t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hpoly : ∫ t in a..x, ∑ k ∈ Finset.range (n + 1), d (k + 1) * (t - a) ^ k / k.factorial =
      ∑ k ∈ Finset.range (n + 1), d (k + 1) * (x - a) ^ (k + 1) / (k + 1).factorial := by
    rw [intervalIntegral.integral_finsetSum fun k _ => (by fun_prop : Continuous fun t : ℝ =>
      d (k + 1) * (t - a) ^ k / k.factorial).intervalIntegrable a x]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc ∫ t in a..x, d (k + 1) * (t - a) ^ k / k.factorial
        = d (k + 1) * ∫ t in a..x, (t - a) ^ k / k.factorial := by
          simp_rw [mul_div_assoc, intervalIntegral.integral_const_mul]
      _ = d (k + 1) * ∫ t in (0 : ℝ)..(x - a), t ^ k / k.factorial := by
          rw [intervalIntegral.integral_comp_sub_right (fun t => t ^ k / k.factorial) a, sub_self]
      _ = d (k + 1) * (x - a) ^ (k + 1) / (k + 1).factorial := by
          rw [TauCeti.intervalIntegral.integral_pow_div_factorial, mul_div_assoc]
  rw [taylorRep_def, Nat.add_sub_cancel, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, taylorRep_def,
    Nat.add_sub_cancel]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun t : ℝ =>
    ∑ k ∈ Finset.range (n + 1), d (k + 1) * (t - a) ^ k / k.factorial).intervalIntegrable a x)
    (continuousOn_taylorRemainder n hu).intervalIntegrable, hpoly,
    taylorRemainder_succ_eq_integral n hu]
  ring

private theorem taylorRep_eq_poly_of_between (m : ℕ) {a c x : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hnot : ¬ IntervalIntegrable u volume a c) (h : (a ≤ c ∧ c < x) ∨ (x < c ∧ c ≤ a)) :
    taylorRep m a d u x = (taylorRepPoly m a d).eval x := by
  have ⟨hsub, hx_not⟩ : uIcc a c ⊆ uIcc a x ∧ x ∉ uIcc a c := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [uIcc_of_le h1, uIcc_of_le (h1.trans h2.le)]
      exact ⟨Icc_subset_Icc_right h2.le, fun hx => not_le_of_gt h2 hx.right⟩
    · rw [uIcc_of_ge h2, uIcc_of_ge (h1.le.trans h2)]
      exact ⟨Icc_subset_Icc_left h1.le, fun hx => not_le_of_gt h1 hx.left⟩
  rw [← sub_eq_zero, taylorRep_sub_taylorRepPoly_eval, intervalIntegral.integral_undef]
  intro hi; apply hnot
  have hcont : ContinuousOn (fun s => ((m - 1).factorial : ℝ) / (x - s) ^ (m - 1)) (uIcc a c) :=
    continuousOn_const.div (by fun_prop) fun _ hs =>
      pow_ne_zero _ (sub_ne_zero.mpr fun e => hx_not (e ▸ hs))
  refine ((hi.mono_set hsub).continuousOn_mul hcont).congr fun _ hs => ?_
  have hxs : x - _ ≠ 0 := sub_ne_zero.mpr fun e => hx_not (e ▸ uIoc_subset_uIcc hs)
  field_simp

private theorem taylorRep_eq_taylorRepPoly_eval_on_Ioo (m : ℕ) {a α β x : ℝ}
    (d : ℕ → ℝ) {u : ℝ → ℝ} (hu : IntervalIntegrable u volume α β)
    (hnot : ¬ IntervalIntegrable u volume a α) (hx : x ∈ Ioo α β) :
    taylorRep m a d u x = (taylorRepPoly m a d).eval x := by
  have hαβ : α < β := hx.left.trans hx.right
  by_cases hlt : a < α
  · exact taylorRep_eq_poly_of_between m d hnot (Or.inl ⟨hlt.le, hx.left⟩)
  · have hgt : β < a := lt_of_not_ge fun hle => hnot (hu.mono_set (by
      rw [uIcc_of_le hαβ.le]; exact uIcc_subset_Icc ⟨not_lt.mp hlt, hle⟩ (left_mem_Icc.mpr hαβ.le)))
    exact taylorRep_eq_poly_of_between m d (fun hc => hnot (hc.trans hu.symm))
      (Or.inr ⟨hx.right, hgt.le⟩)

private theorem hasDerivAt_taylorRep_left {m : ℕ} (hm : 2 ≤ m) {c b x : ℝ} (d : ℕ → ℝ)
    {u : ℝ → ℝ} (hx : x ∈ Ioo c b) (hu : IntervalIntegrable u volume c b) :
    HasDerivAt (taylorRep m c d u) (taylorRep (m - 1) c (fun k => d (k + 1)) u x) x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hcb : c ≤ b := hx.left.le.trans hx.right.le
  have hcont : ContinuousOn (taylorRep (k + 1) c (fun r => d (r + 1)) u) (Icc c b) := by
    simpa [uIcc_of_le hcb] using continuousOn_taylorRep (k + 1) _ hu
  refine ((intervalIntegral.integral_hasDerivAt_right (hcont.mono (by
      rw [uIcc_of_le hx.left.le]; exact Icc_subset_Icc_right hx.right.le)).intervalIntegrable
      ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hcont.continuousAt (Icc_mem_nhds hx.left hx.right))).const_add (d 0)
    ).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.left hx.right] with y hy
  exact taylorRep_succ_eq_integral (by omega) d (hu.mono_set (by
    rw [uIcc_of_le hy.left, uIcc_of_le hcb]; exact Icc_subset_Icc_right hy.right))

/-- For `2 ≤ m`, if `u` is integrable on a neighborhood of `x`, then `taylorRep m a d u` has
derivative `taylorRep (m - 1) a (fun k => d (k + 1)) u x` at `x`. -/
theorem hasDerivAt_taylorRep {m : ℕ} (hm : 2 ≤ m) {a x : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hloc : IntegrableAtFilter u (𝓝 x) volume) :
    HasDerivAt (taylorRep m a d u) (taylorRep (m - 1) a (fun k => d (k + 1)) u x) x := by
  obtain ⟨S, hS_nhds, hS_int⟩ := hloc; obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hS_nhds
  set c : ℝ := x - δ / 2 with hc; set b : ℝ := x + δ / 2 with hb
  have hx : x ∈ Ioo c b := ⟨by linarith [hc], by linarith [hb]⟩
  have hcb : c ≤ b := by linarith [hc, hb]
  have hu_cb : IntervalIntegrable u volume c b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hcb).mpr (hS_int.mono_set fun _ ht =>
      hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.left, hc],
        by linarith [ht.right, hb]⟩)))
  have hderiv_shift : ∀ (v : ℝ → ℝ), IntervalIntegrable v volume a x →
      IntervalIntegrable v volume c b →
      HasDerivAt (taylorRep m a d v) (taylorRep (m - 1) a (fun k => d (k + 1)) v x) x :=
    fun v hv_ax hv_cb => by
      have hv_cx := hv_cb.mono_set (by
        rw [uIcc_of_le hx.left.le, uIcc_of_le hcb]; exact Icc_subset_Icc_right hx.right.le)
      have hv_ac := hv_ax.trans hv_cx.symm
      let d' : ℕ → ℝ := fun r => taylorRep (m - r) a (fun j => d (j + r)) v c
      refine ((hasDerivAt_taylorRep_left hm d' hx hv_cb).congr_deriv (by
        symm
        rw [taylorRep_changeBase (by omega : 1 ≤ m - 1) (d := fun j => d (j + 1)) hv_ac hv_cx]
        exact taylorRep_congr_ae (fun r _ => by
          dsimp only [d']; rw [show m - (r + 1) = m - 1 - r by omega]
          exact taylorRep_congr_ae (fun _ _ => by ring_nf) EventuallyEq.rfl) EventuallyEq.rfl)
        ).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hx.left hx.right] with y hy
      exact taylorRep_changeBase (by omega) hv_ac (hv_cb.mono_set (by
        rw [uIcc_of_le hy.left, uIcc_of_le hcb]; exact Icc_subset_Icc_right hy.right))
  by_cases hu : IntervalIntegrable u volume a x
  · exact hderiv_shift u hu hu_cb
  · have hc_not : ¬ IntervalIntegrable u volume a c := fun hc => hu (hc.trans (hu_cb.mono_set (by
      rw [uIcc_of_le hx.left.le, uIcc_of_le hcb]; exact Icc_subset_Icc_right hx.right.le)))
    rw [taylorRep_eq_taylorRepPoly_eval_on_Ioo (m - 1) _ hu_cb hc_not hx, ← taylorRep_zero_deriv]
    exact (hderiv_shift 0 intervalIntegrable_const intervalIntegrable_const).congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy =>
        show taylorRep m a d u y = taylorRep m a d 0 y by
          rw [taylorRep_eq_taylorRepPoly_eval_on_Ioo m d hu_cb hc_not hy, taylorRep_zero_deriv])

/-- For `r < m`, on `(α, β)` where `u` is interval-integrable on `α..β`,
`iteratedDeriv r (taylorRep m a d u)` equals `taylorRep (m - r) a (fun k => d (k + r)) u`. -/
theorem iteratedDeriv_taylorRep_of_mem_Ioo {m r : ℕ} (hrm : r < m) {a α β x : ℝ}
    (d : ℕ → ℝ) {u : ℝ → ℝ} (hu : IntervalIntegrable u volume α β) (hx : x ∈ Ioo α β) :
    iteratedDeriv r (taylorRep m a d u) x = taylorRep (m - r) a (fun k => d (k + r)) u x := by
  induction r generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, EventuallyEq.deriv_eq (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx)
        (fun _ hy => ih (Nat.lt_of_succ_lt hrm) hy)),
      (hasDerivAt_taylorRep (by omega) _ ⟨Ioo α β, isOpen_Ioo.mem_nhds hx,
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (hx.left.trans hx.right).le).mp hu⟩).deriv]
    simp only [Nat.sub_sub, add_assoc, add_comm 1 k]

/-- Almost everywhere on `ℝ`, for `r < m`, `iteratedDeriv r (taylorRep m a d u)` equals
`taylorRep (m - r) a (fun k => d (k + r)) u`, with no integrability hypothesis on `u`. -/
theorem iteratedDeriv_taylorRep_ae_eq {m r : ℕ} (hrm : r < m) (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) :
    iteratedDeriv r (taylorRep m a d u) =ᵐ[volume]
      taylorRep (m - r) a (fun k => d (k + r)) u := by
  let J : Set ℝ := {x | IntervalIntegrable u volume a x}
  have hJ : J.OrdConnected := ⟨fun _ hx _ hz _ hy => hx.trans ((hx.symm.trans hz).mono_set
    (uIcc_subset_uIcc_left (by rw [uIcc_of_le (hy.left.trans hy.right)]; exact hy)))⟩
  filter_upwards [compl_mem_ae_iff.mpr ((hJ.convex : Convex ℝ J).addHaar_frontier volume)] with x hx
  by_cases hxint : x ∈ interior J
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
    have hm : ∀ s, |s - x| < δ → IntervalIntegrable u volume a s :=
      fun _ hs => hball (Metric.mem_ball.mpr (by rwa [Real.dist_eq]))
    exact iteratedDeriv_taylorRep_of_mem_Ioo hrm d
      ((hm (x - δ / 2) (by rw [abs_lt]; constructor <;> linarith)).symm.trans
        (hm (x + δ / 2) (by rw [abs_lt]; constructor <;> linarith))) ⟨by linarith, by linarith⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x
      (fun hcl => hx ⟨hcl, hxint⟩)
    have ha_dist : δ ≤ |a - x| := by
      simpa [Metric.mem_ball, Real.dist_eq] using
        (fun h => hball h (subset_closure IntervalIntegrable.refl) : a ∉ Metric.ball x δ)
    let c : ℝ := if a < x then x - δ / 2 else x + δ / 2
    have hc_not : ¬ IntervalIntegrable u volume a c := fun hc => hball (Metric.mem_ball.mpr (by
      dsimp only [c]; split_ifs <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> linarith))
      (subset_closure hc)
    have hpoly : ∀ k d' y, y ∈ Ioo (x - δ / 4) (x + δ / 4) →
        taylorRep k a d' u y = taylorRep k a d' 0 y := fun k d' y hy => by
      rw [taylorRep_zero_deriv]
      exact taylorRep_eq_poly_of_between k d' hc_not (by
        dsimp only [c]; split_ifs with hlt
        · rw [abs_of_neg (sub_neg.mpr hlt)] at ha_dist
          exact Or.inl ⟨by linarith, by linarith [hy.left]⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))] at ha_dist
          exact Or.inr ⟨by linarith [hy.right], by linarith⟩)
    have hx_mem : x ∈ Ioo (x - δ / 4) (x + δ / 4) := ⟨by linarith, by linarith⟩
    rw [(show taylorRep m a d u =ᶠ[𝓝 x] taylorRep m a d 0 from
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx_mem) (hpoly m d)).iteratedDeriv_eq r,
      iteratedDeriv_taylorRep_of_mem_Ioo hrm d (u := 0) intervalIntegrable_const hx_mem,
      hpoly (m - r) _ x hx_mem]

/-! ### Local polynomial approximation in `Lᵖ` -/

private def taylorKernel (m : ℕ) (x s : ℝ) : ℝ≥0∞ :=
  if s ≤ x then ENNReal.ofReal ((x - s) ^ (m - 1) / (m - 1).factorial) else 0

private theorem measurable_taylorKernel (m : ℕ) :
    Measurable (Function.uncurry (taylorKernel m)) :=
  (by fun_prop : Measurable fun p : ℝ × ℝ =>
    ENNReal.ofReal ((p.fst - p.snd) ^ (m - 1) / (m - 1).factorial)).ite
    (measurableSet_le measurable_snd measurable_fst) measurable_const

private theorem eNorm_taylorRemainder_le_lintegral (m : ℕ) {α β x : ℝ} (hx : x ∈ Icc α β)
    (u : ℝ → ℝ) :
    ‖∫ s in α..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s‖ₑ ≤
      ∫⁻ s in Icc α β, taylorKernel m x s * ‖u s‖ₑ := by
  rw [intervalIntegral.integral_of_le hx.left]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono fun s => (em (s ∈ Ioc α x)).elim (fun hs => ?_)
    fun hs => by rw [indicator_of_notMem hs]; exact bot_le
  have hsIcc : s ∈ Icc α β := ⟨hs.left.le, hs.right.trans hx.right⟩
  simp [indicator_of_mem hs, indicator_of_mem hsIcc, taylorKernel, hs.right,
    Real.eNorm_of_nonneg (by positivity [sub_nonneg.mpr hs.right] :
      0 ≤ (x - s) ^ (m - 1) / (m - 1).factorial)]

private theorem lintegral_taylorKernel_row_le {m : ℕ} (hm : 1 ≤ m) {α β x : ℝ} (hx : x ≤ β) :
    ∫⁻ s in Icc α β, taylorKernel m x s ≤ ENNReal.ofReal ((β - α) ^ m / m.factorial) := by
  by_cases hαx : α ≤ x
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hval : ∫⁻ s in Icc α β, taylorKernel (k + 1) x s =
        ENNReal.ofReal ((x - α) ^ (k + 1) / (k + 1).factorial) := by
      calc ∫⁻ s in Icc α β, taylorKernel (k + 1) x s
          = ∫⁻ s in Ioc α β, (Iic x).indicator
              (fun s => ENNReal.ofReal ((x - s) ^ k / k.factorial)) s := by
            rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
            exact lintegral_congr fun _ => by simp [taylorKernel, Set.indicator]
        _ = ∫⁻ s in Ioc α x, ENNReal.ofReal ((x - s) ^ k / k.factorial) := by
            rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
              Iic_inter_Ioc_of_le hx]
        _ = ENNReal.ofReal (∫ s in α..x, (x - s) ^ k / k.factorial) := by
            rw [← ofReal_integral_eq_lintegral_ofReal
              (by fun_prop : Continuous fun s : ℝ => _).integrableOn_Ioc
              (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h =>
                by positivity [sub_nonneg.mpr h.right]),
              ← intervalIntegral.integral_of_le hαx]
        _ = ENNReal.ofReal (∫ t in (0 : ℝ)..(x - α), t ^ k / k.factorial) := by
            rw [intervalIntegral.integral_comp_sub_left (fun t => t ^ k / k.factorial) x, sub_self]
        _ = ENNReal.ofReal ((x - α) ^ (k + 1) / (k + 1).factorial) := by
            rw [TauCeti.intervalIntegral.integral_pow_div_factorial]
    rw [hval]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hαx) (by linarith) _) (by positivity))
  · rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 0) fun s hs => by
      simp [taylorKernel, not_le.mpr ((not_le.mp hαx).trans_le hs.left)], lintegral_zero]
    exact bot_le

private theorem lintegral_taylorKernel_col_le {m : ℕ} (hm : 1 ≤ m) {α β s : ℝ} (hs : α ≤ s) :
    ∫⁻ x in Icc α β, taylorKernel m x s ≤ ENNReal.ofReal ((β - α) ^ m / m.factorial) := by
  by_cases hsβ : s ≤ β
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hval : ∫⁻ x in Icc α β, taylorKernel (k + 1) x s =
        ENNReal.ofReal ((β - s) ^ (k + 1) / (k + 1).factorial) := by
      calc ∫⁻ x in Icc α β, taylorKernel (k + 1) x s
          = ∫⁻ x in Ico α β, (Ici s).indicator
              (fun x => ENNReal.ofReal ((x - s) ^ k / k.factorial)) x := by
            rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
            exact lintegral_congr fun _ => by simp [taylorKernel, Set.indicator]
        _ = ∫⁻ x in Ioc s β, ENNReal.ofReal ((x - s) ^ k / k.factorial) := by
            rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
              Ici_inter_Ico_of_le hs, Measure.restrict_congr_set Ico_ae_eq_Ioc]
        _ = ENNReal.ofReal (∫ x in s..β, (x - s) ^ k / k.factorial) := by
            rw [← ofReal_integral_eq_lintegral_ofReal
              (by fun_prop : Continuous fun x : ℝ => _).integrableOn_Ioc
              (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h =>
                by positivity [sub_nonneg.mpr h.left.le]),
              ← intervalIntegral.integral_of_le hsβ]
        _ = ENNReal.ofReal (∫ t in (0 : ℝ)..(β - s), t ^ k / k.factorial) := by
            rw [intervalIntegral.integral_comp_sub_right (fun t => t ^ k / k.factorial) s, sub_self]
        _ = ENNReal.ofReal ((β - s) ^ (k + 1) / (k + 1).factorial) := by
            rw [TauCeti.intervalIntegral.integral_pow_div_factorial]
    rw [hval]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hsβ) (by linarith) _) (by positivity))
  · rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 0) fun x hx => by
      simp [taylorKernel, not_le.mpr (hx.right.trans_lt (not_le.mp hsβ))], lintegral_zero]
    exact bot_le

/-- Sharp local polynomial approximation in `Lᵖ[α, β]` at the left endpoint `α`, valid for all
`1 ≤ m` and `1 ≤ p ≤ ∞` with no integrability or measurability hypothesis on `u`. -/
theorem eLpNorm_taylorRep_sub_taylorRepPoly_le
    {m : ℕ} (hm : 1 ≤ m) (α β : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (d : ℕ → ℝ) (u : ℝ → ℝ) :
    eLpNorm (fun x => taylorRep m α d u x - (taylorRepPoly m α d).eval x) p
        (volume.restrict (Icc α β)) ≤
      ENNReal.ofReal ((β - α) ^ m / m.factorial) * eLpNorm u p (volume.restrict (Icc α β)) := by
  simp_rw [taylorRep_sub_taylorRepPoly_eval]
  set μ : Measure ℝ := volume.restrict (Icc α β)
  set M : ℝ≥0∞ := ENNReal.ofReal ((β - α) ^ m / m.factorial)
  by_cases hαβ : α < β
  · by_cases htop : eLpNorm u p μ = ∞
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity [sub_pos.mpr hαβ])).ne']
      exact le_top
    · have hu_mem : MemLp u p μ :=
        (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').mpr
          (lt_top_iff_ne_top.mpr htop)
      have hR_meas : AEStronglyMeasurable
          (fun x => ∫ s in α..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s) μ :=
        ContinuousOn.aestronglyMeasurable (by
          simpa [uIcc_of_le hαβ.le] using continuousOn_taylorRemainder (m - 1)
            (hu_mem.intervalIntegrable_of_Icc hp hαβ.le)) measurableSet_Icc
      have h0 : 0 ≤ 1 - p.toReal⁻¹ := by
        simpa only [one_div] using ENNReal.one_sub_one_div_toReal_nonneg hp
      calc eLpNorm (fun x => ∫ s in α..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s) p μ
          ≤ eLpNorm (fun x => ∫⁻ s, taylorKernel m x s * ‖u s‖ₑ ∂μ) p μ :=
            eLpNorm_mono_eNorm_ae hR_meas ((ae_restrict_mem measurableSet_Icc).mono fun x hx => by
              simpa only [eNorm_eq_self] using eNorm_taylorRemainder_le_lintegral m hx u)
        _ ≤ M ^ (1 - p.toReal⁻¹) * M ^ p.toReal⁻¹ * eLpNorm (fun s => ‖u s‖ₑ) p μ :=
            eLpNorm_lintegral_mul_le (measurable_taylorKernel m).aemeasurable
              hu_mem.aestronglyMeasurable.eNorm hp
              ((ae_restrict_mem measurableSet_Icc).mono fun _ hx =>
                lintegral_taylorKernel_row_le hm hx.right)
              ((ae_restrict_mem measurableSet_Icc).mono fun _ hs =>
                lintegral_taylorKernel_col_le hm hs.left)
        _ = M * eLpNorm u p μ := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ h0 (by positivity), sub_add_cancel,
              ENNReal.rpow_one, eLpNorm_eNorm u hu_mem.aestronglyMeasurable]
  · have hμ : μ = 0 := Measure.restrict_eq_zero.mpr (by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith)
    simp [hμ]

/-- Explicit local polynomial approximation on `[α, β]` for `taylorRep m a d u` with arbitrary
basepoint `a`, using the re-centered Taylor polynomial at `α` when `u` is integrable on `a..α`. -/
theorem eLpNorm_taylorRep_sub_taylorRepPoly_changeBase_le
    {m : ℕ} (hm : 1 ≤ m) {a α β : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a α) :
    eLpNorm (fun x => taylorRep m a d u x -
        (taylorRepPoly m α (fun r => taylorRep (m - r) a (fun k => d (k + r)) u α)).eval x) p
        (volume.restrict (Icc α β)) ≤
      ENNReal.ofReal ((β - α) ^ m / m.factorial) * eLpNorm u p (volume.restrict (Icc α β)) := by
  by_cases hαβ : α < β
  · by_cases htop : eLpNorm u p (volume.restrict (Icc α β)) = ∞
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity [sub_pos.mpr hαβ])).ne']
      exact le_top
    · have hu_int : IntervalIntegrable u volume α β :=
        ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').mpr
          (lt_top_iff_ne_top.mpr htop)).intervalIntegrable_of_Icc hp hαβ.le
      let d' : ℕ → ℝ := fun r => taylorRep (m - r) a (fun k => d (k + r)) u α
      rw [eLpNorm_congr_ae (show (fun x => taylorRep m a d u x - (taylorRepPoly m α d').eval x) =ᵐ[
          volume.restrict (Icc α β)]
          (fun x => taylorRep m α d' u x - (taylorRepPoly m α d').eval x) from
        (ae_restrict_mem measurableSet_Icc).mono fun _ hx => by
          dsimp only; rw [taylorRep_changeBase hm hu (hu_int.mono_set (by
            rw [uIcc_of_le hαβ.le]; exact uIcc_subset_Icc (left_mem_Icc.mpr hαβ.le) hx))])]
      exact eLpNorm_taylorRep_sub_taylorRepPoly_le hm α β hp d' u
  · have hμ : volume.restrict (Icc α β) = 0 := Measure.restrict_eq_zero.mpr (by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith)
    simp [hμ]

/-- Local polynomial approximation in `Lᵖ[α, β]` for `taylorRep m a d u` with arbitrary basepoint
`a`, `1 ≤ m`, and `1 ≤ p ≤ ∞`. -/
theorem exists_polynomial_eLpNorm_taylorRep_sub_le
    {m : ℕ} (hm : 1 ≤ m) (a α β : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (d : ℕ → ℝ) (u : ℝ → ℝ) :
    ∃ P : ℝ[X], P.natDegree < m ∧
      eLpNorm (fun x => taylorRep m a d u x - P.eval x) p (volume.restrict (Icc α β)) ≤
        ENNReal.ofReal ((β - α) ^ m / m.factorial) * eLpNorm u p (volume.restrict (Icc α β)) := by
  by_cases hαβ : α < β
  · by_cases htop : eLpNorm u p (volume.restrict (Icc α β)) = ∞
    · exact ⟨0, by simpa using (by omega : 0 < m), by
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity [sub_pos.mpr hαβ])).ne']
        exact le_top⟩
    · have hu_int : IntervalIntegrable u volume α β :=
        ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').mpr
          (lt_top_iff_ne_top.mpr htop)).intervalIntegrable_of_Icc hp hαβ.le
      by_cases hu : IntervalIntegrable u volume a α
      · exact ⟨_, natDegree_taylorRepPoly_lt hm _ _,
          eLpNorm_taylorRep_sub_taylorRepPoly_changeBase_le hm hp d hu⟩
      · refine ⟨taylorRepPoly m a d, natDegree_taylorRepPoly_lt hm a d, ?_⟩
        rw [eLpNorm_congr_ae (show (fun x => taylorRep m a d u x - (taylorRepPoly m a d).eval x) =ᵐ[
            volume.restrict (Icc α β)] 0 by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
          exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => by
            dsimp only
            rw [taylorRep_eq_taylorRepPoly_eval_on_Ioo m d hu_int hu hx, sub_self,
              Pi.zero_apply]),
          eLpNorm_zero]
        exact bot_le
  · have hμ : volume.restrict (Icc α β) = 0 := Measure.restrict_eq_zero.mpr (by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith)
    exact ⟨0, by simpa using (by omega : 0 < m), by simp [hμ]⟩

/-- Local polynomial approximation in `Lᵖ[α, β]` for all lower derivatives
`iteratedDeriv r (taylorRep m a d u)` (`r < m`), with arbitrary basepoint `a` and `1 ≤ p ≤ ∞`. -/
theorem exists_polynomial_eLpNorm_iteratedDeriv_taylorRep_sub_le
    {m r : ℕ} (hrm : r < m) (a α β : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (d : ℕ → ℝ) (u : ℝ → ℝ) :
    ∃ P : ℝ[X], P.natDegree < m - r ∧
      eLpNorm (fun x => iteratedDeriv r (taylorRep m a d u) x - P.eval x) p
          (volume.restrict (Icc α β)) ≤
        ENNReal.ofReal ((β - α) ^ (m - r) / (m - r).factorial) *
          eLpNorm u p (volume.restrict (Icc α β)) := by
  obtain ⟨P, hdeg, hle⟩ := exists_polynomial_eLpNorm_taylorRep_sub_le (m := m - r) (by omega)
    a α β hp (fun k => d (k + r)) u
  refine ⟨P, hdeg, (eLpNorm_congr_ae (show (fun x => iteratedDeriv r (taylorRep m a d u) x -
      P.eval x) =ᵐ[volume.restrict (Icc α β)]
      (fun x => taylorRep (m - r) a (fun k => d (k + r)) u x - P.eval x) from
    (ae_restrict_of_ae (iteratedDeriv_taylorRep_ae_eq hrm a d u)).mono fun _ hx => by
      dsimp only; rw [hx])).trans_le hle⟩

/-! ### Concrete checks and sharpness examples -/

/-- Order `1` with `u = 1` gives `d 0 + (x - a)`. -/
example (a x : ℝ) (d : ℕ → ℝ) : taylorRep 1 a d (fun _ => 1) x = d 0 + (x - a) := by
  simp [taylorRep]

/-- For `m = 2`, `f x = x ^ 2` (`d = 0`, `u = 2`) on `[0, 1]`, the sharp `L^∞` bound with
`1 / m !` is attained with equality (`1 = (1 ^ 2 / 2 !) * 2`). -/
example :
    eLpNorm (fun x : ℝ => taylorRep 2 0 0 (fun _ => 2) x - (taylorRepPoly 2 0 0).eval x) ∞
        (volume.restrict (Icc 0 1)) =
      ENNReal.ofReal ((1 - 0) ^ 2 / Nat.factorial 2) *
        eLpNorm (fun _ : ℝ => (2 : ℝ)) ∞ (volume.restrict (Icc 0 1)) := by
  refine le_antisymm (eLpNorm_taylorRep_sub_taylorRepPoly_le (by omega) 0 1 le_top 0 _) ?_
  have hrem : (fun x : ℝ => taylorRep 2 0 0 (fun _ => 2) x - (taylorRepPoly 2 0 0).eval x) =
      fun x => x ^ 2 := funext fun x => by
    calc taylorRep 2 0 0 (fun _ => 2) x - (taylorRepPoly 2 0 0).eval x
        = ∫ s in (0 : ℝ)..x, (x - s) ^ 1 / (1 : ℕ).factorial * 2 :=
          taylorRep_sub_taylorRepPoly_eval 2 0 0 _ x
      _ = (∫ s in (0 : ℝ)..x, (x - s) ^ 1 / (1 : ℕ).factorial) * 2 :=
          intervalIntegral.integral_mul_const _ _
      _ = (∫ t in (0 : ℝ)..x, t ^ 1 / (1 : ℕ).factorial) * 2 := by
          rw [intervalIntegral.integral_comp_sub_left (fun t => t ^ 1 / (1 : ℕ).factorial) x,
            sub_self, sub_zero]
      _ = x ^ 2 := by
          rw [TauCeti.intervalIntegral.integral_pow_div_factorial]
          norm_num [Nat.factorial]
  have h1 : (1 : ℝ) ∈ closure (interior (Icc (0 : ℝ) 1)) := by
    rw [closure_interior_Icc zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  have hμ0 : volume.restrict (Icc (0 : ℝ) 1) ≠ 0 := by
    simp [Measure.restrict_eq_zero, Real.volume_Icc]
  calc ENNReal.ofReal ((1 - 0) ^ 2 / Nat.factorial 2) *
          eLpNorm (fun _ : ℝ => (2 : ℝ)) ∞ (volume.restrict (Icc 0 1))
      = ‖((1 : ℝ) ^ 2)‖ₑ := by
        rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const _ hμ0,
          Real.eNorm_of_nonneg (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        norm_num [Nat.factorial]
    _ ≤ eLpNorm (fun x : ℝ => x ^ 2) ∞ (volume.restrict (Icc 0 1)) :=
        (by fun_prop : Continuous fun x : ℝ => x ^ 2).continuousWithinAt
          |>.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior h1
    _ = _ := by rw [hrem]

/-- Sharpness of the exponent `m`: for `m = 1` and `f x = x` on `[0, h]` (`0 < h`), every constant
`c` has `L^∞` error at least `h / 2`, so `h ^ 1` cannot be raised to `h ^ 2`. -/
example {h : ℝ} (hh : 0 < h) (c : ℝ) :
    ENNReal.ofReal (h / 2) ≤ eLpNorm (fun x : ℝ => x - c) ∞ (volume.restrict (Icc 0 h)) := by
  have hcl : closure (interior (Icc (0 : ℝ) h)) = Icc 0 h := closure_interior_Icc hh.ne
  have hcont : Continuous fun x : ℝ => x - c := by fun_prop
  rcases le_total c (h / 2) with hc | hc
  · calc ENNReal.ofReal (h / 2)
        ≤ ‖h - c‖ₑ := by
          rw [Real.eNorm_of_nonneg (by linarith)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ eLpNorm (fun x : ℝ => x - c) ∞ (volume.restrict (Icc 0 h)) :=
          hcont.continuousWithinAt.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior
            (by rw [hcl]; exact right_mem_Icc.mpr hh.le)
  · calc ENNReal.ofReal (h / 2)
        ≤ ‖(0 : ℝ) - c‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (0 - c)])
      _ ≤ eLpNorm (fun x : ℝ => x - c) ∞ (volume.restrict (Icc 0 h)) :=
          hcont.continuousWithinAt.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior
            (by rw [hcl]; exact left_mem_Icc.mpr hh.le)

/-- Sharpness of `1 ≤ m`: at `m = 0` on `[0, 2]` with `u = 1` and `p = ∞`, the bound fails
(`1 < 2`). -/
example :
    ENNReal.ofReal ((2 - 0 : ℝ) ^ 0 / Nat.factorial 0) *
        eLpNorm (fun _ : ℝ => (1 : ℝ)) ∞ (volume.restrict (Icc 0 2)) <
      eLpNorm (fun x : ℝ => taylorRep 0 0 0 (fun _ => 1) x - (taylorRepPoly 0 0 0).eval x) ∞
        (volume.restrict (Icc 0 2)) := by
  have hrem : (fun x : ℝ => taylorRep 0 0 0 (fun _ => 1) x - (taylorRepPoly 0 0 0).eval x) = id :=
    funext fun _ => by simp [taylorRep]
  have h2 : (2 : ℝ) ∈ closure (interior (Icc (0 : ℝ) 2)) := by
    rw [closure_interior_Icc (by norm_num)]
    exact right_mem_Icc.mpr (by norm_num)
  have hμ0 : volume.restrict (Icc (0 : ℝ) 2) ≠ 0 := by
    simp [Measure.restrict_eq_zero, Real.volume_Icc]
  calc ENNReal.ofReal ((2 - 0 : ℝ) ^ 0 / Nat.factorial 0) *
          eLpNorm (fun _ : ℝ => (1 : ℝ)) ∞ (volume.restrict (Icc 0 2))
      = 1 := by
        rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const _ hμ0]
        norm_num [Nat.factorial, Real.eNorm_of_nonneg]
    _ < ‖(2 : ℝ)‖ₑ := by norm_num [Real.eNorm_of_nonneg]
    _ ≤ eLpNorm (id : ℝ → ℝ) ∞ (volume.restrict (Icc 0 2)) :=
        continuous_id.continuousWithinAt.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior h2
    _ = _ := by rw [hrem]

/-- Sharpness of `1 ≤ p` in `eLpNorm_taylorRep_sub_taylorRepPoly_le`: at `m = 1`, `p = 1 / 2`,
`[0, 1]`, and `u = 1_{[0, 1/4]}`, we have `‖u‖_{1/2} = 1 / 16 < 9 / 64 ≤ ‖R‖_{1/2}`. -/
example :
    let u : ℝ → ℝ := Set.indicator (Icc 0 (1 / 4)) (fun _ => 1)
    ENNReal.ofReal ((1 - 0 : ℝ) ^ 1 / Nat.factorial 1) *
        eLpNorm u (1 / 2) (volume.restrict (Icc 0 1)) <
      eLpNorm (fun x => taylorRep 1 0 0 u x - (taylorRepPoly 1 0 0).eval x) (1 / 2)
        (volume.restrict (Icc 0 1)) := by
  intro u; set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hind {s t c : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hc : 0 ≤ c) :
      eLpNorm ((Icc s t).indicator (fun _ => c)) (1 / 2) μ = ENNReal.ofReal (c * (t - s) ^ 2) := by
    calc eLpNorm ((Icc s t).indicator (fun _ => c)) (1 / 2) μ
        = ‖c‖ₑ * μ (Icc s t) ^ (1 / (1 / 2 : ℝ≥0∞).toReal) :=
          eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet (by simp)
            (by rw [one_div]; exact ENNReal.inv_ne_top.mpr (by norm_num))
      _ = ENNReal.ofReal c * ENNReal.ofReal (t - s) ^ 2 := by
          rw [Measure.restrict_apply measurableSet_Icc,
            inter_eq_self_of_subset_left (Icc_subset_Icc hs ht), Real.volume_Icc,
            Real.eNorm_of_nonneg hc]
          simp
      _ = ENNReal.ofReal (c * (t - s) ^ 2) := by
          rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hst), ← ENNReal.ofReal_mul hc]
  have hlow : ∀ x, ‖(Icc (1 / 4 : ℝ) 1).indicator (fun _ => (1 / 4 : ℝ)) x‖ₑ ≤
      ‖taylorRep 1 0 0 u x - (taylorRepPoly 1 0 0).eval x‖ₑ := fun x => by
    by_cases hx : x ∈ Icc (1 / 4 : ℝ) 1
    · have hval : taylorRep 1 0 0 u x - (taylorRepPoly 1 0 0).eval x = 1 / 4 := by
        calc taylorRep 1 0 0 u x - (taylorRepPoly 1 0 0).eval x
            = ∫ s in (0 : ℝ)..x, u s := by rw [taylorRep_sub_taylorRepPoly_eval]; simp
          _ = ∫ s in Icc (0 : ℝ) x, u s := by
              rw [intervalIntegral.integral_of_le (by linarith [hx.left]),
                integral_Icc_eq_integral_Ioc]
          _ = ∫ _ in Icc (0 : ℝ) (1 / 4), (1 : ℝ) := by
              rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
                inter_eq_self_of_subset_left (Icc_subset_Icc le_rfl hx.left)]
          _ = 1 / 4 := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
              norm_num
      rw [indicator_of_mem hx, hval]
    · rw [indicator_of_notMem hx]; simp
  calc ENNReal.ofReal ((1 - 0 : ℝ) ^ 1 / Nat.factorial 1) * eLpNorm u (1 / 2) μ
      = ENNReal.ofReal (((1 - 0 : ℝ) ^ 1 / Nat.factorial 1) * (1 * (1 / 4 - 0) ^ 2)) := by
        rw [hind le_rfl (by norm_num) (by norm_num) zero_le_one,
          ← ENNReal.ofReal_mul (by positivity)]
    _ < ENNReal.ofReal (1 / 4 * (1 - 1 / 4) ^ 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num [Nat.factorial])
    _ = eLpNorm ((Icc (1 / 4 : ℝ) 1).indicator (fun _ => (1 / 4 : ℝ))) (1 / 2) μ :=
        (hind (by norm_num) (by norm_num) le_rfl (by norm_num)).symm
    _ ≤ eLpNorm (fun x => taylorRep 1 0 0 u x - (taylorRepPoly 1 0 0).eval x) (1 / 2) μ :=
        eLpNorm_mono_eNorm
          (stronglyMeasurable_const.indicator measurableSet_Icc).aestronglyMeasurable hlow

end TauCeti
