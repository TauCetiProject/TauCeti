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
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Taylor representation and local polynomial approximation in `Lᵖ`

`TauCeti.taylorRep m a d u` is Taylor's formula of order `m` at `a` with integral remainder,
representing `W^{m,p}[a, b]` for `m ≥ 1` and `u ∈ Lᵖ[a, b]`; `TauCeti.taylorRepPoly m a d` is its
Taylor polynomial of degree `< m`. By Schur's test on `1_{s ≤ x} (x - s) ^ (m - 1) / (m - 1)!`, for
all `1 ≤ m` and `1 ≤ p ≤ ∞` we obtain the sharp bound
`‖taylorRep m α d u - (taylorRepPoly m α d).eval‖_{Lᵖ[α, β]} ≤ ((β - α) ^ m / m !) * ‖u‖_{Lᵖ[α, β]}`
(attained at `p = ∞` by `x ↦ (x - α) ^ m`), together with basepoint shifting, an integral
recurrence via Fubini's theorem, pointwise and almost-everywhere derivatives, and local polynomial
approximation in `Lᵖ[α, β]` for all lower derivatives `r < m` with no integrability hypotheses.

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
  ∑ j ∈ Finset.range m, C (d j / j.factorial) * (X - C a) ^ j

/-- Unfolding `taylorRep`. -/
theorem taylorRep_def (m : ℕ) (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    taylorRep m a d u x = ∑ j ∈ Finset.range m, d j * (x - a) ^ j / j.factorial +
      ∫ s in a..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s := (rfl)

/-- Evaluating `taylorRepPoly m a d` at `x` gives the polynomial sum in `taylorRep`. -/
@[simp] theorem taylorRepPoly_eval (m : ℕ) (a : ℝ) (d : ℕ → ℝ) (x : ℝ) :
    (taylorRepPoly m a d).eval x = ∑ j ∈ Finset.range m, d j * (x - a) ^ j / j.factorial := by
  simp only [taylorRepPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The degree of `taylorRepPoly m a d` is strictly less than `m`. -/
theorem degree_taylorRepPoly_lt (m : ℕ) (a : ℝ) (d : ℕ → ℝ) : (taylorRepPoly m a d).degree < m := by
  refine (Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun j hj =>
      ((Polynomial.degree_mul_le _ _).trans ?_).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)))
  rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one]
  exact add_le_of_nonpos_left Polynomial.degree_C_le

/-- The natural degree of `taylorRepPoly m a d` is at most `m - 1`. -/
theorem natDegree_taylorRepPoly_le (m : ℕ) (a : ℝ) (d : ℕ → ℝ) :
    (taylorRepPoly m a d).natDegree ≤ m - 1 := by
  cases m with
  | zero => simp [taylorRepPoly]
  | succ k => exact (em (taylorRepPoly (k + 1) a d = 0)).elim (fun h => by simp [h]) fun h0 =>
      Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr
        (degree_taylorRepPoly_lt (k + 1) a d))

/-- For `1 ≤ m`, the natural degree of `taylorRepPoly m a d` is strictly less than `m`. -/
theorem natDegree_taylorRepPoly_lt {m : ℕ} (hm : 1 ≤ m) (a : ℝ) (d : ℕ → ℝ) :
    (taylorRepPoly m a d).natDegree < m :=
  (natDegree_taylorRepPoly_le m a d).trans_lt (Nat.sub_lt hm zero_lt_one)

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

private theorem intervalIntegrable_sub_pow_mul {a b : ℝ} {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a b) (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun s => (x - s) ^ n / n.factorial * u s) volume a b :=
  hu.continuousOn_mul (by fun_prop : Continuous fun s : ℝ => (x - s) ^ n / n.factorial).continuousOn

/-- Additivity of `taylorRep` in `(d, u)` when both top derivatives are interval-integrable. -/
theorem taylorRep_add {m : ℕ} {a x : ℝ} {d₁ d₂ : ℕ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IntervalIntegrable u₁ volume a x) (hu₂ : IntervalIntegrable u₂ volume a x) :
    taylorRep m a (d₁ + d₂) (u₁ + u₂) x = taylorRep m a d₁ u₁ x + taylorRep m a d₂ u₂ x := by
  simp only [taylorRep_def, Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    intervalIntegral.integral_add (intervalIntegrable_sub_pow_mul hu₁ _ _)
      (intervalIntegrable_sub_pow_mul hu₂ _ _)]; ring

/-- Subtractivity of `taylorRep` in `(d, u)` when both top derivatives are interval-integrable. -/
theorem taylorRep_sub {m : ℕ} {a x : ℝ} {d₁ d₂ : ℕ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IntervalIntegrable u₁ volume a x) (hu₂ : IntervalIntegrable u₂ volume a x) :
    taylorRep m a (d₁ - d₂) (u₁ - u₂) x = taylorRep m a d₁ u₁ x - taylorRep m a d₂ u₂ x := by
  simp only [taylorRep_def, Pi.sub_apply, sub_mul, sub_div, Finset.sum_sub_distrib, mul_sub,
    intervalIntegral.integral_sub (intervalIntegrable_sub_pow_mul hu₁ _ _)
      (intervalIntegrable_sub_pow_mul hu₂ _ _)]; ring

/-- `taylorRep m a d u x` depends only on `d j` for `j < m` and on `u` a.e. on `uIoc a x`. -/
theorem taylorRep_congr_ae {m : ℕ} {a x : ℝ} {d₁ d₂ : ℕ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hd : ∀ j < m, d₁ j = d₂ j) (hu : u₁ =ᵐ[volume.restrict (uIoc a x)] u₂) :
    taylorRep m a d₁ u₁ x = taylorRep m a d₂ u₂ x :=
  congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => by rw [hd j (Finset.mem_range.mp hj)])
    (intervalIntegral.integral_congr_ae_restrict (hu.mono fun _ hs => by dsimp only; rw [hs]))

/-! ### Basepoint change, continuity, integral recurrence, and derivatives -/

private theorem integral_pow_div_factorial (k : ℕ) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, s ^ k / k.factorial = t ^ (k + 1) / (k + 1).factorial := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => by
      have hd := (hasDerivAt_pow (k + 1) s).div_const ((k + 1).factorial : ℝ)
      rwa [show ((k + 1 : ℕ) : ℝ) * s ^ (k + 1 - 1) / ((k + 1).factorial : ℝ) =
        s ^ k / k.factorial by
          rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]; field_simp] at hd)
    ((by fun_prop : Continuous fun s : ℝ => s ^ k / k.factorial).intervalIntegrable 0 t)
  simpa using h

private theorem sum_binomial_div_factorial (n : ℕ) (y z : ℝ) :
    ∑ r ∈ Finset.range (n + 1), z ^ (n - r) / (n - r).factorial * (y ^ r / r.factorial) =
      (y + z) ^ n / n.factorial := by
  rw [add_pow, Finset.sum_div]; refine Finset.sum_congr rfl fun r hr => ?_
  have hch : (n.choose r : ℝ) * r.factorial * (n - r).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  field_simp; linear_combination -(y ^ r * z ^ (n - r)) * hch

private theorem taylorRepPoly_changeBase_sum (m : ℕ) (a c x : ℝ) (d : ℕ → ℝ) :
    ∑ r ∈ Finset.range m, (∑ k ∈ Finset.range (m - r), d (k + r) * (c - a) ^ k / k.factorial) *
        (x - c) ^ r / r.factorial = ∑ j ∈ Finset.range m, d j * (x - a) ^ j / j.factorial :=
  calc _ = ∑ p ∈ (Finset.range m).sigma (fun r => Finset.range (m - r)), d (p.snd + p.fst) *
          ((c - a) ^ p.snd / p.snd.factorial * ((x - c) ^ p.fst / p.fst.factorial)) := by
        rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ p ∈ (Finset.range m).sigma (fun j => Finset.range (j + 1)), d p.fst *
          ((c - a) ^ (p.fst - p.snd) / (p.fst - p.snd).factorial *
            ((x - c) ^ p.snd / p.snd.factorial)) :=
        Finset.sum_nbij (fun p => ⟨p.snd + p.fst, p.fst⟩)
          (fun ⟨_, _⟩ hp => by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; obtain ⟨_, rfl⟩ := h; congr 1; omega)
          (fun ⟨j, r⟩ hj => by
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hj
            exact ⟨⟨r, j - r⟩,
              (by simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega),
              (by simp only [Sigma.mk.inj_iff, heq_eq_eq]; exact ⟨by omega, trivial⟩)⟩)
          (fun ⟨_, _⟩ _ => by dsimp only; rw [Nat.add_sub_cancel])
    _ = _ := by
        rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun _ _ => by
          dsimp only; rw [← Finset.mul_sum, sum_binomial_div_factorial,
            show x - c + (c - a) = x - a by ring]; ring

private theorem taylorRepRemainder_changeBase {m : ℕ} (hm : 1 ≤ m) {a c x : ℝ} {u : ℝ → ℝ}
    (hu₁ : IntervalIntegrable u volume a c) (hu₂ : IntervalIntegrable u volume c x) :
    (∑ r ∈ Finset.range m, (∫ s in a..c, (c - s) ^ (m - r - 1) / (m - r - 1).factorial * u s) *
        (x - c) ^ r / r.factorial) + ∫ s in c..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s =
      ∫ s in a..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sub_pow_mul hu₁ _ _) (intervalIntegrable_sub_pow_mul hu₂ _ _)]
  refine congrArg (· + _) ((Finset.sum_congr rfl fun r _ => by
    rw [mul_div_assoc, mul_comm _ ((x - c) ^ r / _), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by
      rw [Nat.sub_right_comm, Nat.add_sub_cancel]; ring).trans
    ((intervalIntegral.integral_finsetSum fun r _ => hu₁.continuousOn_mul (by fun_prop : Continuous
      fun s : ℝ => (c - s) ^ (n - r) / (n - r).factorial * ((x - c) ^ r / r.factorial)
      ).continuousOn).symm.trans (intervalIntegral.integral_congr fun s _ => by
        rw [← Finset.sum_mul, sum_binomial_div_factorial, show x - c + (c - s) = x - s by ring])))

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
      rw [show ∫ s in a..x, (x - s) ^ n / n.factorial * u s = ∫ s in a..x, ∑ k ∈ Finset.range
          (n + 1), (x ^ k * (n.choose k / (n.factorial : ℝ))) * ((-s) ^ (n - k) * u s) from
          intervalIntegral.integral_congr fun _ _ => by
            rw [sub_eq_add_neg, add_pow, Finset.sum_div, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by ring,
        intervalIntegral.integral_finsetSum fun k _ => by
          simpa only [mul_assoc] using (hu.mono_set (uIcc_subset_uIcc_left hx)).continuousOn_mul
            (by fun_prop : Continuous fun s : ℝ =>
              (x ^ k * (n.choose k / (n.factorial : ℝ))) * (-s) ^ (n - k)).continuousOn]
      exact Finset.sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _

/-- If `u` is interval-integrable on `a..b`, `taylorRep m a d u` is continuous on `uIcc a b`. -/
theorem continuousOn_taylorRep (m : ℕ) {a b : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a b) : ContinuousOn (taylorRep m a d u) (uIcc a b) :=
  (by fun_prop : ContinuousOn (fun x => ∑ j ∈ Finset.range m, d j * (x - a) ^ j / j.factorial)
    (uIcc a b)).add (continuousOn_taylorRemainder (m - 1) hu)

private theorem integrable_taylorTriangle (n : ℕ) {a x : ℝ} (hax : a ≤ x) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a x) :
    Integrable (Function.uncurry fun t s => Set.indicator {p : ℝ × ℝ | p.snd ≤ p.fst}
      (fun p => (p.fst - p.snd) ^ n / n.factorial * u p.snd) (t, s))
      ((volume.restrict (Ioc a x)).prod (volume.restrict (Ioc a x))) := by
  have hu_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mp hu
  refine ((integrable_const ((x - a) ^ n / n.factorial)).mul_prod hu_Ioc.norm).mono'
    (((by fun_prop : Continuous fun p : ℝ × ℝ => (p.fst - p.snd) ^ n / n.factorial
      ).aestronglyMeasurable.mul hu_Ioc.aestronglyMeasurable.comp_snd).indicator
      (measurableSet_le measurable_snd measurable_fst)) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ⟨t, s⟩ ⟨ht, hs⟩
  dsimp only [Function.uncurry, Set.indicator]; split_ifs with hst
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity [sub_nonneg.mpr hst])]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hst) (by linarith [ht.right, hs.left]) n) (by positivity))
      (norm_nonneg _)
  · simpa using mul_nonneg (by positivity [sub_nonneg.mpr hax]) (norm_nonneg (u s))

private theorem taylorRemainder_succ_eq_integral_of_le (n : ℕ) {a x : ℝ} (hax : a ≤ x) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a x) :
    ∫ t in a..x, (∫ s in a..t, (t - s) ^ n / n.factorial * u s) =
      ∫ s in a..x, (x - s) ^ (n + 1) / (n + 1).factorial * u s := by
  set μ : Measure ℝ := volume.restrict (Ioc a x)
  let F : ℝ → ℝ → ℝ := fun t s => Set.indicator {p : ℝ × ℝ | p.snd ≤ p.fst}
    (fun p => (p.fst - p.snd) ^ n / n.factorial * u p.snd) (t, s)
  calc _ = ∫ t, ∫ s, F t s ∂μ ∂μ := by
        rw [intervalIntegral.integral_of_le hax]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [intervalIntegral.integral_of_le ht.left.le, show ∫ s, F t s ∂μ = ∫ s in Ioc a x,
          Set.indicator (Iic t) (fun s => (t - s) ^ n / n.factorial * u s) s from
          integral_congr_ae (Eventually.of_forall fun _ => by simp [F, Set.indicator]),
          integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          show Iic t ∩ Ioc a x = Ioc a t from Set.ext fun _ =>
            ⟨fun ⟨h1, h2⟩ => ⟨h2.left, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans ht.right⟩⟩]
    _ = ∫ s, ∫ t, F t s ∂μ ∂μ :=
        MeasureTheory.integral_integral_swap (integrable_taylorTriangle n hax hu)
    _ = _ := by
        rw [intervalIntegral.integral_of_le hax]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [show ∫ t, F t s ∂μ = ∫ t in Ioc a x, Set.indicator (Ici s)
          (fun t => (t - s) ^ n / n.factorial * u s) t from
          integral_congr_ae (Eventually.of_forall fun _ => by simp [F, Set.indicator]),
          integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          show Ici s ∩ Ioc a x = Icc s x from Set.ext fun _ =>
            ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.right⟩, fun ⟨h1, h2⟩ => ⟨h1, hs.left.trans_le h1, h2⟩⟩,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.right,
          intervalIntegral.integral_mul_const,
          intervalIntegral.integral_comp_sub_right (fun t => t ^ n / n.factorial) s, sub_self,
          integral_pow_div_factorial]

private theorem taylorRemainder_succ_eq_integral (n : ℕ) {a x : ℝ} {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a x) :
    ∫ t in a..x, (∫ s in a..t, (t - s) ^ n / n.factorial * u s) =
      ∫ s in a..x, (x - s) ^ (n + 1) / (n + 1).factorial * u s := by
  rcases le_total a x with hax | hxa
  · exact taylorRemainder_succ_eq_integral_of_le n hax hu
  · have hneg (f : ℝ → ℝ) (p q : ℝ) : ∫ s in (-p)..q, f (-s) = -∫ s in p..(-q), f s := by
      rw [intervalIntegral.integral_comp_neg f, neg_neg, intervalIntegral.integral_symm]
    have h := taylorRemainder_succ_eq_integral_of_le n (neg_le_neg hxa)
      ((by simpa [zero_sub] using hu.comp_sub_left 0 :
        IntervalIntegrable (fun s => u (-s)) volume (-a) (-x)).const_mul ((-1 : ℝ) ^ n))
    rwa [intervalIntegral.integral_congr fun t _ => by
        rw [show (fun s => (t - s) ^ n / n.factorial * ((-1 : ℝ) ^ n * u (-s))) =
            fun s => ((-t) - (-s)) ^ n / n.factorial * u (-s) from funext fun s => by
              rw [show (-t) - (-s) = (-1 : ℝ) * (t - s) by ring, mul_pow]; ring,
          hneg (fun s => ((-t) - s) ^ n / n.factorial * u s)],
      intervalIntegral.integral_neg,
      hneg (fun t => ∫ s in a..t, (t - s) ^ n / n.factorial * u s), neg_neg, neg_neg,
      show (fun s => (-x - s) ^ (n + 1) / (n + 1).factorial * ((-1 : ℝ) ^ n * u (-s))) =
        fun s => -((x - (-s)) ^ (n + 1) / (n + 1).factorial * u (-s)) from funext fun s => by
          rw [show x - (-s) = (-1 : ℝ) * (-x - s) by ring, mul_pow, pow_succ]; ring,
      intervalIntegral.integral_neg,
      hneg (fun s => (x - s) ^ (n + 1) / (n + 1).factorial * u s), neg_neg, neg_neg] at h

/-- Integral recurrence for `taylorRep`: for `1 ≤ m` and `u` interval-integrable on `a..x`,
`taylorRep (m + 1) a d u x = d 0 + ∫ t in a..x, taylorRep m a (fun k => d (k + 1)) u t`. -/
theorem taylorRep_succ_eq_integral {m : ℕ} (hm : 1 ≤ m) {a x : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hu : IntervalIntegrable u volume a x) :
    taylorRep (m + 1) a d u x = d 0 + ∫ t in a..x, taylorRep m a (fun k => d (k + 1)) u t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [taylorRep_def, Nat.add_sub_cancel, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, taylorRep_def,
    Nat.add_sub_cancel]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun t : ℝ =>
    ∑ k ∈ Finset.range (n + 1), d (k + 1) * (t - a) ^ k / k.factorial).intervalIntegrable a x)
    (continuousOn_taylorRemainder n hu).intervalIntegrable,
    intervalIntegral.integral_finsetSum fun k _ => (by fun_prop : Continuous fun t : ℝ =>
      d (k + 1) * (t - a) ^ k / k.factorial).intervalIntegrable a x,
    show ∑ k ∈ Finset.range (n + 1), ∫ t in a..x, d (k + 1) * (t - a) ^ k / k.factorial =
      ∑ k ∈ Finset.range (n + 1), d (k + 1) * (x - a) ^ (k + 1) / (k + 1).factorial from
      Finset.sum_congr rfl fun k _ => by
        simp_rw [mul_div_assoc, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun t => t ^ k / k.factorial) a, sub_self,
          integral_pow_div_factorial],
    taylorRemainder_succ_eq_integral n hu]; ring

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

private theorem taylorRep_eq_taylorRepPoly_eval_on_Ioo (m : ℕ) {a α β x : ℝ} (hαβ : α < β)
    (d : ℕ → ℝ) {u : ℝ → ℝ} (hu : IntervalIntegrable u volume α β)
    (hnot : ¬ IntervalIntegrable u volume a α) (hx : x ∈ Ioo α β) :
    taylorRep m a d u x = (taylorRepPoly m a d).eval x := by
  by_cases hlt : a < α
  · exact taylorRep_eq_poly_of_between m d hnot (Or.inl ⟨hlt.le, hx.left⟩)
  · have hgt : β < a := lt_of_not_ge fun hle => hnot (hu.mono_set (by
      rw [uIcc_of_le hαβ.le]; exact uIcc_subset_Icc ⟨not_lt.mp hlt, hle⟩ (left_mem_Icc.mpr hαβ.le)))
    exact taylorRep_eq_poly_of_between m d (fun hc => hnot (hc.trans hu.symm))
      (Or.inr ⟨hx.right, hgt.le⟩)

private theorem hasDerivAt_taylorRepPoly {m : ℕ} (hm : 1 ≤ m) (a : ℝ) (d : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun y => (taylorRepPoly m a d).eval y)
      ((taylorRepPoly (m - 1) a (fun k => d (k + 1))).eval x) x := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [taylorRepPoly_eval, Nat.add_sub_cancel]
  rw [show (fun y => ∑ j ∈ Finset.range (n + 1), d j * (y - a) ^ j / j.factorial) =
      fun y => (∑ k ∈ Finset.range n, d (k + 1) * (y - a) ^ (k + 1) / (k + 1).factorial) + d 0 from
    funext fun _ => by rw [Finset.sum_range_succ']; simp]
  refine (HasDerivAt.fun_sum fun k _ => ?_).add_const (d 0)
  have hd := ((((hasDerivAt_id x).sub_const a).pow (k + 1)).const_mul (d (k + 1))).div_const
    ((k + 1).factorial : ℝ)
  simpa only [id, Pi.pow_apply, show d (k + 1) * (((k + 1 : ℕ) : ℝ) * (x - a) ^ (k + 1 - 1) * 1) /
    ((k + 1).factorial : ℝ) = d (k + 1) * (x - a) ^ k / k.factorial by
      rw [Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul]; field_simp] using hd

private theorem iteratedDeriv_taylorRepPoly {m r : ℕ} (hrm : r ≤ m) (a : ℝ) (d : ℕ → ℝ) (x : ℝ) :
    iteratedDeriv r (fun y => (taylorRepPoly m a d).eval y) x =
      (taylorRepPoly (m - r) a (fun k => d (k + r))).eval x := by
  induction r generalizing m d x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun y => (taylorRepPoly m a d).eval y) =
        fun y => (taylorRepPoly (m - 1) a (fun j => d (j + 1))).eval y from
      funext fun y => (hasDerivAt_taylorRepPoly (by omega) a d y).deriv, ih (by omega)]
    simp only [Nat.sub_sub, add_comm 1 k, add_assoc]

private theorem hasDerivAt_taylorRep_of_intervalIntegrable {m : ℕ} (hm : 2 ≤ m) {a c b x : ℝ}
    (d : ℕ → ℝ) {u : ℝ → ℝ} (hu : IntervalIntegrable u volume a x)
    (hx : x ∈ Ioo c b) (hu_cb : IntervalIntegrable u volume c b) :
    HasDerivAt (taylorRep m a d u) (taylorRep (m - 1) a (fun k => d (k + 1)) u x) x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hcb : c ≤ b := hx.left.le.trans hx.right.le
  have hu_cx : IntervalIntegrable u volume c x := hu_cb.mono_set (by
    rw [uIcc_of_le hx.left.le, uIcc_of_le hcb]; exact Icc_subset_Icc_right hx.right.le)
  have hu_ac : IntervalIntegrable u volume a c := hu.trans hu_cx.symm
  let d' : ℕ → ℝ := fun r => taylorRep (k + 2 - r) a (fun j => d (j + r)) u c
  have hcont : ContinuousOn (taylorRep (k + 1) c (fun r => d' (r + 1)) u) (Icc c b) := by
    simpa [uIcc_of_le hcb] using continuousOn_taylorRep (k + 1) _ hu_cb
  refine ((intervalIntegral.integral_hasDerivAt_right (hcont.mono (by
      rw [uIcc_of_le hx.left.le]; exact Icc_subset_Icc_right hx.right.le)).intervalIntegrable
      ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hcont.continuousAt (Icc_mem_nhds hx.left hx.right))).const_add (d' 0)
    |>.congr_deriv (by
      symm; rw [show k + 2 - 1 = k + 1 by omega,
        taylorRep_changeBase (by omega : 1 ≤ k + 1) (d := fun j => d (j + 1)) hu_ac hu_cx]
      exact taylorRep_congr_ae (fun r _ => by
        dsimp only [d']; rw [show k + 2 - (r + 1) = k + 1 - r by omega]
        exact taylorRep_congr_ae (fun _ _ => by ring_nf) EventuallyEq.rfl) EventuallyEq.rfl)
    ).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.left hx.right] with y hy
  have hu_cy := hu_cb.mono_set (by
    rw [uIcc_of_le hy.left, uIcc_of_le hcb]; exact Icc_subset_Icc_right hy.right)
  rw [taylorRep_changeBase (by omega) hu_ac hu_cy, taylorRep_succ_eq_integral (by omega) d' hu_cy]

/-- For `2 ≤ m`, if `u` is integrable on a neighborhood of `x`, then `taylorRep m a d u` has
derivative `taylorRep (m - 1) a (fun k => d (k + 1)) u x` at `x`. -/
theorem hasDerivAt_taylorRep {m : ℕ} (hm : 2 ≤ m) {a x : ℝ} (d : ℕ → ℝ) {u : ℝ → ℝ}
    (hloc : IntegrableAtFilter u (𝓝 x) volume) :
    HasDerivAt (taylorRep m a d u) (taylorRep (m - 1) a (fun k => d (k + 1)) u x) x := by
  obtain ⟨S, hS_nhds, hS_int⟩ := hloc; obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hS_nhds
  have hx : x ∈ Ioo (x - δ / 2) (x + δ / 2) := ⟨by linarith, by linarith⟩
  have hu_cb : IntervalIntegrable u volume (x - δ / 2) (x + δ / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr (hS_int.mono_set fun _ ht =>
      hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.left],
        by linarith [ht.right]⟩)))
  by_cases hu : IntervalIntegrable u volume a x
  · exact hasDerivAt_taylorRep_of_intervalIntegrable hm d hu hx hu_cb
  · have hc_not : ¬ IntervalIntegrable u volume a (x - δ / 2) := fun hc => hu (hc.trans
      (hu_cb.mono_set (by
        rw [uIcc_of_le hx.left.le, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_right hx.right.le)))
    rw [taylorRep_eq_taylorRepPoly_eval_on_Ioo (m - 1) (by linarith) _ hu_cb hc_not hx]
    exact (hasDerivAt_taylorRepPoly (by omega) a d x).congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun _ hy =>
        taylorRep_eq_taylorRepPoly_eval_on_Ioo m (by linarith) d hu_cb hc_not hy)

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

private theorem finite_frontier_of_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    (hne : J.Nonempty) : (frontier J).Finite := by
  refine ((Set.finite_singleton (sSup J)).insert (sInf J)).subset fun x hx => by_contra fun h => ?_
  obtain ⟨y₁, hy₁, h1x⟩ : ∃ y₁ ∈ J, y₁ < x := (em (BddBelow J)).elim (fun hbb =>
    exists_lt_of_csInf_lt hne (((isClosed_Ici.closure_subset_iff.mpr fun _ hy =>
      csInf_le hbb hy) hx.left).lt_of_ne (Ne.symm fun e => h (Or.inl e))))
    fun hbb => not_bddBelow_iff.mp hbb x
  obtain ⟨y₃, hy₃, hx3⟩ : ∃ y₃ ∈ J, x < y₃ := (em (BddAbove J)).elim (fun hba =>
    exists_lt_of_lt_csSup hne (((isClosed_Iic.closure_subset_iff.mpr fun _ hy =>
      le_csSup hba hy) hx.left).lt_of_ne (fun e => h (Or.inr e))))
    fun hba => not_bddAbove_iff.mp hba x
  exact hx.right (mem_interior.mpr ⟨Ioo y₁ y₃, Ioo_subset_Icc_self.trans (hJ.out hy₁ hy₃),
    isOpen_Ioo, ⟨h1x, hx3⟩⟩)

/-- Almost everywhere on `ℝ`, for `r < m`, `iteratedDeriv r (taylorRep m a d u)` equals
`taylorRep (m - r) a (fun k => d (k + r)) u`, with no integrability hypothesis on `u`. -/
theorem iteratedDeriv_taylorRep_ae_eq {m r : ℕ} (hrm : r < m) (a : ℝ) (d : ℕ → ℝ) (u : ℝ → ℝ) :
    iteratedDeriv r (taylorRep m a d u) =ᵐ[volume]
      taylorRep (m - r) a (fun k => d (k + r)) u := by
  let J : Set ℝ := {x | IntervalIntegrable u volume a x}
  filter_upwards [compl_mem_ae_iff.mpr ((finite_frontier_of_ordConnected (J := J)
    ⟨fun _ hx _ hz _ hy => hx.trans ((hx.symm.trans hz).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le (hy.left.trans hy.right)]; exact hy)))⟩
    ⟨a, IntervalIntegrable.refl⟩).measure_zero volume)] with x hx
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
        taylorRep k a d' u y = (taylorRepPoly k a d').eval y := fun k d' y hy =>
      taylorRep_eq_poly_of_between k d' hc_not (by
        dsimp only [c]; split_ifs with hlt
        · rw [abs_of_neg (sub_neg.mpr hlt)] at ha_dist
          exact Or.inl ⟨by linarith, by linarith [hy.left]⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hlt))] at ha_dist
          exact Or.inr ⟨by linarith [hy.right], by linarith⟩)
    have hx_mem : x ∈ Ioo (x - δ / 4) (x + δ / 4) := ⟨by linarith, by linarith⟩
    rw [(show taylorRep m a d u =ᶠ[𝓝 x] (taylorRepPoly m a d).eval from
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx_mem) (hpoly m d)).iteratedDeriv_eq r,
      iteratedDeriv_taylorRepPoly hrm.le a d x, hpoly (m - r) _ x hx_mem]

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

private theorem lintegral_taylorKernel_row_le {m : ℕ} (hm : 1 ≤ m) {α β x : ℝ} (hx : x ∈ Icc α β) :
    ∫⁻ s in Icc α β, taylorKernel m x s ≤ ENNReal.ofReal ((β - α) ^ m / m.factorial) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, show ∫⁻ s in Ioc α β, taylorKernel (k + 1) x s =
      ∫⁻ s in Ioc α β, (Iic x).indicator (fun s => ENNReal.ofReal ((x - s) ^ k / k.factorial)) s
      from lintegral_congr fun _ => by simp [taylorKernel, Set.indicator],
    lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    show Iic x ∩ Ioc α β = Ioc α x from Set.ext fun _ =>
      ⟨fun ⟨h1, h2⟩ => ⟨h2.left, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hx.right⟩⟩,
    ← ofReal_integral_eq_lintegral_ofReal (by fun_prop : Continuous fun s : ℝ => _).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h =>
        by positivity [sub_nonneg.mpr h.right]),
    ← intervalIntegral.integral_of_le hx.left,
    intervalIntegral.integral_comp_sub_left (fun t => t ^ k / k.factorial) x, sub_self,
    integral_pow_div_factorial]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr hx.left) (by linarith [hx.right]) _) (by positivity))

private theorem lintegral_taylorKernel_col_le {m : ℕ} (hm : 1 ≤ m) {α β s : ℝ} (hs : s ∈ Icc α β) :
    ∫⁻ x in Icc α β, taylorKernel m x s ≤ ENNReal.ofReal ((β - α) ^ m / m.factorial) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show ∫⁻ x in Icc α β, taylorKernel (k + 1) x s = ∫⁻ x in Icc α β,
      (Ici s).indicator (fun x => ENNReal.ofReal ((x - s) ^ k / k.factorial)) x from
      lintegral_congr fun _ => by simp [taylorKernel, Set.indicator],
    lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    show Ici s ∩ Icc α β = Icc s β from Set.ext fun _ =>
      ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.right⟩, fun ⟨h1, h2⟩ => ⟨h1, hs.left.trans h1, h2⟩⟩,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun x : ℝ => _).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h =>
        by positivity [sub_nonneg.mpr h.left.le]),
    ← intervalIntegral.integral_of_le hs.right,
    intervalIntegral.integral_comp_sub_right (fun t => t ^ k / k.factorial) s, sub_self,
    integral_pow_div_factorial]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr hs.right) (by linarith [hs.left]) _) (by positivity))

private theorem lintegral_taylorKernel_mul_le {m : ℕ} (hm : 1 ≤ m) {α β : ℝ} {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Icc α β))) :
    ∫⁻ x in Icc α β, ∫⁻ s in Icc α β, taylorKernel m x s * g s ≤
      ENNReal.ofReal ((β - α) ^ m / m.factorial) * ∫⁻ s in Icc α β, g s :=
  calc ∫⁻ x in Icc α β, ∫⁻ s in Icc α β, taylorKernel m x s * g s
      = ∫⁻ s in Icc α β, (∫⁻ x in Icc α β, taylorKernel m x s) * g s := by
        rw [lintegral_lintegral_swap ((measurable_taylorKernel m).aemeasurable.mul hg.comp_snd)]
        exact lintegral_congr fun _ =>
          lintegral_mul_const _ ((measurable_taylorKernel m).comp measurable_prodMk_right)
    _ ≤ ∫⁻ s in Icc α β, ENNReal.ofReal ((β - α) ^ m / m.factorial) * g s := lintegral_mono_ae
        ((ae_restrict_mem measurableSet_Icc).mono fun _ hs =>
          mul_le_mul_left (lintegral_taylorKernel_col_le hm hs) _)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem eLpNorm_taylorRemainder_le_top {m : ℕ} (hm : 1 ≤ m) {α β : ℝ} {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Icc α β)))
    (hR : AEStronglyMeasurable (fun x => ∫ s in α..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s)
      (volume.restrict (Icc α β))) :
    eLpNorm (fun x => ∫ s in α..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s) ∞
        (volume.restrict (Icc α β)) ≤
      ENNReal.ofReal ((β - α) ^ m / m.factorial) * eLpNorm u ∞ (volume.restrict (Icc α β)) := by
  rw [eLpNorm_exponent_top hR, eLpNorm_exponent_top hu]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_restrict_mem measurableSet_Icc).mono fun x hx =>
    (eNorm_taylorRemainder_le_lintegral m hx u).trans ((lintegral_mono_ae
      ((eNorm_ae_le_eLpNormEssSup u _).mono fun _ hs => mul_le_mul_right hs _)).trans
      ((lintegral_mul_const _ ((measurable_taylorKernel m).comp measurable_prodMk_left)).trans_le
        (mul_le_mul_left (lintegral_taylorKernel_row_le hm hx) _))))

private theorem lintegral_taylorKernel_rpow_le {m : ℕ} (hm : 1 ≤ m) {α β r : ℝ} (hr : 1 < r)
    {u : ℝ → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (Icc α β))) {x : ℝ}
    (hx : x ∈ Icc α β) :
    (∫⁻ s in Icc α β, taylorKernel m x s * ‖u s‖ₑ) ^ r ≤
      ENNReal.ofReal ((β - α) ^ m / m.factorial) ^ (r - 1) *
        ∫⁻ s in Icc α β, taylorKernel m x s * ‖u s‖ₑ ^ r := by
  let q : ℝ := r / (r - 1)
  have hrq : r.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hr, by
    have : r ≠ 0 := (zero_lt_one.trans hr).ne'; dsimp only [q]; field_simp; ring⟩
  have hK : Measurable (taylorKernel m x) := (measurable_taylorKernel m).comp measurable_prodMk_left
  simp_rw [show ∀ s, taylorKernel m x s * ‖u s‖ₑ =
      taylorKernel m x s ^ (1 / q) * (taylorKernel m x s ^ (1 / r) * ‖u s‖ₑ) from fun _ => by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / r)
      (div_nonneg zero_le_one hrq.symm.nonneg) (div_nonneg zero_le_one hrq.nonneg),
      add_comm (1 / q), one_div, one_div, hrq.inv_add_inv_eq_one, ENNReal.rpow_one]]
  refine (ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc α β))
    hrq.symm (hK.pow_const (1 / q)).aemeasurable
    ((hK.pow_const (1 / r)).aemeasurable.mul hu.eNorm)) hrq.nonneg).trans ?_
  simp only [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hrq.nonneg, ← ENNReal.rpow_mul,
    one_div_mul_cancel hrq.symm.ne_zero, one_div_mul_cancel hrq.ne_zero, ENNReal.rpow_one,
    show 1 / q * r = r - 1 by
      have : r ≠ 0 := hrq.ne_zero; have : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
      dsimp only [q]; field_simp]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (lintegral_taylorKernel_row_le hm hx)
    (sub_nonneg.mpr hr.le)) _

private theorem eLpNorm_taylorRemainder_le_of_one_lt {m : ℕ} (hm : 1 ≤ m) {α β : ℝ} {p : ℝ≥0∞}
    (hp1 : 1 < p) (hptop : p ≠ ∞) {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Icc α β)))
    (hR : AEStronglyMeasurable (fun x => ∫ s in α..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s)
      (volume.restrict (Icc α β))) :
    eLpNorm (fun x => ∫ s in α..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s) p
        (volume.restrict (Icc α β)) ≤
      ENNReal.ofReal ((β - α) ^ m / m.factorial) * eLpNorm u p (volume.restrict (Icc α β)) := by
  set μ : Measure ℝ := volume.restrict (Icc α β); set r : ℝ := p.toReal
  set M : ℝ≥0∞ := ENNReal.ofReal ((β - α) ^ m / m.factorial)
  have hr : 1 < r := by simpa [r] using ENNReal.toReal_strict_mono hptop hp1
  have hr0 : 0 < r := zero_lt_one.trans hr
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1).ne' hptop hR,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1).ne' hptop hu]
  refine (ENNReal.rpow_le_rpow ((lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono
    fun _ hx => (ENNReal.rpow_le_rpow (eNorm_taylorRemainder_le_lintegral m hx u) hr0.le).trans
      (lintegral_taylorKernel_rpow_le hm hr hu hx))).trans ((lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr.le) ENNReal.ofReal_ne_top)).trans_le
      (mul_le_mul_right (lintegral_taylorKernel_mul_le hm (hu.eNorm.pow_const r)) _)))
    (by positivity)).trans_eq ?_
  rw [← mul_assoc, show M ^ (r - 1) * M = M ^ r by
    conv_lhs => rhs; rw [← ENNReal.rpow_one M]
    rw [← ENNReal.rpow_add_of_nonneg (r - 1) 1 (sub_nonneg.mpr hr.le) zero_le_one, sub_add_cancel],
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

private theorem intervalIntegrable_of_eLpNorm_ne_top {α β : ℝ} (hαβ : α ≤ β) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {u : ℝ → ℝ} (htop : eLpNorm u p (volume.restrict (Icc α β)) ≠ ∞) :
    IntervalIntegrable u volume α β :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hαβ).mpr (memLp_one_iff_integrable.mp
    (((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').mpr
      (lt_top_iff_ne_top.mpr htop)).mono_exponent hp))

private theorem restrict_Icc_eq_zero_of_not_lt {α β : ℝ} (hαβ : ¬ α < β) :
    volume.restrict (Icc α β) = 0 := by
  rw [Measure.restrict_eq_zero]; rcases lt_or_eq_of_le (not_lt.mp hαβ) with hlt | rfl <;> simp [*]

private theorem le_ofReal_mul_top {α β : ℝ} (hαβ : α < β) (m : ℕ) (x : ℝ≥0∞) :
    x ≤ ENNReal.ofReal ((β - α) ^ m / m.factorial) * ∞ := by
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity [sub_pos.mpr hαβ])).ne']; exact le_top

/-- Sharp local polynomial approximation in `Lᵖ[α, β]` at the left endpoint `α`, valid for all
`1 ≤ m` and `1 ≤ p ≤ ∞` with no integrability or measurability hypothesis on `u`. -/
theorem eLpNorm_taylorRep_sub_taylorRepPoly_le
    {m : ℕ} (hm : 1 ≤ m) (α β : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (d : ℕ → ℝ) (u : ℝ → ℝ) :
    eLpNorm (fun x => taylorRep m α d u x - (taylorRepPoly m α d).eval x) p
        (volume.restrict (Icc α β)) ≤
      ENNReal.ofReal ((β - α) ^ m / m.factorial) * eLpNorm u p (volume.restrict (Icc α β)) := by
  simp_rw [taylorRep_sub_taylorRepPoly_eval]
  by_cases hαβ : α < β
  · by_cases htop : eLpNorm u p (volume.restrict (Icc α β)) = ∞
    · rw [htop]; exact le_ofReal_mul_top hαβ m _
    · have hu_meas := aestronglyMeasurable_of_eLpNorm_ne_top htop
      have hR_meas : AEStronglyMeasurable
          (fun x => ∫ s in α..x, (x - s) ^ (m - 1) / (m - 1).factorial * u s)
          (volume.restrict (Icc α β)) := ContinuousOn.aestronglyMeasurable (by
          simpa [uIcc_of_le hαβ.le] using continuousOn_taylorRemainder (m - 1)
            (intervalIntegrable_of_eLpNorm_ne_top hαβ.le hp htop)) measurableSet_Icc
      rcases eq_or_ne p ∞ with rfl | hptop
      · exact eLpNorm_taylorRemainder_le_top hm hu_meas hR_meas
      · rcases eq_or_lt_of_le hp with rfl | hp1
        · rw [eLpNorm_one_eq_lintegral_eNorm hR_meas, eLpNorm_one_eq_lintegral_eNorm hu_meas]
          exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun _ hx =>
            eNorm_taylorRemainder_le_lintegral m hx u)).trans
            (lintegral_taylorKernel_mul_le hm hu_meas.eNorm)
        · exact eLpNorm_taylorRemainder_le_of_one_lt hm hp1 hptop hu_meas hR_meas
  · simp [restrict_Icc_eq_zero_of_not_lt hαβ]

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
    · rw [htop]; exact le_ofReal_mul_top hαβ m _
    · have hu_int := intervalIntegrable_of_eLpNorm_ne_top hαβ.le hp htop
      let d' : ℕ → ℝ := fun r => taylorRep (m - r) a (fun k => d (k + r)) u α
      rw [eLpNorm_congr_ae (show (fun x => taylorRep m a d u x - (taylorRepPoly m α d').eval x) =ᵐ[
          volume.restrict (Icc α β)]
          (fun x => taylorRep m α d' u x - (taylorRepPoly m α d').eval x) from
        (ae_restrict_mem measurableSet_Icc).mono fun _ hx => by
          dsimp only; rw [taylorRep_changeBase hm hu (hu_int.mono_set (by
            rw [uIcc_of_le hαβ.le]; exact uIcc_subset_Icc (left_mem_Icc.mpr hαβ.le) hx))])]
      exact eLpNorm_taylorRep_sub_taylorRepPoly_le hm α β hp d' u
  · simp [restrict_Icc_eq_zero_of_not_lt hαβ]

/-- Local polynomial approximation in `Lᵖ[α, β]` for `taylorRep m a d u` with arbitrary basepoint
`a`, `1 ≤ m`, and `1 ≤ p ≤ ∞`. -/
theorem exists_polynomial_eLpNorm_taylorRep_sub_le
    {m : ℕ} (hm : 1 ≤ m) (a α β : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) (d : ℕ → ℝ) (u : ℝ → ℝ) :
    ∃ P : ℝ[X], P.natDegree < m ∧
      eLpNorm (fun x => taylorRep m a d u x - P.eval x) p (volume.restrict (Icc α β)) ≤
        ENNReal.ofReal ((β - α) ^ m / m.factorial) * eLpNorm u p (volume.restrict (Icc α β)) := by
  by_cases hαβ : α < β
  · by_cases htop : eLpNorm u p (volume.restrict (Icc α β)) = ∞
    · exact ⟨0, by simpa using (by omega : 0 < m), by rw [htop]; exact le_ofReal_mul_top hαβ m _⟩
    · have hu_int := intervalIntegrable_of_eLpNorm_ne_top hαβ.le hp htop
      by_cases hu : IntervalIntegrable u volume a α
      · exact ⟨_, natDegree_taylorRepPoly_lt hm _ _,
          eLpNorm_taylorRep_sub_taylorRepPoly_changeBase_le hm hp d hu⟩
      · refine ⟨taylorRepPoly m a d, natDegree_taylorRepPoly_lt hm a d, ?_⟩
        rw [eLpNorm_congr_ae (show (fun x => taylorRep m a d u x - (taylorRepPoly m a d).eval x) =ᵐ[
            volume.restrict (Icc α β)] 0 by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
          exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => by
            dsimp only
            rw [taylorRep_eq_taylorRepPoly_eval_on_Ioo m hαβ d hu_int hu hx, sub_self,
              Pi.zero_apply]),
          eLpNorm_zero]; exact bot_le
  · exact ⟨0, by simpa using (by omega : 0 < m), by simp [restrict_Icc_eq_zero_of_not_lt hαβ]⟩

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

private theorem ofReal_le_eLpNormEssSup_Icc {α β M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℝ}
    (h : ∀ ε > 0, ∃ c d, c < d ∧ Ioo c d ⊆ Icc α β ∧ ∀ x ∈ Ioo c d, M - ε ≤ |f x|) :
    ENNReal.ofReal M ≤ eLpNormEssSup f (volume.restrict (Icc α β)) := by
  refine le_of_forall_lt fun b hb => ?_
  have hbr : b.toReal < M := by simpa [ENNReal.toReal_ofReal hM] using
    (ENNReal.toReal_lt_toReal (ne_top_of_lt hb) ENNReal.ofReal_ne_top).mpr hb
  obtain ⟨c, d, hcd, hsub, hf⟩ := h ((M - b.toReal) / 2) (by linarith)
  refine (show b < ENNReal.ofReal (M - (M - b.toReal) / 2) by
    conv_lhs => rw [← ENNReal.ofReal_toReal (ne_top_of_lt hb)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := b)])).mpr
      (by linarith)).trans_le (by_contra fun hlt => (by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
          Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne' :
          volume.restrict (Icc α β) (Ioo c d) ≠ 0) (measure_mono_null (fun x hx => not_lt.mpr
            ((ENNReal.ofReal_le_ofReal (hf x hx)).trans_eq (Real.eNorm_eq_ofReal_abs (f x)).symm))
        ((eNorm_ae_le_eLpNormEssSup f _).mono fun _ hx => hx.trans_lt (not_le.mp hlt))))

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
  rw [show (fun x : ℝ => taylorRep 2 0 0 (fun _ => 2) x - (taylorRepPoly 2 0 0).eval x) =
      fun x => x ^ 2 from funext fun x => by
        rw [taylorRep_sub_taylorRepPoly_eval, show (2 : ℕ) - 1 = 1 by rfl,
          intervalIntegral.integral_mul_const,
          intervalIntegral.integral_comp_sub_left (fun t => t ^ 1 / (1 : ℕ).factorial) x, sub_self,
          sub_zero, integral_pow_div_factorial]; norm_num [Nat.factorial],
    eLpNorm_exponent_top aestronglyMeasurable_const,
    eLpNormEssSup_const (2 : ℝ) (by simp [Measure.restrict_eq_zero, Real.volume_Icc]),
    Real.eNorm_of_nonneg (by norm_num), eLpNorm_exponent_top (by fun_prop),
    ← ENNReal.ofReal_mul (by positivity),
    show ((1 - 0 : ℝ) ^ 2 / Nat.factorial 2) * 2 = 1 by norm_num [Nat.factorial]]
  refine ofReal_le_eLpNormEssSup_Icc zero_le_one fun ε hε =>
    ⟨max 0 (1 - ε / 2), 1, max_lt zero_lt_one (by linarith),
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (le_max_left _ _)), fun x hx => ?_⟩
  rw [abs_of_nonneg (sq_nonneg x)]
  rcases le_or_gt (1 - ε / 2) 0 with _ | _ <;> nlinarith [(le_max_left (0 : ℝ) (1 - ε / 2)).trans_lt
    hx.left, (le_max_right (0 : ℝ) (1 - ε / 2)).trans_lt hx.left]

/-- Sharpness of the exponent `m`: for `m = 1` and `f x = x` on `[0, h]` (`0 < h`), every constant
`c` has `L^∞` error at least `h / 2`, so `h ^ 1` cannot be raised to `h ^ 2`. -/
example {h : ℝ} (hh : 0 < h) (c : ℝ) :
    ENNReal.ofReal (h / 2) ≤ eLpNorm (fun x : ℝ => x - c) ∞ (volume.restrict (Icc 0 h)) := by
  rw [eLpNorm_exponent_top (by fun_prop)]
  refine ofReal_le_eLpNormEssSup_Icc (by positivity) fun ε hε => ?_
  rcases le_total c (h / 2) with hc | hc
  · exact ⟨h - min (h / 2) ε, h, by linarith [lt_min (half_pos hh) hε],
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith [min_le_left (h / 2) ε])),
      fun x hx => by linarith [le_abs_self (x - c), hx.left, min_le_right (h / 2) ε]⟩
  · exact ⟨0, min (h / 2) ε, lt_min (half_pos hh) hε,
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith [min_le_left (h / 2) ε])),
      fun x hx => by linarith [neg_le_abs (x - c), hx.right, min_le_right (h / 2) ε]⟩

/-- Sharpness of `1 ≤ m`: at `m = 0` on `[0, 2]` with `u = 1` and `p = ∞`, the bound fails
(`1 < 2`). -/
example :
    ENNReal.ofReal ((2 - 0 : ℝ) ^ 0 / Nat.factorial 0) *
        eLpNorm (fun _ : ℝ => (1 : ℝ)) ∞ (volume.restrict (Icc 0 2)) <
      eLpNorm (fun x : ℝ => taylorRep 0 0 0 (fun _ => 1) x - (taylorRepPoly 0 0 0).eval x) ∞
        (volume.restrict (Icc 0 2)) := by
  rw [eLpNorm_exponent_top aestronglyMeasurable_const,
    eLpNormEssSup_const (1 : ℝ) (by simp [Measure.restrict_eq_zero, Real.volume_Icc]),
    show ENNReal.ofReal ((2 - 0 : ℝ) ^ 0 / Nat.factorial 0) * ‖(1 : ℝ)‖ₑ = 1 by
      norm_num [Nat.factorial, Real.eNorm_of_nonneg],
    show (fun x : ℝ => taylorRep 0 0 0 (fun _ => 1) x - (taylorRepPoly 0 0 0).eval x) = id from
      funext fun _ => by simp [taylorRep, taylorRepPoly],
    eLpNorm_exponent_top aestronglyMeasurable_id]
  exact (show (1 : ℝ≥0∞) < ENNReal.ofReal 2 by norm_num).trans_le
    (ofReal_le_eLpNormEssSup_Icc (by norm_num) fun ε hε =>
      ⟨max 0 (2 - ε), 2, max_lt (by norm_num) (by linarith),
        Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (le_max_left _ _)), fun x hx => by
          rw [id, abs_of_pos ((le_max_left _ _).trans_lt hx.left)]
          exact ((le_max_right _ _).trans_lt hx.left).le⟩)

/-- Sharpness of `1 ≤ p` in `eLpNorm_taylorRep_sub_taylorRepPoly_le`: at `m = 1`, `p = 1 / 2`,
`[0, 1]`, and `u = 1_{[0, 1/4]}`, we have `‖u‖_{1/2} = 1 / 16 < 9 / 64 ≤ ‖R‖_{1/2}`. -/
example :
    let u : ℝ → ℝ := Set.indicator (Icc 0 (1 / 4)) (fun _ => 1)
    ENNReal.ofReal ((1 - 0 : ℝ) ^ 1 / Nat.factorial 1) *
        eLpNorm u (1 / 2) (volume.restrict (Icc 0 1)) <
      eLpNorm (fun x => taylorRep 1 0 0 u x - (taylorRepPoly 1 0 0).eval x) (1 / 2)
        (volume.restrict (Icc 0 1)) := by
  intro u; set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hind : ∀ {s t c : ℝ}, 0 ≤ s → s ≤ t → t ≤ 1 → 0 ≤ c →
      eLpNorm ((Icc s t).indicator (fun _ => c)) (1 / 2) μ = ENNReal.ofReal (c * (t - s) ^ 2) :=
    fun hs hst ht hc => by
      rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet (by simp)
        (by rw [one_div]; exact ENNReal.inv_ne_top.mpr (by norm_num)),
        Measure.restrict_apply measurableSet_Icc,
        inter_eq_self_of_subset_left (Icc_subset_Icc hs ht), Real.volume_Icc,
        Real.eNorm_of_nonneg hc, show (1 : ℝ) / (1 / 2 : ℝ≥0∞).toReal = 2 by simp,
        ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hst) (by norm_num),
        ← ENNReal.ofReal_mul hc]; norm_cast
  rw [hind le_rfl (by norm_num) (by norm_num) zero_le_one, ← ENNReal.ofReal_mul (by positivity)]
  refine ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num [Nat.factorial]) :
    _ < ENNReal.ofReal (1 / 4 * (1 - 1 / 4) ^ 2)).trans_le ?_
  rw [← hind (by norm_num) (by norm_num) le_rfl (by norm_num)]
  refine eLpNorm_mono_eNorm
    (stronglyMeasurable_const.indicator measurableSet_Icc).aestronglyMeasurable fun x =>
      (em (x ∈ Icc (1 / 4 : ℝ) 1)).elim (fun hx => ?_) fun hx => by
        rw [indicator_of_notMem hx]; simp
  rw [indicator_of_mem hx, taylorRep_sub_taylorRepPoly_eval]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  rw [intervalIntegral.integral_of_le (by linarith [hx.left]), ← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc le_rfl hx.left), setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by norm_num)]; norm_num

end TauCeti
