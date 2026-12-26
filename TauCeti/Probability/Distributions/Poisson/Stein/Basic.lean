/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Isoperimetry
import TauCeti.Probability.Distributions.Poisson.SizeBias
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# The solution of the Stein equation for the Poisson law

For a rate `r : ℝ≥0` and a set `A ⊆ ℕ`, the *Stein equation* of the Poisson law `Po(r)` is the
first-order recurrence

  `r f(k + 1) - k f(k) = 1_A(k) - Po(r)(A)`.

Its left side is the Stein operator of `Po(r)`, whose integral against `Po(r)` vanishes for
bounded `f` (Chen's method). Evaluating the equation at a count `W` and taking expectations
writes `P(W ∈ A) - Po(r)(A)` as the expectation of the Stein operator applied to the solution, and
bounds on the increments of the solution then bound the total variation distance between the law
of `W` and `Po(r)`.

This file defines the solution

  `f_A(k) = (k - 1)! r^(-k) e^r (Po(r)(A ∩ {0, …, k - 1}) - Po(r)(A) Po(r)({0, …, k - 1}))`,

proves that for `r > 0` it is the unique solution of the Stein equation with `f_A(0) = 0`, and
proves the bound `|f_A(k + 1) - f_A(k)| ≤ (1 - e^(-r)) / r` on its increments, for every `A` and
every `k`. The constant is attained by `A = {0}` at `k = 0`, where the increment is
`f_{0}(1) = (1 - e^(-r)) / r`. It also proves the bound `|f_A(k)| ≤ min(1, r^(-1/2))` on the
solution itself.

The increment bound follows Ross. Writing `f_A(k)` as `g_A(k) / (k Po(r){k})`, the increment at
`k ≥ 1` is linear in the masses of `A` below `k`, at `k` and above `k`, with signs fixed by two
consequences of the size-bias identity of the Poisson law,
`TauCeti.Probability.coe_mul_poissonMeasure_real_Iio_le` and
`TauCeti.Probability.natCast_mul_poissonMeasure_real_Ioi_le`. This replaces Ross's
decomposition of `A` into singletons.

For the size bound, `f_A(k + 1)` is `(Po(r)(A ∩ U) - Po(r)(A) Po(r)(U)) / (r Po(r){k})` with
`U = {0, …, k}`, and the numerator is at most `Po(r)(U) Po(r)(Uᶜ)` in absolute value. The
isoperimetric inequalities `TauCeti.Probability.poissonMeasure_real_Iic_mul_Ioi_le_mul` and
`TauCeti.Probability.poissonMeasure_real_Iic_mul_Ioi_le_sqrt_mul` bound this product by `r Po(r){k}`
and by `√r Po(r){k}`.

## Main definitions

* `TauCeti.Probability.poissonSteinSolution r A`: the function `f_A`, which for `r > 0` solves
  the Stein equation.

## Main statements

* `TauCeti.Probability.poissonSteinSolution_stein`: for `r > 0`, `f_A` solves the Stein equation.
* `TauCeti.Probability.integral_poissonSteinSolution_stein`: integrated along a count `W`,
  `E[r f_A(W + 1) - W f_A(W)] = P(W ∈ A) - Po(r)(A)`.
* `TauCeti.Probability.eq_poissonSteinSolution_iff`: for `r > 0`, a function is `f_A` if and only
  if it vanishes at `0` and solves the Stein equation.
* `TauCeti.Probability.abs_poissonSteinSolution_succ_sub_le`: the increment bound
  `|f_A(k + 1) - f_A(k)| ≤ (1 - e^(-r)) / r`.
* `TauCeti.Probability.poissonSteinSolution_singleton_zero_one`: the bound is attained.
* `TauCeti.Probability.abs_poissonSteinSolution_sub_le`: the Lipschitz bound
  `|f_A(m) - f_A(n)| ≤ (1 - e^(-r)) / r * |m - n|`.
* `TauCeti.Probability.abs_poissonSteinSolution_le_inv_sub`: the decay
  `|f_A(k)| ≤ (k - r)⁻¹` for `k > r`.
* `TauCeti.Probability.exists_abs_poissonSteinSolution_le`: `f_A` is bounded.
* `TauCeti.Probability.abs_poissonSteinSolution_le`: the size bound
  `|f_A(k)| ≤ min(1, r^(-1/2))`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Lemmas 4.2 and 4.4.
* A. D. Barbour, L. Holst and S. Janson, *Poisson Approximation*, Oxford University Press, 1992,
  Lemma 1.1.1.
* L. H. Y. Chen, *Poisson approximation for dependent trials*, Annals of Probability 3 (1975),
  534–545.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Nat

namespace TauCeti.Probability

/-- The Poisson Stein solution
`f_A(k) = (k - 1)! r^(-k) e^r (Po(r)(A ∩ {0, …, k - 1}) - Po(r)(A) Po(r)({0, …, k - 1}))`.
For `r > 0` it solves the Stein equation `r f(k + 1) - k f(k) = 1_A(k) - Po(r)(A)` of the
Poisson law of rate `r`. Its value at `k = 0` is `0`. At `r = 0` it is `0` by convention and is
not in general a solution: there the equation reads `-k f(k) = 1_A(k) - 1_A(0)`. -/
noncomputable def poissonSteinSolution (r : ℝ≥0) (A : Set ℕ) (k : ℕ) : ℝ :=
  ((k - 1)! : ℝ) / (r : ℝ) ^ k * Real.exp r *
    ((poissonMeasure r).real (A ∩ Iio k) -
      (poissonMeasure r).real A * (poissonMeasure r).real (Iio k))

/-- The defining formula of the Poisson Stein solution. -/
theorem poissonSteinSolution_def (r : ℝ≥0) (A : Set ℕ) (k : ℕ) :
    poissonSteinSolution r A k =
      ((k - 1)! : ℝ) / (r : ℝ) ^ k * Real.exp r *
        ((poissonMeasure r).real (A ∩ Iio k) -
          (poissonMeasure r).real A * (poissonMeasure r).real (Iio k)) :=
  (rfl)

/-- The Poisson Stein solution vanishes at `0`. -/
@[simp]
theorem poissonSteinSolution_zero_right (r : ℝ≥0) (A : Set ℕ) : poissonSteinSolution r A 0 = 0 := by
  simp [poissonSteinSolution_def]

/-- The Poisson Stein solution of rate `0` vanishes identically. -/
@[simp]
theorem poissonSteinSolution_zero_left (A : Set ℕ) : poissonSteinSolution 0 A = 0 := by
  funext k
  rcases k with _ | k
  · exact poissonSteinSolution_zero_right 0 A
  · simp [poissonSteinSolution_def]

/-- The Poisson Stein solution divided out by the Poisson mass:
`f_A(k) = (Po(r)(A ∩ {0, …, k - 1}) - Po(r)(A) Po(r)({0, …, k - 1})) / (k Po(r){k})`. -/
theorem poissonSteinSolution_eq_div (r : ℝ≥0) (A : Set ℕ) (k : ℕ) :
    poissonSteinSolution r A k =
      ((poissonMeasure r).real (A ∩ Iio k) -
          (poissonMeasure r).real A * (poissonMeasure r).real (Iio k)) /
        (k * (poissonMeasure r).real {k}) := by
  rcases k with _ | k
  · simp
  · rw [Nat.cast_add_one, add_one_mul_poissonMeasure_real_singleton_add_one,
      poissonMeasure_real_singleton, poissonSteinSolution_def, Nat.add_sub_cancel]
    simp only [Real.exp_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring

/-- A finite measure on `ℕ` is additive over a disjoint decomposition given pointwise. -/
private theorem measureReal_eq_add {μ : Measure ℕ} [IsFiniteMeasure μ] {s t u : Set ℕ}
    (hs : ∀ n, n ∈ s ↔ n ∈ t ∨ n ∈ u) (hd : ∀ n ∈ t, n ∉ u) :
    μ.real s = μ.real t + μ.real u := by
  rw [show s = t ∪ u from Set.ext hs, measureReal_union (Set.disjoint_left.2 hd) .of_discrete]

/-- For `r ≠ 0`,
`r f_A(k + 1) = (Po(r)(A ∩ {0, …, k}) - Po(r)(A) Po(r)({0, …, k})) / Po(r){k}`. -/
private theorem coe_mul_poissonSteinSolution_add_one {r : ℝ≥0} (hr : r ≠ 0) (A : Set ℕ)
    (k : ℕ) :
    (r : ℝ) * poissonSteinSolution r A (k + 1) =
      ((poissonMeasure r).real (A ∩ Iio (k + 1)) -
          (poissonMeasure r).real A * (poissonMeasure r).real (Iio (k + 1))) /
        (poissonMeasure r).real {k} := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  rw [poissonSteinSolution_eq_div, Nat.cast_add_one,
    add_one_mul_poissonMeasure_real_singleton_add_one, ← mul_div_assoc,
    mul_div_mul_left _ _ hr']

/-- `k f_A(k) = (Po(r)(A ∩ {0, …, k - 1}) - Po(r)(A) Po(r)({0, …, k - 1})) / Po(r){k}`. -/
private theorem natCast_mul_poissonSteinSolution (r : ℝ≥0) (A : Set ℕ) (k : ℕ) :
    (k : ℝ) * poissonSteinSolution r A k =
      ((poissonMeasure r).real (A ∩ Iio k) -
          (poissonMeasure r).real A * (poissonMeasure r).real (Iio k)) /
        (poissonMeasure r).real {k} := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [poissonSteinSolution_eq_div, ← mul_div_assoc,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hk)]

/-- For `r > 0`, the Poisson Stein solution solves the Stein equation
`r f_A(k + 1) - k f_A(k) = 1_A(k) - Po(r)(A)` at every `k`. -/
theorem poissonSteinSolution_stein {r : ℝ≥0} (hr : 0 < r) (A : Set ℕ) (k : ℕ) :
    (r : ℝ) * poissonSteinSolution r A (k + 1) - (k : ℝ) * poissonSteinSolution r A k =
      A.indicator 1 k - (poissonMeasure r).real A := by
  have hπ := poissonMeasure_real_singleton_pos k hr
  rw [coe_mul_poissonSteinSolution_add_one hr.ne', natCast_mul_poissonSteinSolution, ← sub_div,
    div_eq_iff hπ.ne', Measure.measureReal_inter_Iio_add_one, Measure.measureReal_Iio_add_one]
  by_cases hk : k ∈ A <;> simp [hk] <;> ring

/-- The Stein equation integrated along a count: for `r > 0` and an almost everywhere measurable
`W : Ω → ℕ` on a probability space,
`E[r f_A(W + 1) - W f_A(W)] = P(W ∈ A) - Po(r)(A)`. -/
theorem integral_poissonSteinSolution_stein {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℕ} (hW : AEMeasurable W P) {r : ℝ≥0} (hr : 0 < r)
    (A : Set ℕ) :
    ∫ ω, ((r : ℝ) * poissonSteinSolution r A (W ω + 1) -
        (W ω : ℝ) * poissonSteinSolution r A (W ω)) ∂P =
      (P.map W).real A - (poissonMeasure r).real A := by
  simp_rw [poissonSteinSolution_stein hr]
  rw [← integral_map (f := fun k ↦ A.indicator 1 k - (poissonMeasure r).real A) hW
      measurable_from_nat.aestronglyMeasurable,
    integral_sub (f := A.indicator 1) ((integrable_const 1).indicator .of_discrete)
      (integrable_const _),
    integral_indicator_one .of_discrete, integral_const, probReal_univ, one_smul]

/-- For `r > 0`, the Poisson Stein solution is the unique solution of the Stein equation that
vanishes at `0`. -/
theorem eq_poissonSteinSolution_iff {r : ℝ≥0} (hr : 0 < r) {A : Set ℕ} {f : ℕ → ℝ} :
    f = poissonSteinSolution r A ↔
      f 0 = 0 ∧ ∀ k, (r : ℝ) * f (k + 1) - (k : ℝ) * f k =
        A.indicator 1 k - (poissonMeasure r).real A := by
  constructor
  · rintro rfl
    exact ⟨poissonSteinSolution_zero_right r A, poissonSteinSolution_stein hr A⟩
  · rintro ⟨h0, hf⟩
    funext k
    induction k with
    | zero => rw [h0, poissonSteinSolution_zero_right]
    | succ k ih =>
      have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      have h := hf k
      rw [ih, ← poissonSteinSolution_stein hr A k] at h
      exact mul_left_cancel₀ hr' (by linarith)

/-- The value of the Poisson Stein solution at `1`: `f_A(1) = (1_A(0) - Po(r)(A)) / r`. At `r = 0`
both sides vanish. -/
theorem poissonSteinSolution_one (r : ℝ≥0) (A : Set ℕ) :
    poissonSteinSolution r A 1 = (A.indicator 1 0 - (poissonMeasure r).real A) / r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rw [eq_div_iff (by exact_mod_cast hr), mul_comm]
  simpa using poissonSteinSolution_stein (pos_iff_ne_zero.2 hr) A 0

/-- For `A = {0}` the increment of the Poisson Stein solution at `0` is `(1 - e^(-r)) / r`, so
the bound `abs_poissonSteinSolution_succ_sub_le` is attained. -/
theorem poissonSteinSolution_singleton_zero_one (r : ℝ≥0) :
    poissonSteinSolution r {0} 1 = (1 - Real.exp (-(r : ℝ))) / r := by
  simp [poissonSteinSolution_one, poissonMeasure_real_singleton_zero]

/-- The algebra behind the increment bound. Here `a`, `b` and `c` are the masses of `A` below `k`,
at `k` and above `k`, `l`, `π` and `u` those of the whole of `ℕ`, and `m` the mass of `{1, …, k}`;
`h₁` and `h₀` express `F₁ = f_A(k + 1)` and `F₀ = f_A(k)` through them. The increment is linear in
`(a, b, c)`, and the two size-bias inequalities `hlm` and `hku` fix the signs of its coefficients,
so its extreme values are attained at `(0, π, 0)` and at `(l, 0, u)`. -/
private theorem abs_sub_le_of_masses {k r π l u m a b c F₁ F₀ : ℝ} (hk : 0 ≤ k) (hr : 0 < r)
    (hπ : 0 < π) (ha : 0 ≤ a) (hal : a ≤ l) (hb : 0 ≤ b) (hbπ : b ≤ π) (hc : 0 ≤ c)
    (hcu : c ≤ u) (hm : 0 ≤ m) (htot : l + π + u = 1) (hml : m ≤ l + π)
    (hlm : r * l ≤ k * m) (hku : k * u ≤ r * (π + u))
    (h₁ : r * F₁ = (a + b - (a + b + c) * (l + π)) / π) (h₀ : k * F₀ = (a - (a + b + c) * l) / π)
    (hF₀ : k = 0 → F₀ = 0) :
    |F₁ - F₀| ≤ (m + u) / r := by
  rw [eq_div_iff hπ.ne'] at h₁ h₀
  obtain rfl : u = 1 - l - π := by linarith
  rcases hk.lt_or_eq with hk | rfl
  · -- The increment times `r k π` is `k g₁ - r g₀`, bounded by `k π (m + u)`.
    have hD : 0 < r * k * π := by positivity
    have hγ : r * l ≤ k * (l + π) := hlm.trans (mul_le_mul_of_nonneg_left hml hk.le)
    have hβ : 0 ≤ k * (1 - l - π) + r * l := by nlinarith
    have hX : (F₁ - F₀) * (r * k * π) =
        k * (a + b - (a + b + c) * (l + π)) - r * (a - (a + b + c) * l) := by
      linear_combination k * h₁ - r * h₀
    have key : |(F₁ - F₀) * (r * k * π)| ≤ k * π * (m + (1 - l - π)) := by
      rw [hX, abs_le]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 hal) (sub_nonneg.2 hku), mul_nonneg hb hβ,
          mul_nonneg (sub_nonneg.2 hcu) (sub_nonneg.2 hγ), mul_nonneg hπ.le (sub_nonneg.2 hlm)]
      · nlinarith [mul_nonneg ha (sub_nonneg.2 hku), mul_nonneg hc (sub_nonneg.2 hγ),
          mul_nonneg (sub_nonneg.2 hbπ) hβ, mul_nonneg hπ.le (sub_nonneg.2 hlm)]
    refine le_of_mul_le_mul_right ?_ hD
    rw [abs_mul, abs_of_pos hD] at key
    calc |F₁ - F₀| * (r * k * π) ≤ k * π * (m + (1 - l - π)) := key
      _ = (m + (1 - l - π)) / r * (r * k * π) := by field_simp
  · -- At `k = 0` nothing lies below `k`, and `f_A(1) r π = b (1 - π) - c π`.
    rw [hF₀ rfl, sub_zero]
    obtain rfl : l = 0 := by nlinarith
    obtain rfl : a = 0 := le_antisymm hal ha
    have hD : 0 < r * π := by positivity
    have key : |F₁ * (r * π)| ≤ π * (m + (1 - 0 - π)) := by
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hb (sub_nonneg.2 hcu), mul_nonneg hc hπ.le,
        mul_nonneg (sub_nonneg.2 hbπ) (sub_nonneg.2 hcu), mul_nonneg hπ.le hm]
    refine le_of_mul_le_mul_right ?_ hD
    rw [abs_mul, abs_of_pos hD] at key
    calc |F₁| * (r * π) ≤ π * (m + (1 - 0 - π)) := key
      _ = (m + (1 - 0 - π)) / r * (r * π) := by field_simp

/-- The increments of the Poisson Stein solution are bounded by the Stein factor:
`|f_A(k + 1) - f_A(k)| ≤ (1 - e^(-r)) / r` for every rate `r`, every `A ⊆ ℕ` and every `k`. At
`r = 0` both sides vanish. -/
theorem abs_poissonSteinSolution_succ_sub_le (r : ℝ≥0) (A : Set ℕ) (k : ℕ) :
    |poissonSteinSolution r A (k + 1) - poissonSteinSolution r A k| ≤
      (1 - Real.exp (-(r : ℝ))) / r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hπ : 0 < Po(r).real {k} := poissonMeasure_real_singleton_pos k (pos_iff_ne_zero.2 hr)
  -- Split `A` and `ℕ` at `k`.
  have hAk := Measure.measureReal_inter_Iio_add_one Po(r) A k
  have hA : Po(r).real A = Po(r).real (A ∩ Iio (k + 1)) + Po(r).real (A ∩ Ioi k) :=
    measureReal_eq_add (fun n ↦ by simp only [mem_inter_iff, mem_Iio, mem_Ioi]; grind)
      (fun n ↦ by simp only [mem_inter_iff, mem_Iio, mem_Ioi]; omega)
  have hI := Measure.measureReal_Iio_add_one Po(r) k
  have htot : Po(r).real (Iio (k + 1)) + Po(r).real (Ioi k) = 1 := by
    rw [← probReal_univ (μ := Po(r))]
    exact (measureReal_eq_add (fun n ↦ by simp only [mem_univ, mem_Iio, mem_Ioi, true_iff]; omega)
      (fun n ↦ by simp only [mem_Iio, mem_Ioi]; omega)).symm
  have hM : 1 - Real.exp (-(r : ℝ)) = Po(r).real (Ioc 0 k) + Po(r).real (Ioi k) := by
    rw [← poissonMeasure_real_tail_zero]
    exact measureReal_eq_add (fun n ↦ by simp only [mem_ofPred_eq, mem_Ioc, mem_Ioi]; omega)
      (fun n ↦ by simp only [mem_Ioc, mem_Ioi]; omega)
  have hku : (k : ℝ) * Po(r).real (Ioi k) ≤ r * (Po(r).real {k} + Po(r).real (Ioi k)) := by
    rw [← measureReal_eq_add (s := Ici k) (t := {k}) (u := Ioi k)
      (fun n ↦ by simp only [mem_Ici, mem_singleton_iff, mem_Ioi]; omega)
      (fun n ↦ by simp only [mem_singleton_iff, mem_Ioi]; omega)]
    exact natCast_mul_poissonMeasure_real_Ioi_le r k
  have h₁ := coe_mul_poissonSteinSolution_add_one hr A k
  have h₀ := natCast_mul_poissonSteinSolution r A k
  rw [hA, hAk, hI] at h₁
  rw [hA, hAk] at h₀
  rw [hM]
  exact abs_sub_le_of_masses (Nat.cast_nonneg k) (by positivity) hπ measureReal_nonneg
    (measureReal_mono inter_subset_right) measureReal_nonneg
    (measureReal_mono inter_subset_right) measureReal_nonneg
    (measureReal_mono inter_subset_right) measureReal_nonneg (by linarith)
    (hI ▸ measureReal_mono fun n hn ↦ by simp only [mem_Ioc, mem_Iio] at hn ⊢; omega)
    (coe_mul_poissonMeasure_real_Iio_le r k) hku
    h₁ h₀ fun hk ↦ by simp [Nat.cast_eq_zero.1 hk]

/-- The Poisson Stein solution is Lipschitz with the Stein factor as constant:
`|f_A(m) - f_A(n)| ≤ (1 - e^(-r)) / r * |m - n|` for every rate `r`, every `A ⊆ ℕ` and all
`m, n`. -/
theorem abs_poissonSteinSolution_sub_le (r : ℝ≥0) (A : Set ℕ) (m n : ℕ) :
    |poissonSteinSolution r A m - poissonSteinSolution r A n| ≤
      (1 - Real.exp (-(r : ℝ))) / r * |(m : ℝ) - n| := by
  wlog h : n ≤ m generalizing m n
  · rw [abs_sub_comm, abs_sub_comm (m : ℝ)]
    exact this n m (le_of_not_ge h)
  have key := dist_le_Ico_sum_of_dist_le (f := poissonSteinSolution r A) h
    (d := fun _ ↦ (1 - Real.exp (-(r : ℝ))) / r) fun _ _ ↦ by
      rw [dist_comm, Real.dist_eq]
      exact abs_poissonSteinSolution_succ_sub_le r A _
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, dist_comm, Real.dist_eq] at key
  rwa [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h)), mul_comm, ← Nat.cast_sub h]

/-- Beyond the rate, the Poisson Stein solution is bounded by the inverse of the distance to the
rate: `|f_A(k)| ≤ (k - r)⁻¹` for `r < k`. In particular `f_A(k)` tends to `0` as `k → ∞`. -/
theorem abs_poissonSteinSolution_le_inv_sub (r : ℝ≥0) (A : Set ℕ) {k : ℕ} (hk : (r : ℝ) < k) :
    |poissonSteinSolution r A k| ≤ ((k : ℝ) - r)⁻¹ := by
  have hkr : 0 < (k : ℝ) - r := sub_pos.2 hk
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hk0 : (0 : ℝ) < k := r.coe_nonneg.trans_lt hk
  have hπ : 0 < Po(r).real {k} := poissonMeasure_real_singleton_pos k (pos_iff_ne_zero.2 hr)
  -- Split `A` and `ℕ` at `k`, and the tail from `k` at `k`.
  have hA : Po(r).real A = Po(r).real (A ∩ Iio k) + Po(r).real (A ∩ Ici k) := by
    rw [← compl_Iio, ← Set.sdiff_eq, measureReal_inter_add_sdiff .of_discrete]
  have htot : Po(r).real (Iio k) + Po(r).real (Ici k) = 1 := by
    simpa only [compl_Iio] using probReal_add_probReal_compl (μ := Po(r)) (s := Iio k) .of_discrete
  have hIci : Po(r).real (Ici k) = Po(r).real {k} + Po(r).real (Ioi k) :=
    measureReal_eq_add (fun n ↦ by simp only [mem_Ici, mem_singleton_iff, mem_Ioi]; omega)
      (fun n ↦ by simp only [mem_singleton_iff, mem_Ioi]; omega)
  have hku := natCast_mul_poissonMeasure_real_Ioi_le r k
  have h₀ := natCast_mul_poissonSteinSolution r A k
  rw [hA, eq_div_iff hπ.ne'] at h₀
  set F := poissonSteinSolution r A k
  set a := Po(r).real (A ∩ Iio k)
  set c := Po(r).real (A ∩ Ici k)
  set L := Po(r).real (Iio k)
  set U := Po(r).real (Ici k)
  have ha : 0 ≤ a := measureReal_nonneg
  have hc : 0 ≤ c := measureReal_nonneg
  have hal : a ≤ L := measureReal_mono inter_subset_right
  have hcu : c ≤ U := measureReal_mono inter_subset_right
  have hL : 0 ≤ L := measureReal_nonneg
  have hU : 0 ≤ U := measureReal_nonneg
  -- `k π f_A(k) = a U - c L`, of absolute value at most `L U ≤ U`, and `U (k - r) ≤ k π`.
  have hkπ : 0 < (k : ℝ) * Po(r).real {k} := mul_pos hk0 hπ
  have hF : F * ((k : ℝ) * Po(r).real {k}) = a * U - c * L := by
    linear_combination h₀ - a * htot
  rw [← one_div, le_div_iff₀ hkr]
  refine le_of_mul_le_mul_right ?_ hkπ
  calc |F| * ((k : ℝ) - r) * ((k : ℝ) * Po(r).real {k}) = |a * U - c * L| * ((k : ℝ) - r) := by
        rw [← hF, abs_mul, abs_of_pos hkπ]
        ring
    _ ≤ U * ((k : ℝ) - r) := by
        refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hkr.le <;>
          nlinarith [mul_le_mul_of_nonneg_left hcu hL, mul_le_mul_of_nonneg_right hal hU]
    _ ≤ 1 * ((k : ℝ) * Po(r).real {k}) := by
        have : (k : ℝ) * U = k * Po(r).real {k} + k * Po(r).real (Ioi k) := by rw [hIci]; ring
        linarith

/-- The Poisson Stein solution is bounded, for every rate `r` and every `A ⊆ ℕ`. -/
theorem exists_abs_poissonSteinSolution_le (r : ℝ≥0) (A : Set ℕ) :
    ∃ C, ∀ k, |poissonSteinSolution r A k| ≤ C := by
  have h : ∀ᶠ k : ℕ in Filter.atTop, |poissonSteinSolution r A k| ≤ 1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((r : ℝ) + 1)] with k h
    exact (abs_poissonSteinSolution_le_inv_sub r A (by linarith)).trans
      (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨C, hC⟩ := (Filter.isBoundedUnder_of_eventually_le h).bddAbove_range
  exact ⟨C, fun k ↦ hC ⟨k, rfl⟩⟩

/-- The size of the Poisson Stein solution against the isoperimetric product:
`r |f_A(m + 1)| Po(r){m} ≤ Po(r)({0, …, m}) Po(r)({m + 1, …})`. -/
private theorem coe_mul_abs_poissonSteinSolution_add_one_mul_le {r : ℝ≥0} (hr : r ≠ 0)
    (A : Set ℕ) (m : ℕ) :
    r * |poissonSteinSolution r A (m + 1)| * Po(r).real {m} ≤
      Po(r).real (Iic m) * Po(r).real (Ioi m) := by
  have hπ := poissonMeasure_real_singleton_pos m (pos_iff_ne_zero.2 hr)
  have h := coe_mul_poissonSteinSolution_add_one hr A m
  rw [show (Iio (m + 1) : Set ℕ) = Iic m by ext; simp] at h
  have hA : Po(r).real A = Po(r).real (A ∩ Iic m) + Po(r).real (A \ Iic m) :=
    (measureReal_inter_add_sdiff (s := A) measurableSet_Iic).symm
  have h₁ : Po(r).real (A ∩ Iic m) ≤ Po(r).real (Iic m) := measureReal_mono inter_subset_right
  have h₂ : Po(r).real (A \ Iic m) ≤ Po(r).real (Ioi m) :=
    measureReal_mono fun n hn ↦ by simpa using hn.2
  have htot : Po(r).real (Iic m) + Po(r).real (Ioi m) = 1 := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    ring
  have ha : 0 ≤ Po(r).real (A ∩ Iic m) := measureReal_nonneg
  have hb : 0 ≤ Po(r).real (A \ Iic m) := measureReal_nonneg
  rw [← abs_of_nonneg (NNReal.coe_nonneg r), ← abs_mul, h, abs_div, abs_of_pos hπ,
    div_mul_cancel₀ _ hπ.ne', hA, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₁ hb, mul_le_mul_of_nonneg_left h₂ ha]

/-- The Poisson Stein solution is bounded by `1`: `|f_A(k)| ≤ 1` for every rate `r`, every
`A ⊆ ℕ` and every `k`. -/
theorem abs_poissonSteinSolution_le_one (r : ℝ≥0) (A : Set ℕ) (k : ℕ) :
    |poissonSteinSolution r A k| ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases k with _ | m
  · simp
  have hπ := poissonMeasure_real_singleton_pos m (pos_iff_ne_zero.2 hr)
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr)
  have h := (coe_mul_abs_poissonSteinSolution_add_one_mul_le hr A m).trans
    (poissonMeasure_real_Iic_mul_Ioi_le_mul r m)
  refine le_of_mul_le_mul_right ?_ (mul_pos hr' hπ)
  linarith

/-- **The size bound on the Poisson Stein solution.** For every rate `r`, every `A ⊆ ℕ` and every
`k`, `|f_A(k)| ≤ min(1, r^(-1/2))`. At `r = 0` both sides vanish. -/
theorem abs_poissonSteinSolution_le (r : ℝ≥0) (A : Set ℕ) (k : ℕ) :
    |poissonSteinSolution r A k| ≤ min 1 ((r : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine le_min (abs_poissonSteinSolution_le_one r A k) ?_
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases k with _ | m
  · simp only [poissonSteinSolution_zero_right, abs_zero]
    positivity
  have hπ := poissonMeasure_real_singleton_pos m (pos_iff_ne_zero.2 hr)
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr)
  have hs : 0 < √(r : ℝ) := Real.sqrt_pos.2 hr'
  have h := (coe_mul_abs_poissonSteinSolution_add_one_mul_le hr A m).trans
    (poissonMeasure_real_Iic_mul_Ioi_le_sqrt_mul r m)
  have h₁ : (r : ℝ) * |poissonSteinSolution r A (m + 1)| ≤ √(r : ℝ) :=
    le_of_mul_le_mul_right h hπ
  have h₂ : √(r : ℝ) * (√(r : ℝ) * |poissonSteinSolution r A (m + 1)|) ≤ √(r : ℝ) * 1 := by
    rw [← mul_assoc, Real.mul_self_sqrt hr'.le]
    linarith
  rw [Real.rpow_neg hr'.le, ← Real.sqrt_eq_rpow, ← one_div, le_div_iff₀ hs, mul_comm]
  exact le_of_mul_le_mul_left h₂ hs

end TauCeti.Probability
