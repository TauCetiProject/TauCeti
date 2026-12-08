/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Polynomial.Runge.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Interval
import TauCeti.Data.Nat.Choose.Central
import TauCeti.LinearAlgebra.Lagrange

/-!
# Runge's phenomenon at equally spaced points

Let `xⱼ = -1 + 2 j / n`, `0 ≤ j ≤ n`, be the `n + 1` equally spaced points of `[-1, 1]`
(`TauCeti.equispacedNode`) and `ω = ∏ⱼ (X - xⱼ)` their node polynomial. Interpolating Runge's
function `1 / (1 + 25 x ^ 2)` at these points errs at `x` by `ω(x) Im((ω(i / 5) (x - i / 5))⁻¹) / 5`
(`TauCeti.rungeFunction_sub_eval_interpolate`), so its size near `1` is governed by the quotient of
`|ω|` at the midpoint `1 - 1 / n` of the last gap and at `i / 5`. This file bounds both factors and
shows that the error at `1 - 1 / n` grows at least like `(7 / 5) ^ n`.

* At the midpoint, `|1 - 1 / n - xⱼ| = |2 (n - j) - 1| / n`, so
  `|ω(1 - 1 / n)| = 1 · 3 ⋯ (2 n - 1) / n ^ (n + 1)`, which by `4 ^ n ≤ 2 n C(2 n, n)` and
  `n ^ n ≤ n! e ^ n` is at least `(2 / e) ^ n / (2 n ^ 2)`.
* Off the axis, `|ω(i c)| ^ 2 = ∏ⱼ (xⱼ ^ 2 + c ^ 2)`. The logarithm `ψ(t) = log (c ^ 2 + t ^ 2)` is
  monotone on each side of `0`, so comparing each node with the gap next to it on the side away
  from `0` bounds `∑ⱼ ψ(xⱼ)` by `n / 2` times `∫_{-1}^{1} ψ`, up to the two end values and the one
  gap left over at `0`. With the antiderivative `x ψ(x) - 2 x + 2 c arctan (x / c)` this gives
  `∏ⱼ (xⱼ ^ 2 + c ^ 2) ≤ (1 + c ^ 2) ^ 2 / c ^ 2 · exp (n K(c))` for
  `K(c) = log (1 + c ^ 2) - 2 + 2 c arctan (1 / c)`.

For `c = 1 / 5` the two bounds combine, through `exp ((2 / 5) arctan 5) < exp (π / 5) < 1.89`, into
`(7 / 5) ^ n / (1352 n ^ 2) ≤ |ω(1 - 1 / n)| / (26 |ω(i / 5)|)`. The true exponential rate of the
quotient is `(2 / e) exp (-(log (26 / 25) - 2 + (2 / 5) arctan 5) / 2) ≈ 1.4901`.

The nodes are symmetric about `0`, so `conj (ω(i / 5)) = ω(-i / 5) = (-1) ^ (n + 1) ω(i / 5)`:
`ω(i / 5)` is real for odd `n` and purely imaginary for even `n`. In both cases
`|Im (ω(i / 5) (x - i / 5))| ≥ |ω(i / 5)| / 5` at `x = 1 - 1 / n`, and with
`x ^ 2 + 1 / 25 ≤ 26 / 25` the error is at least
`|ω(1 - 1 / n)| / (26 |ω(i / 5)|) ≥ (7 / 5) ^ n / (1352 n ^ 2)`, which tends to infinity: the
interpolants diverge near `1`.

## Main results

* `TauCeti.equispacedNode`: the equally spaced points `-1 + 2 j / n` of `[-1, 1]`, with their
  injectivity, membership in `[-1, 1]` and symmetry `x_{n - j} = -xⱼ`.
* `TauCeti.two_div_exp_one_pow_div_le_prod_abs_sub_equispaced`: the lower bound at `1 - 1 / n`.
* `TauCeti.prod_equispaced_sq_add_sq_le`: the upper bound for `∏ⱼ (xⱼ ^ 2 + c ^ 2)`, `c ≠ 0`.
* `TauCeti.pow_div_le_prod_abs_sub_div_sqrt_prod_equispaced`: the combined bound for `c = 1 / 5`.
* `TauCeti.pow_div_le_abs_rungeFunction_sub_interpolate_equispaced`: Runge's phenomenon, the
  interpolation error of Runge's function at `1 - 1 / n` is at least `(7 / 5) ^ n / (1352 n ^ 2)`.

## References

* C. Runge, *Über empirische Funktionen und die Interpolation zwischen äquidistanten Ordinaten*,
  Z. Math. Phys. 46 (1901), 224–243.
* L. N. Trefethen and J. A. C. Weideman, *Two results on polynomial interpolation in equally
  spaced points*, J. Approx. Theory 65 (1991), 247–260.
-/

public section

open Finset Real
open scoped Nat

namespace TauCeti

/-- The equally spaced points `-1 + 2 j / n` of `[-1, 1]`. For `n ≥ 1` the points with `j ≤ n`
are the `n + 1` points of step `2 / n` from `-1` to `1`; for `n = 0` every point is `-1`, since
`2 j / 0 = 0` in Lean. -/
noncomputable def equispacedNode (n j : ℕ) : ℝ :=
  -1 + 2 * j / n

/-- The defining formula of `equispacedNode`. -/
theorem equispacedNode_def (n j : ℕ) : equispacedNode n j = -1 + 2 * j / n :=
  (rfl)

/-- For `n ≥ 1` the equally spaced points are pairwise distinct. -/
theorem equispacedNode_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (equispacedNode n) := by
  intro i j h
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [equispacedNode_def, equispacedNode_def] at h
  field_simp at h
  exact_mod_cast (by linarith : (i : ℝ) = j)

/-- For `n ≥ 1` the points with `j ≤ n` lie in `[-1, 1]`. -/
theorem equispacedNode_mem_Icc {n j : ℕ} (hn : n ≠ 0) (hj : j ≤ n) :
    equispacedNode n j ∈ Set.Icc (-1) 1 := by
  have hn' : (0 : ℝ) < n := by positivity
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h₀ : 0 ≤ 2 * (j : ℝ) / n := by positivity
  have h₁ : 2 * (j : ℝ) / n ≤ 2 := by
    rw [div_le_iff₀ hn']
    linarith
  rw [equispacedNode_def]
  constructor <;> linarith

/-- For `n ≥ 1` the equally spaced points are symmetric about `0`: reflecting the index `j ≤ n`
to `n - j` negates the point. -/
theorem equispacedNode_symm {n j : ℕ} (hn : n ≠ 0) (hj : j ≤ n) :
    equispacedNode n (n - j) = -equispacedNode n j := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [equispacedNode_def, equispacedNode_def, Nat.cast_sub hj]
  field_simp
  ring

/-- For `n ≥ 1`, at the midpoint `1 - 1 / n` of the last gap between the `n + 1` equally spaced
points `-1 + 2 j / n` of `[-1, 1]`, their node polynomial has absolute value at least
`(2 / e) ^ n / (2 n ^ 2)`. For `n = 0` the left side is `0`. -/
theorem two_div_exp_one_pow_div_le_prod_abs_sub_equispaced (n : ℕ) :
    (2 / exp 1) ^ n / (2 * n ^ 2) ≤
      ∏ j ∈ range (n + 1), |1 - 1 / (n : ℝ) - equispacedNode n j| := by
  simp only [equispacedNode_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by positivity
  have hterm : ∀ j ∈ range (n + 1),
      |1 - 1 / (n : ℝ) - (-1 + 2 * j / n)| = |2 * ((n - j : ℕ) : ℝ) - 1| / n := by
    intro j hj
    have hj' : 1 - 1 / (n : ℝ) - (-1 + 2 * j / n) = (2 * ((n - j : ℕ) : ℝ) - 1) / n := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      field_simp
      ring
    rw [hj', abs_div, abs_of_pos hn']
  have hreflect : ∏ j ∈ range (n + 1), |2 * ((n - j : ℕ) : ℝ) - 1| =
      ∏ j ∈ range (n + 1), |2 * (j : ℝ) - 1| := by
    simpa using prod_range_reflect (fun j => |2 * (j : ℝ) - 1|) (n + 1)
  have hodd : ∏ j ∈ range (n + 1), |2 * (j : ℝ) - 1| = ((2 * n - 1)‼ : ℕ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hj : ∀ j ∈ range k,
        |2 * ((j + 1 + 1 : ℕ) : ℝ) - 1| = ((2 * (j + 1) + 1 : ℕ) : ℝ) := fun j _ => by
      rw [abs_of_nonneg (by push_cast; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])]
      push_cast
      ring
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_eq_prod_odd,
      prod_range_succ', prod_range_succ', Nat.cast_prod, prod_congr rfl hj]
    norm_num
  rw [prod_congr rfl hterm, prod_div_distrib, prod_const, card_range, hreflect, hodd]
  have hfac : (n : ℝ) ^ n ≤ n ! * exp 1 ^ n := by
    have := pow_div_factorial_le_exp (n : ℝ) hn'.le n
    rwa [div_le_iff₀ (by positivity), ← exp_one_pow, mul_comm] at this
  have hprod : (2 : ℝ) ^ n * n ! ≤ 2 * n * ((2 * n - 1)‼ : ℕ) := by
    exact_mod_cast Nat.two_pow_mul_factorial_le_two_mul_mul_doubleFactorial hn
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 2 ^ n * (n : ℝ) ^ (n + 1) = 2 ^ n * n ^ n * n := by ring
    _ ≤ 2 ^ n * (n ! * exp 1 ^ n) * n := by gcongr
    _ = 2 ^ n * n ! * (exp 1 ^ n * n) := by ring
    _ ≤ 2 * n * ((2 * n - 1)‼ : ℕ) * (exp 1 ^ n * n) := by gcongr
    _ = _ := by ring

/-- Through the affine substitution `x = -1 + 2 u / n` taking `[0, n]` onto `[-1, 1]`,
`∫₀ⁿ log ((-1 + 2 u / n) ^ 2 + c ^ 2) du = n (log (1 + c ^ 2) - 2 + 2 c arctan (1 / c))`. -/
private theorem integral_log_equispaced_sq_add_sq {n : ℕ} (hn : n ≠ 0) {c : ℝ} :
    ∫ u in (0 : ℝ)..n, log ((-1 + 2 * u / n) ^ 2 + c ^ 2) =
      n * (log (1 + c ^ 2) - 2 + 2 * c * arctan (1 / c)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hcomp : (fun u : ℝ => log ((-1 + 2 * u / n) ^ 2 + c ^ 2)) =
      fun u => (fun x => log (c ^ 2 + x ^ 2)) (2 / n * u + -1) := by
    funext u
    congr 1
    ring
  rw [hcomp, intervalIntegral.integral_comp_mul_add (fun x => log (c ^ 2 + x ^ 2)) (by positivity),
    integral_log_sq_add_sq]
  norm_num [div_mul_cancel₀ (2 : ℝ) hn', arctan_neg, neg_div, add_comm (c ^ 2)]
  ring

/-- The sum of `log (xⱼ ^ 2 + c ^ 2)` over the `n + 1` equally spaced points `xⱼ = -1 + 2 j / n`
of `[-1, 1]` is at most `n / 2` times the integral of `log (x ^ 2 + c ^ 2)` over `[-1, 1]`, plus
the two end values and the logarithm `-log (c ^ 2)` of the one gap at `0` left uncovered. -/
private theorem sum_log_equispaced_sq_add_sq_le {n : ℕ} (hn : n ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    ∑ j ∈ range (n + 1), log ((-1 + 2 * j / n : ℝ) ^ 2 + c ^ 2) ≤
      2 * log (1 + c ^ 2) - log (c ^ 2) +
        n * (log (1 + c ^ 2) - 2 + 2 * c * arctan (1 / c)) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hc2 : 0 < c ^ 2 := by positivity
  set h : ℝ → ℝ := fun u => log ((-1 + 2 * u / n) ^ 2 + c ^ 2) with hh
  have hcont : Continuous h := by
    fun_prop (disch := intro u; positivity)
  have hint (a b : ℝ) : IntervalIntegrable h MeasureTheory.volume a b :=
    hcont.intervalIntegrable _ _
  -- The nodes with index `j ≤ m` lie in `[-1, 0)`, those with `m + 1 ≤ j` in `[0, 1]`.
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m, 2 * m + 1 ≤ n ∧ n ≤ 2 * m + 2 := ⟨(n - 1) / 2, by omega, by omega⟩
  have hmono : MonotoneOn h (Set.Icc ((m + 1 : ℕ) : ℝ) n) := by
    intro u hu v _ huv
    have hu₀ : 0 ≤ -1 + 2 * u / n := by
      rw [le_neg_add_iff_add_le, add_zero, le_div_iff₀ hn']
      have : (n : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (m + 1))
      linarith [hu.1]
    have huv' : -1 + 2 * u / n ≤ -1 + 2 * v / n := by gcongr
    exact log_le_log (by positivity) (by gcongr)
  have hanti : AntitoneOn h (Set.Icc 0 (0 + m)) := by
    intro u _ v hv huv
    have hv₀ : -1 + 2 * v / n ≤ 0 := by
      rw [neg_add_nonpos_iff, div_le_iff₀ hn']
      have : 2 * (m : ℝ) + 1 ≤ n := by exact_mod_cast hm₁
      linarith [hv.2]
    have huv' : -1 + 2 * u / n ≤ -1 + 2 * v / n := by gcongr
    exact log_le_log (by positivity) (by nlinarith)
  have hlow := hanti.sum_le_integral
  have hhigh := hmono.sum_le_integral_Ico (by omega : m + 1 ≤ n)
  -- The gap `[m, m + 1]` around `0`, where `h ≥ log (c ^ 2)`.
  have hgap : log (c ^ 2) ≤ ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), h u := by
    calc log (c ^ 2) = ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), log (c ^ 2) := by simp
      _ ≤ ∫ u in (m : ℝ)..((m + 1 : ℕ) : ℝ), h u :=
        intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
          (hint _ _) fun u _ => log_le_log hc2 (by nlinarith)
  have hwhole := integral_log_equispaced_sq_add_sq hn (c := c)
  have hsplit : ∑ j ∈ range (n + 1), h j =
      h 0 + ∑ i ∈ range m, h (0 + ((i + 1 : ℕ) : ℝ)) + ∑ j ∈ Ico (m + 1) n, h j + h n := by
    rw [← sum_range_add_sum_Ico _ (by omega : m + 1 ≤ n + 1), sum_range_succ',
      sum_Ico_succ_top (by omega : m + 1 ≤ n)]
    simp only [zero_add, Nat.cast_zero]
    ring
  have hend₀ : h 0 = log (1 + c ^ 2) := by simp [hh]
  have hend₁ : h n = log (1 + c ^ 2) := by norm_num [hh, hn'.ne']
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 m) (hint m ((m + 1 : ℕ)))
  have hadd' := intervalIntegral.integral_add_adjacent_intervals (hint 0 ((m + 1 : ℕ)))
    (hint ((m + 1 : ℕ)) n)
  rw [zero_add] at hlow
  rw [hsplit, hend₀, hend₁]
  linarith

/-- For `c ≠ 0`, the `n + 1` equally spaced points `xⱼ = -1 + 2 j / n` of `[-1, 1]` satisfy
`∏ⱼ (xⱼ ^ 2 + c ^ 2) ≤ (1 + c ^ 2) ^ 2 / c ^ 2 · exp (n K)` with
`K = log (1 + c ^ 2) - 2 + 2 c arctan (1 / c)`. The left side is the squared absolute value of
their node polynomial at `i c`, and `n K` is `n / 2` times the integral of `log (x ^ 2 + c ^ 2)`
over `[-1, 1]`. -/
theorem prod_equispaced_sq_add_sq_le (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    ∏ j ∈ range (n + 1), (equispacedNode n j ^ 2 + c ^ 2) ≤
      (1 + c ^ 2) ^ 2 / c ^ 2 * exp (n * (log (1 + c ^ 2) - 2 + 2 * c * arctan (1 / c))) := by
  simp only [equispacedNode_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [zero_add, prod_range_one, Nat.cast_zero, mul_zero, zero_div, add_zero, neg_one_sq,
      zero_mul, exp_zero, mul_one]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg c]
  have hpos : ∀ j ∈ range (n + 1), 0 < (-1 + 2 * j / n : ℝ) ^ 2 + c ^ 2 :=
    fun _ _ => by positivity
  rw [← exp_log (prod_pos hpos), log_prod fun j hj => (hpos j hj).ne']
  calc exp (∑ j ∈ range (n + 1), log ((-1 + 2 * j / n : ℝ) ^ 2 + c ^ 2))
      ≤ exp (2 * log (1 + c ^ 2) - log (c ^ 2) +
          n * (log (1 + c ^ 2) - 2 + 2 * c * arctan (1 / c))) :=
        exp_le_exp.mpr (sum_log_equispaced_sq_add_sq_le hn hc)
    _ = _ := by
      rw [exp_add, exp_sub, exp_log (by positivity), two_mul, exp_add, exp_log (by positivity)]
      ring

/-- The exponential rate of the quotient for `c = 1 / 5` exceeds `7 / 5`:
`7 / 5 · exp (K / 2) ≤ 2 / e` for `K = log (26 / 25) - 2 + (2 / 5) arctan 5`, because
`exp ((2 / 5) arctan 5) < exp (π / 5) < 1.885`. -/
private theorem seven_div_five_mul_exp_le :
    7 / 5 * exp ((log (26 / 25) - 2 + 2 / 5 * arctan 5) / 2) ≤ 2 / exp 1 := by
  set K := log (26 / 25) - 2 + 2 / 5 * arctan 5 with hK
  have harctan : arctan 5 < 1.575 := (arctan_lt_pi_div_two 5).trans (by linarith [pi_lt_d2])
  have hexp : exp (2 / 5 * arctan 5) ≤ 1.885 :=
    calc exp (2 / 5 * arctan 5) ≤ exp 0.63 := exp_le_exp.mpr (by linarith)
      _ ≤ ∑ m ∈ range 3, (0.63 : ℝ) ^ m / m ! + 0.63 ^ 3 * (3 + 1) / (3 ! * 3) :=
        Real.exp_bound' (by norm_num) (by norm_num) (by norm_num)
      _ ≤ 1.885 := by norm_num [sum_range_succ, Nat.factorial]
  have hprod : exp (K / 2) * exp (K / 2) * (exp 1 * exp 1) = 26 / 25 * exp (2 / 5 * arctan 5) := by
    rw [← exp_add, ← exp_add, ← exp_add,
      show K / 2 + K / 2 + (1 + 1) = log (26 / 25) + 2 / 5 * arctan 5 by rw [hK]; ring,
      exp_add, exp_log (by norm_num)]
  have hsq : (7 / 5 * exp (K / 2) * exp 1) ^ 2 ≤ 2 ^ 2 :=
    calc (7 / 5 * exp (K / 2) * exp 1) ^ 2
        = 49 / 25 * (exp (K / 2) * exp (K / 2) * (exp 1 * exp 1)) := by ring
      _ ≤ 2 ^ 2 := by rw [hprod]; linarith
  rw [le_div_iff₀ (exp_pos 1)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp hsq

/-- For `n ≥ 1` and the `n + 1` equally spaced points `xⱼ = -1 + 2 j / n` of `[-1, 1]`,
`(7 / 5) ^ n / (1352 n ^ 2) ≤ ∏ⱼ |1 - 1 / n - xⱼ| / (26 √(∏ⱼ (xⱼ ^ 2 + 1 / 25)))`; for `n = 0` the
left side is `0`. The numerator is the absolute value of the node polynomial `ω` at `1 - 1 / n`
and the square root is `|ω(i / 5)|`, so the right side bounds from below the error at `1 - 1 / n`
of interpolating Runge's function at these points. -/
theorem pow_div_le_prod_abs_sub_div_sqrt_prod_equispaced (n : ℕ) :
    (7 / 5 : ℝ) ^ n / (1352 * n ^ 2) ≤
      (∏ j ∈ range (n + 1), |1 - 1 / (n : ℝ) - equispacedNode n j|) /
        (26 * √(∏ j ∈ range (n + 1), (equispacedNode n j ^ 2 + 1 / 25))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, div_zero]
    positivity
  set K := log (26 / 25) - 2 + 2 / 5 * arctan 5 with hK
  have hD : ∏ j ∈ range (n + 1), (equispacedNode n j ^ 2 + 1 / 25) ≤
      (26 / 5 * exp (K / 2) ^ n) ^ 2 := by
    have h := prod_equispaced_sq_add_sq_le n (c := 1 / 5) (by norm_num)
    have hE : (exp (K / 2) ^ n) ^ 2 = exp (n * K) := by
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, hE]
    convert h using 3 <;> norm_num [hK]
  have hsqrt := (sqrt_le_left (by positivity)).mpr hD
  have hrate := pow_le_pow_left₀ (by positivity) seven_div_five_mul_exp_le n
  rw [mul_pow] at hrate
  calc (7 / 5 : ℝ) ^ n / (1352 * n ^ 2)
      ≤ (2 / exp 1) ^ n / (2 * n ^ 2) / (26 * (26 / 5 * exp (K / 2) ^ n)) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc (7 / 5 : ℝ) ^ n * (2 * n ^ 2 * (26 * (26 / 5 * exp (K / 2) ^ n)))
            = (7 / 5) ^ n * exp (K / 2) ^ n * (1352 / 5 * n ^ 2) := by ring
          _ ≤ (2 / exp 1) ^ n * (1352 / 5 * n ^ 2) := by gcongr
          _ ≤ (2 / exp 1) ^ n * (1352 * n ^ 2) := by gcongr; norm_num
    _ ≤ _ := div_le_div₀ (prod_nonneg fun _ _ => abs_nonneg _)
        (two_div_exp_one_pow_div_le_prod_abs_sub_equispaced n) (by positivity) (by gcongr)

section Interpolation

open Complex ComplexConjugate

/-- If `W` is real, or purely imaginary and `x ≥ 1 / 5`, then `|Im (W (x - i / 5))| ≥ |W| / 5`. -/
private theorem norm_div_five_le_abs_im_mul_sub {W : ℂ} {x : ℝ}
    (h : W.im = 0 ∨ W.re = 0 ∧ 1 / 5 ≤ x) : ‖W‖ / 5 ≤ |(W * (x - I / 5)).im| := by
  have him : (W * (x - I / 5)).im = W.im * x - W.re / 5 := by
    simp [mul_im]
    ring
  rw [him]
  rcases h with h | ⟨h, hx⟩
  · rw [h, zero_mul, zero_sub, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5),
      abs_re_eq_norm.2 h]
  · rw [h, zero_div, sub_zero, abs_mul, ← abs_im_eq_norm.2 h, div_eq_mul_one_div]
    gcongr
    exact hx.trans (le_abs_self x)

/-- The node polynomial `ω` of the `n + 1` equally spaced points, `n ≥ 1`, satisfies
`conj (ω(i / 5)) = (-1) ^ (n + 1) ω(i / 5)`: the nodes are real and symmetric about `0`, so
`conj (ω(i / 5)) = ω(-i / 5) = (-1) ^ (n + 1) ω(i / 5)`. -/
private theorem conj_eval_nodal_equispacedNode {n : ℕ} (hn : n ≠ 0) :
    conj ((Lagrange.nodal (range (n + 1)) fun j ↦ (equispacedNode n j : ℂ)).eval (I / 5)) =
      (-1) ^ (n + 1) *
        (Lagrange.nodal (range (n + 1)) fun j ↦ (equispacedNode n j : ℂ)).eval (I / 5) := by
  rw [← Lagrange.eval_neg_nodal_range_of_symm
      (fun j hj ↦ by rw [equispacedNode_symm hn hj, ofReal_neg]),
    ← Lagrange.eval_map_nodal]
  simp [conj_ofReal, map_ofNat, neg_div]

/-- For `n ≥ 1` the value `W = ω(i / 5)` of the node polynomial of the `n + 1` equally spaced points
satisfies `|W| / 5 ≤ |Im (W (1 - 1 / n - i / 5))|`: `W` is real for odd `n`, and purely imaginary
for even `n`, where `1 - 1 / n ≥ 1 / 2`. -/
private theorem norm_div_five_le_abs_im_eval_nodal_equispacedNode_mul {n : ℕ} (hn : 1 ≤ n) :
    ‖(Lagrange.nodal (range (n + 1)) fun j ↦ (equispacedNode n j : ℂ)).eval (I / 5)‖ / 5 ≤
      |((Lagrange.nodal (range (n + 1)) fun j ↦ (equispacedNode n j : ℂ)).eval (I / 5) *
        ((1 - 1 / (n : ℝ) : ℝ) - I / 5)).im| := by
  have hconj := conj_eval_nodal_equispacedNode (by omega : n ≠ 0)
  set W := (Lagrange.nodal (range (n + 1)) fun j ↦ (equispacedNode n j : ℂ)).eval (I / 5)
  refine norm_div_five_le_abs_im_mul_sub ?_
  rcases Nat.even_or_odd n with he | ho
  · refine Or.inr ⟨?_, ?_⟩
    · have h := congrArg re hconj
      rw [pow_succ, he.neg_one_pow, one_mul, conj_re] at h
      simp at h
      linarith
    · have h2 : (2 : ℝ) ≤ n := by
        obtain ⟨k, rfl⟩ := he
        exact_mod_cast (by omega : 2 ≤ k + k)
      linarith [one_div_le_one_div_of_le two_pos h2]
  · refine Or.inl ?_
    have h := congrArg im hconj
    rw [ho.add_one.neg_one_pow, one_mul, conj_im] at h
    linarith

/-- The squared modulus of the node polynomial of the `n + 1` equally spaced points at `i / 5` is
`∏ⱼ (xⱼ ^ 2 + 1 / 25)`. -/
private theorem normSq_eval_nodal_equispacedNode (n : ℕ) :
    normSq ((Lagrange.nodal (range (n + 1)) fun j ↦ (equispacedNode n j : ℂ)).eval (I / 5)) =
      ∏ j ∈ range (n + 1), (equispacedNode n j ^ 2 + 1 / 25) := by
  rw [Lagrange.eval_nodal, map_prod]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [normSq_apply]
  simp
  ring

/-- Divergence of equally spaced interpolation for Runge's function: for `n ≥ 1`, at the midpoint
`1 - 1 / n` of the last gap between the `n + 1` equally spaced points of `[-1, 1]`, the interpolant
of `rungeFunction` at these points errs by at least `(7 / 5) ^ n / (1352 n ^ 2)`, which tends to
infinity. -/
theorem pow_div_le_abs_rungeFunction_sub_interpolate_equispaced {n : ℕ} (hn : 1 ≤ n) :
    (7 / 5 : ℝ) ^ n / (1352 * n ^ 2) ≤
      |rungeFunction (1 - 1 / (n : ℝ)) -
        (Lagrange.interpolate (range (n + 1)) (equispacedNode n)
          fun j ↦ rungeFunction (equispacedNode n j)).eval (1 - 1 / (n : ℝ))| := by
  have him := norm_div_five_le_abs_im_eval_nodal_equispacedNode_mul hn
  have hnormSq := normSq_eval_nodal_equispacedNode n
  rw [rungeFunction_sub_eval_interpolate (equispacedNode_injective (by omega)).injOn]
  set x : ℝ := 1 - 1 / (n : ℝ) with hx
  set W := (Lagrange.nodal (range (n + 1)) fun j ↦ (equispacedNode n j : ℂ)).eval (I / 5)
  set A := |(Lagrange.nodal (range (n + 1)) (equispacedNode n)).eval x| with hA
  have hx1 : x ^ 2 ≤ 1 := by
    have h₀ : 0 ≤ x := by
      rw [hx, sub_nonneg, div_le_one (by positivity)]
      exact_mod_cast hn
    have h₁ : x ≤ 1 := by
      rw [hx]
      linarith [show (0 : ℝ) ≤ 1 / n by positivity]
    nlinarith
  have hWpos : 0 < ‖W‖ := by
    rw [norm_def, hnormSq]
    exact Real.sqrt_pos.2 (prod_pos fun _ _ ↦ by positivity)
  have hnormSq_mul : normSq (W * (x - I / 5)) = ‖W‖ ^ 2 * (x ^ 2 + 1 / 25) := by
    rw [map_mul, normSq_eq_norm_sq]
    congr 1
    rw [normSq_apply]
    simp
    ring
  calc (7 / 5 : ℝ) ^ n / (1352 * n ^ 2)
      ≤ A / (26 * ‖W‖) := by
        rw [hA, Lagrange.eval_nodal, abs_prod, norm_def, hnormSq]
        exact pow_div_le_prod_abs_sub_div_sqrt_prod_equispaced n
    _ ≤ A / (25 * ‖W‖ * (x ^ 2 + 1 / 25)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
    _ = A * (‖W‖ / 5) / (‖W‖ ^ 2 * (x ^ 2 + 1 / 25)) / 5 := by
        field_simp
        ring
    _ ≤ A * |(W * (x - I / 5)).im| / (‖W‖ ^ 2 * (x ^ 2 + 1 / 25)) / 5 := by
        gcongr
    _ = _ := by
        rw [inv_im, hnormSq_mul, abs_div, abs_mul, abs_div, abs_neg,
          abs_of_pos (by positivity : 0 < ‖W‖ ^ 2 * (x ^ 2 + 1 / 25)),
          abs_of_pos (by norm_num : (0 : ℝ) < 5)]
        ring

end Interpolation

end TauCeti
