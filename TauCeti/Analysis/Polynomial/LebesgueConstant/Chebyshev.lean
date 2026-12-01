/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Polynomial.LebesgueConstant.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Nodal
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# Lebesgue constants of the Chebyshev points

For `n ≥ 1` and the `n` Chebyshev points of the first kind
`TauCeti.chebyshevRoot n i = cos ((2 * i + 1) * π / (2 * n))` (`i < n`), the Lagrange basis
polynomials satisfy `|ℓᵢ(1)| = cot ((2 * i + 1) * π / (4 * n)) / n`
(`TauCeti.abs_eval_basis_chebyshevRoot_one`), yielding the explicit formula
`TauCeti.lebesgueFunction_chebyshevRoot_one` for the Lebesgue function at `1`.

Bounding `1 / u - u / 2 ≤ cot u` on `[0, π / 2]` and comparing the resulting harmonic sum against
`Real.log (2 * n + 1)` gives the logarithmic lower bound
`2 / π * Real.log n ≤ lebesgueConstant (-1) 1 (Finset.range n) (chebyshevRoot n)`
(`TauCeti.two_div_pi_mul_log_le_lebesgueConstant_chebyshevRoot`), showing that the Lebesgue
constants of the Chebyshev points grow at least logarithmically.

## Main declarations

* `TauCeti.abs_eval_basis_chebyshevRoot_one`: per-node formula
  `|(Lagrange.basis (Finset.range n) (chebyshevRoot n) i).eval 1| =`
  `Real.cot ((2 * i + 1) * π / (4 * n)) / n` for `i < n`.
* `TauCeti.lebesgueFunction_chebyshevRoot_one`: exact formula
  `lebesgueFunction (Finset.range n) (chebyshevRoot n) 1 =`
  `(∑ i ∈ Finset.range n, Real.cot ((2 * i + 1) * π / (4 * n))) / n`.
* `TauCeti.two_div_pi_mul_log_le_lebesgueConstant_chebyshevRoot`: logarithmic lower bound
  `2 / π * Real.log n ≤ lebesgueConstant (-1) 1 (Finset.range n) (chebyshevRoot n)`
  for `n ≥ 1`.

## References

* Q. Sun, *Elementary Approximation Theory*, Higher Education Press, 2011, §3.7, eq. (3.7.8).
* T. J. Rivlin, *The Chebyshev Polynomials*, 2nd ed., Wiley, 1990, Chapter 1.
* L. Brutman, *Lebesgue functions and Lebesgue constants in polynomial interpolation*, J. Inequal.
  Appl. 1 (1997), 321–343.
-/

public section

noncomputable section

open Finset Polynomial Polynomial.Chebyshev Real Set

namespace TauCeti

/-- Magnitude of the Chebyshev polynomial of the second kind `U_{n-1}` at the Chebyshev node
`cos ((2 * i + 1) * π / (2 * n))` (`i < n`). -/
private lemma abs_eval_U_chebyshevRoot {n i : ℕ} (hi : i < n) :
    |(U ℝ ((n : ℤ) - 1)).eval (cos ((2 * i + 1) * π / (2 * n)))| =
      (sin ((2 * i + 1) * π / (2 * n)))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := (2 * i + 1) * π / (2 * n)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_pi : θ < π := by
    have hnum : (2 * (i : ℝ) + 1) < 2 * n := by exact_mod_cast (by omega : 2 * i + 1 < 2 * n)
    have hfrac : (2 * (i : ℝ) + 1) / (2 * n) < 1 := (div_lt_one (by positivity)).mpr hnum
    simpa only [θ, mul_div_right_comm, one_mul] using mul_lt_mul_of_pos_right hfrac pi_pos
  have hsinθ_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hU := U_real_cos θ ((n : ℤ) - 1)
  push_cast at hU
  rw [sub_add_cancel] at hU
  have hnθ : (n : ℝ) * θ = π / 2 + i * π := by
    dsimp only [θ]; field_simp [hn_pos.ne']; ring
  rw [hnθ] at hU
  simp only [sin_add, sin_pi_div_two, cos_pi_div_two, cos_nat_mul_pi, sin_nat_mul_pi,
    one_mul, mul_zero, add_zero] at hU
  refine eq_inv_of_mul_eq_one_left ?_
  calc |(U ℝ ((n : ℤ) - 1)).eval (cos θ)| * sin θ
      = |(U ℝ ((n : ℤ) - 1)).eval (cos θ) * sin θ| := by rw [abs_mul, abs_of_pos hsinθ_pos]
    _ = |(-1 : ℝ) ^ i| := by rw [hU]
    _ = 1 := by simp

/-- **Endpoint value of the Chebyshev Lagrange basis.** For `i < n`, the `i`-th Lagrange basis
polynomial for `chebyshevRoot n` at `1` has absolute value
`Real.cot ((2 * i + 1) * π / (4 * n)) / n`. -/
theorem abs_eval_basis_chebyshevRoot_one {n i : ℕ} (hi : i < n) :
    |(Lagrange.basis (Finset.range n) (chebyshevRoot n) i).eval 1| =
      Real.cot ((2 * i + 1) * π / (4 * n)) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := (2 * i + 1) * π / (2 * n)
  set u : ℝ := (2 * i + 1) * π / (4 * n)
  have hθ_eq : θ = 2 * u := by dsimp only [θ, u]; ring
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_pi : θ < π := by
    have hnum : (2 * (i : ℝ) + 1) < 2 * n := by exact_mod_cast (by omega : 2 * i + 1 < 2 * n)
    have hfrac : (2 * (i : ℝ) + 1) / (2 * n) < 1 := (div_lt_one (by positivity)).mpr hnum
    simpa only [θ, mul_div_right_comm, one_mul] using mul_lt_mul_of_pos_right hfrac pi_pos
  have hcos_lt : chebyshevRoot n i < 1 := by
    rw [chebyshevRoot_def]
    exact (cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_lt_pi.le hθ_pos).trans_eq cos_zero
  have h1ne : (1 : ℝ) ≠ chebyshevRoot n i := ne_of_gt hcos_lt
  have heval_nodal1 : (Lagrange.nodal (Finset.range n) (chebyshevRoot n)).eval 1 =
      ((2 : ℝ) ^ (n - 1))⁻¹ := by
    rw [nodal_range_chebyshevRoot, eval_mul, eval_C, T_eval_one, mul_one]
  have hderiv_nodal :
      (Polynomial.derivative (Lagrange.nodal (Finset.range n) (chebyshevRoot n))).eval
          (chebyshevRoot n i) =
        ((2 : ℝ) ^ (n - 1))⁻¹ * ((n : ℝ) * (U ℝ ((n : ℤ) - 1)).eval (cos θ)) := by
    rw [nodal_range_chebyshevRoot]
    simp [T_derivative_eq_U, chebyshevRoot_def, θ]
  have hU_abs : |(U ℝ ((n : ℤ) - 1)).eval (cos θ)| = (sin θ)⁻¹ := abs_eval_U_chebyshevRoot hi
  have _ : (U ℝ ((n : ℤ) - 1)).eval (cos θ) ≠ 0 := by
    rw [← abs_ne_zero, hU_abs]
    exact inv_ne_zero (sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
  have h1cos_pos : 0 < 1 - cos θ := sub_pos.mpr (by simpa only [chebyshevRoot_def] using hcos_lt)
  rw [Lagrange.eval_basis_not_at_node (Finset.mem_range.mpr hi) h1ne,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_range.mpr hi),
    heval_nodal1, hderiv_nodal, chebyshevRoot_def]
  simp only [θ] at h1cos_pos ⊢
  simp only [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n - 1)),
    abs_of_pos hn_pos, abs_of_pos h1cos_pos]
  rw [hU_abs, ← show θ = (2 * ↑i + 1) * π / (2 * ↑n) from rfl, hθ_eq,
    ← sin_two_mul_div_one_sub_cos_two_mul u]
  field_simp

/-- **Lebesgue function at `1` for the Chebyshev points.** For `n ≥ 1`, the Lebesgue function of
`chebyshevRoot n i`, `i < n`, evaluated at `1` equals
`(∑ i ∈ Finset.range n, Real.cot ((2 * i + 1) * π / (4 * n))) / n`. -/
theorem lebesgueFunction_chebyshevRoot_one {n : ℕ} (_hn : 1 ≤ n) :
    lebesgueFunction (Finset.range n) (chebyshevRoot n) 1 =
      (∑ i ∈ Finset.range n, Real.cot ((2 * i + 1) * π / (4 * n))) / n := by
  rw [lebesgueFunction_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi ↦
    abs_eval_basis_chebyshevRoot_one (Finset.mem_range.mp hi)

/-- Lower bound for `(∑ i < n, cot ((2 * i + 1) * π / (4 * n))) / n` using
`1 / u - u / 2 ≤ cot u`. -/
private lemma sum_cot_chebyshevRoot_ge {n : ℕ} (hn : 1 ≤ n) :
    (4 / π) * (∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1)) - π / 8 ≤
      (∑ i ∈ Finset.range n, Real.cot ((2 * i + 1) * π / (4 * n))) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_odd : ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := by
    have h := Finset.sum_range_add_two_mul 0 n
    simp only [zero_add] at h
    exact_mod_cast (by simpa [sq] using h : ∑ j ∈ Finset.range n, (2 * j + 1) = n ^ 2)
  have hsum_cot :
      ∑ i ∈ Finset.range n,
          (4 * n / ((2 * (i : ℝ) + 1) * π) - (2 * (i : ℝ) + 1) * π / (8 * n)) ≤
        ∑ i ∈ Finset.range n, Real.cot ((2 * i + 1) * π / (4 * n)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    set u : ℝ := (2 * i + 1) * π / (4 * n)
    have hupi : u ≤ π / 2 := by
      have hnum : (2 * (i : ℝ) + 1) ≤ 2 * n := by exact_mod_cast (by omega : 2 * i + 1 ≤ 2 * n)
      dsimp only [u]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pi_pos]
    have hrew : 4 * (n : ℝ) / ((2 * (i : ℝ) + 1) * π) - (2 * (i : ℝ) + 1) * π / (8 * n) =
        1 / u - u / 2 := by
      dsimp only [u]
      have h2i : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
      have hpi : π ≠ 0 := pi_ne_zero
      field_simp; ring
    rw [hrew]
    exact one_div_sub_div_two_le_cot (by positivity) hupi
  have hsum_split :
      (∑ i ∈ Finset.range n,
          (4 * (n : ℝ) / ((2 * (i : ℝ) + 1) * π) - (2 * (i : ℝ) + 1) * π / (8 * n))) / n =
        (4 / π) * (∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1)) - π / 8 := by
    rw [Finset.sum_sub_distrib, sub_div]
    congr 1
    · rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpi : π ≠ 0 := pi_ne_zero
      have h2i : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    · rw [Finset.sum_div]
      have hcongr : ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) * π / (8 * n) / n =
          (π / (8 * (n : ℝ) ^ 2)) * ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        field_simp
      rw [hcongr, hsum_odd]
      field_simp
  rw [← hsum_split]
  exact div_le_div_of_nonneg_right hsum_cot hn_pos.le

/-- **Logarithmic lower bound for the Lebesgue constants of the Chebyshev points.** For `n ≥ 1`,
`2 / π * Real.log n ≤ lebesgueConstant (-1) 1 (Finset.range n) (chebyshevRoot n)`. -/
theorem two_div_pi_mul_log_le_lebesgueConstant_chebyshevRoot {n : ℕ} (hn : 1 ≤ n) :
    2 / π * Real.log n ≤ lebesgueConstant (-1) 1 (Finset.range n) (chebyshevRoot n) := by
  have hle_const : lebesgueFunction (Finset.range n) (chebyshevRoot n) 1 ≤
      lebesgueConstant (-1) 1 (Finset.range n) (chebyshevRoot n) :=
    lebesgueFunction_le_lebesgueConstant _ _ ⟨by norm_num, le_rfl⟩
  refine le_trans ?_ hle_const
  rw [lebesgueFunction_chebyshevRoot_one hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_cmp : Real.log 2 + Real.log n ≤ Real.log (2 * n + 1) := by
    rw [← Real.log_mul two_ne_zero hn_pos.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hpi_log2 : π / 8 ≤ 2 / π * Real.log 2 := by
    have hpi : π < 3.15 := Real.pi_lt_d2
    have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) pi_pos]
    nlinarith [pi_pos]
  calc 2 / π * Real.log n
      = (2 / π) * (Real.log 2 + Real.log n) - 2 / π * Real.log 2 := by ring
    _ ≤ (2 / π) * Real.log (2 * n + 1) - π / 8 := by
        have h1 : (2 / π) * (Real.log 2 + Real.log n) ≤ (2 / π) * Real.log (2 * n + 1) :=
          mul_le_mul_of_nonneg_left hlog_cmp (by positivity)
        linarith
    _ = (4 / π) * (Real.log (2 * n + 1) / 2) - π / 8 := by ring
    _ ≤ (4 / π) * (∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1)) - π / 8 := by
        have h1 : (4 / π) * (Real.log (2 * n + 1) / 2) ≤
            (4 / π) * ∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1) :=
          mul_le_mul_of_nonneg_left (log_two_mul_add_one_div_two_le_sum_inv n) (by positivity)
        linarith
    _ ≤ (∑ i ∈ Finset.range n, Real.cot ((2 * i + 1) * π / (4 * n))) / n :=
        sum_cot_chebyshevRoot_ge hn

end TauCeti
