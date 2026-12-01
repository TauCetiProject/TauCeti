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
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Nodal

/-!
# Lebesgue constants of the Chebyshev points

For `n ≥ 1` and the `n` Chebyshev points of the first kind
`TauCeti.chebyshevRoot n i = cos ((2 * i + 1) * π / (2 * n))` (`i < n`), the Lagrange basis
polynomials satisfy `|ℓᵢ(1)| = cot ((2 * i + 1) * π / (4 * n)) / n`, yielding the explicit
formula `TauCeti.lebesgueFunction_chebyshevRoot_one` for the Lebesgue function at `1`.

Bounding `1 / u - u / 2 ≤ cot u` on `(0, π / 2]` and comparing the resulting harmonic sum against
`Real.log (2 * n + 1)` gives the logarithmic lower bound
`2 / π * Real.log n ≤ lebesgueConstant (-1) 1 (Finset.range n) (chebyshevRoot n)`
(`TauCeti.two_div_pi_mul_log_le_lebesgueConstant_chebyshevRoot`), showing that logarithmic growth
is unavoidable even for Chebyshev nodes.

## Main declarations

* `TauCeti.lebesgueFunction_chebyshevRoot_one`: exact formula
  `lebesgueFunction (Finset.range n) (chebyshevRoot n) 1 =`
  `(∑ i ∈ Finset.range n, Real.cot ((2 * i + 1) * π / (4 * n))) / n`.
* `TauCeti.two_div_pi_mul_log_le_lebesgueConstant_chebyshevRoot`: logarithmic lower bound
  `2 / π * Real.log n ≤ lebesgueConstant (-1) 1 (Finset.range n) (chebyshevRoot n)`
  for `n ≥ 1`.
-/

public section

noncomputable section

open Finset Polynomial Polynomial.Chebyshev Real Set

namespace TauCeti

/-- **Lebesgue function at `1` for the Chebyshev points.** For `n ≥ 1`, the Lebesgue function of
`chebyshevRoot n i`, `i < n`, evaluated at `1` equals
`(∑ i ∈ Finset.range n, Real.cot ((2 * i + 1) * π / (4 * n))) / n`. -/
theorem lebesgueFunction_chebyshevRoot_one {n : ℕ} (hn : 1 ≤ n) :
    lebesgueFunction (Finset.range n) (chebyshevRoot n) 1 =
      (∑ i ∈ Finset.range n, Real.cot ((2 * i + 1) * π / (4 * n))) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [lebesgueFunction_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  set θ : ℝ := (2 * i + 1) * π / (2 * n)
  set u : ℝ := (2 * i + 1) * π / (4 * n)
  have hθ_eq : θ = 2 * u := by dsimp only [θ, u]; ring
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_pi : θ < π := by
    have hnum : (2 * (i : ℝ) + 1) < 2 * n := by exact_mod_cast (by omega : 2 * i + 1 < 2 * n)
    have hfrac : (2 * (i : ℝ) + 1) / (2 * n) < 1 := (div_lt_one (by positivity)).mpr hnum
    simpa only [θ, mul_div_right_comm, one_mul] using mul_lt_mul_of_pos_right hfrac pi_pos
  have hu_pos : 0 < u := by linarith
  have hu_lt_pi : u < π := by linarith
  have hsinθ_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hsinu_pos : 0 < sin u := sin_pos_of_pos_of_lt_pi hu_pos hu_lt_pi
  have hcos_lt : chebyshevRoot n i < 1 := by
    rw [chebyshevRoot_def]
    exact (cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_lt_pi.le hθ_pos).trans_eq cos_zero
  have h1ne : (1 : ℝ) ≠ chebyshevRoot n i := ne_of_gt hcos_lt
  -- Rewrite `eval 1 (basis ... i)` using `nodal_range_chebyshevRoot`.
  have heval_nodal1 : (Lagrange.nodal (Finset.range n) (chebyshevRoot n)).eval 1 =
      ((2 : ℝ) ^ (n - 1))⁻¹ := by
    rw [nodal_range_chebyshevRoot, eval_mul, eval_C, T_eval_one, mul_one]
  have hderiv_nodal :
      (Polynomial.derivative (Lagrange.nodal (Finset.range n) (chebyshevRoot n))).eval
          (chebyshevRoot n i) =
        ((2 : ℝ) ^ (n - 1))⁻¹ * ((n : ℝ) * (U ℝ ((n : ℤ) - 1)).eval (cos θ)) := by
    rw [nodal_range_chebyshevRoot, Polynomial.derivative_C_mul, eval_mul, eval_C,
      T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast, chebyshevRoot_def]
  have hU_abs : |(U ℝ ((n : ℤ) - 1)).eval (cos θ)| = (sin θ)⁻¹ := by
    have hU := U_real_cos θ ((n : ℤ) - 1)
    push_cast at hU
    rw [sub_add_cancel] at hU
    have hnθ : (n : ℝ) * θ = π / 2 + i * π := by
      dsimp only [θ]
      field_simp
      ring
    rw [hnθ, sin_add, sin_pi_div_two, cos_pi_div_two, cos_nat_mul_pi, sin_nat_mul_pi,
      one_mul, mul_zero, add_zero] at hU
    have hmul_abs : |(U ℝ ((n : ℤ) - 1)).eval (cos θ)| * sin θ = 1 := by
      calc |(U ℝ ((n : ℤ) - 1)).eval (cos θ)| * sin θ
          = |(U ℝ ((n : ℤ) - 1)).eval (cos θ) * sin θ| := by
            rw [abs_mul, abs_of_pos hsinθ_pos]
        _ = |(-1 : ℝ) ^ i| := by rw [hU]
        _ = 1 := by simp
    exact eq_inv_of_mul_eq_one_left hmul_abs
  have hcot_eq : sin θ / (1 - cos θ) = Real.cot u := by
    have hsq := sin_sq_add_cos_sq u
    rw [hθ_eq, sin_two_mul, cos_two_mul', Real.cot_eq_cos_div_sin]
    have h1cos : 1 - (cos u ^ 2 - sin u ^ 2) = 2 * sin u ^ 2 := by linarith
    rw [h1cos]
    have hsu : sin u ≠ 0 := hsinu_pos.ne'
    field_simp
  rw [Lagrange.eval_basis_not_at_node hi h1ne, Lagrange.nodalWeight_eq_eval_derivative_nodal hi,
    heval_nodal1, hderiv_nodal, chebyshevRoot_def]
  calc |((2 : ℝ) ^ (n - 1))⁻¹ *
        ((((2 : ℝ) ^ (n - 1))⁻¹ * ((n : ℝ) * (U ℝ ((n : ℤ) - 1)).eval (cos θ)))⁻¹ *
          (1 - cos θ)⁻¹)|
      = |((n : ℝ) * (U ℝ ((n : ℤ) - 1)).eval (cos θ))⁻¹ * (1 - cos θ)⁻¹| := by
        congr 1
        rw [mul_inv, inv_inv]
        have hpow : ((2 : ℝ) ^ (n - 1))⁻¹ * (2 : ℝ) ^ (n - 1) = 1 :=
          inv_mul_cancel₀ (by positivity)
        calc ((2 : ℝ) ^ (n - 1))⁻¹ *
              ((2 : ℝ) ^ (n - 1) * ((n : ℝ) * (U ℝ ((n : ℤ) - 1)).eval (cos θ))⁻¹ *
                (1 - cos θ)⁻¹)
            = (((2 : ℝ) ^ (n - 1))⁻¹ * (2 : ℝ) ^ (n - 1)) *
                (((n : ℝ) * (U ℝ ((n : ℤ) - 1)).eval (cos θ))⁻¹ * (1 - cos θ)⁻¹) := by ring
          _ = ((n : ℝ) * (U ℝ ((n : ℤ) - 1)).eval (cos θ))⁻¹ * (1 - cos θ)⁻¹ := by
              rw [hpow, one_mul]
    _ = ((n : ℝ) * |(U ℝ ((n : ℤ) - 1)).eval (cos θ)|)⁻¹ * (1 - cos θ)⁻¹ := by
        rw [abs_mul, abs_inv, abs_inv, abs_mul, abs_of_pos hn_pos,
          abs_of_pos (sub_pos.mpr (by simpa only [chebyshevRoot_def] using hcos_lt))]
    _ = (sin θ / (1 - cos θ)) / n := by
        rw [hU_abs]
        field_simp
    _ = Real.cot u / n := by rw [hcot_eq]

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
  -- On `(0, π / 2]`, `1 / u - u / 2 ≤ Real.cot u`.
  have hcot_lb (u : ℝ) (hu0 : 0 < u) (hupi : u ≤ π / 2) : 1 / u - u / 2 ≤ Real.cot u := by
    have hsin_pos : 0 < sin u := sin_pos_of_pos_of_lt_pi hu0 (hupi.trans_lt (half_lt_self pi_pos))
    have hcos_nonneg : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hupi⟩
    have hcos_lb : 1 - u ^ 2 / 2 ≤ cos u := one_sub_sq_div_two_le_cos
    have hsin_ub : sin u ≤ u := Real.sin_le hu0.le
    rw [Real.cot_eq_cos_div_sin, show 1 / u - u / 2 = (1 - u ^ 2 / 2) / u by field_simp]
    rcases le_total (1 - u ^ 2 / 2) 0 with hneg | hnonneg
    · exact (div_nonpos_of_nonpos_of_nonneg hneg hu0.le).trans (div_nonneg hcos_nonneg hsin_pos.le)
    · calc (1 - u ^ 2 / 2) / u
          ≤ (1 - u ^ 2 / 2) / sin u := div_le_div_of_nonneg_left hnonneg hsin_pos hsin_ub
        _ ≤ cos u / sin u := div_le_div_of_nonneg_right hcos_lb hsin_pos.le
  -- Sum the lower bound over `u i = (2 * i + 1) * π / (4 * n)`.
  have hsum_cot :
      ∑ i ∈ Finset.range n,
          (4 * n / ((2 * (i : ℝ) + 1) * π) - (2 * (i : ℝ) + 1) * π / (8 * n)) ≤
        ∑ i ∈ Finset.range n, Real.cot ((2 * i + 1) * π / (4 * n)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    set u : ℝ := (2 * i + 1) * π / (4 * n)
    have hu0 : 0 < u := by positivity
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
      field_simp
      ring
    rw [hrew]
    exact hcot_lb u hu0 hupi
  have hsum_odd (m : ℕ) : ∑ i ∈ Finset.range m, (2 * (i : ℝ) + 1) = (m : ℝ) ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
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
  -- Lower bound the odd harmonic sum by `Real.log (2 * n + 1) / 2`.
  have hharm_lb : Real.log (2 * n + 1) / 2 ≤ ∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1) := by
    have hterm (i : ℕ) :
        Real.log (2 * ((i + 1 : ℕ) : ℝ) + 1) - Real.log (2 * (i : ℝ) + 1) ≤
          2 / (2 * (i : ℝ) + 1) := by
      have h1 : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < 2 * ((i + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [← Real.log_div h2.ne' h1.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos h2 h1)).trans_eq ?_
      push_cast
      field_simp
      ring
    have htele : Real.log (2 * (n : ℝ) + 1) ≤
        2 * ∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1) := by
      calc Real.log (2 * (n : ℝ) + 1)
          = Real.log (2 * (n : ℝ) + 1) - Real.log (2 * ((0 : ℕ) : ℝ) + 1) := by simp
        _ = ∑ i ∈ Finset.range n,
              (Real.log (2 * ((i + 1 : ℕ) : ℝ) + 1) - Real.log (2 * (i : ℝ) + 1)) := by
            symm
            exact Finset.sum_range_sub (fun k ↦ Real.log (2 * (k : ℝ) + 1)) n
        _ ≤ ∑ i ∈ Finset.range n, (2 / (2 * (i : ℝ) + 1)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 * ∑ i ∈ Finset.range n, (1 : ℝ) / (2 * i + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    linarith
  -- Compare `Real.log (2 * n + 1)` with `Real.log 2 + Real.log n` and `π / 8` with `2 / π * log 2`.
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
          mul_le_mul_of_nonneg_left hharm_lb (by positivity)
        linarith
    _ = (∑ i ∈ Finset.range n,
          (4 * (n : ℝ) / ((2 * (i : ℝ) + 1) * π) - (2 * (i : ℝ) + 1) * π / (8 * n))) / n :=
        hsum_split.symm
    _ ≤ (∑ i ∈ Finset.range n, Real.cot ((2 * i + 1) * π / (4 * n))) / n :=
        div_le_div_of_nonneg_right hsum_cot hn_pos.le

end TauCeti
