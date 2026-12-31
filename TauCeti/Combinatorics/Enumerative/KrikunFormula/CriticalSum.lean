/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Real
public import TauCeti.Combinatorics.Enumerative.KrikunFormula.Basic
import Mathlib.Analysis.PSeries
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Data.Nat.Factorial.DoubleFactorial
import TauCeti.RingTheory.Binomial.DoubleFactorial
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.Lagrange.Binomial

/-!
# The critical partition function of triangulations of a polygon

`TauCeti.krikunNumber n p` is the closed form, given by Krikun's formula, of the number of rooted
type I triangulations (loops and multiple edges allowed) of the `p`-gon with a simple boundary and
`n` inner vertices, for `p ≥ 1` and `(n, p) ≠ (0, 1)`. These numbers grow like
`(12√3)ⁿ n^(-5/2)`, so their generating function in `n` still converges at its radius of
convergence `1 / (12√3)`, the critical weight per inner vertex. This file computes its value there,
the critical partition function of the triangulations of the `p`-gon:

* `TauCeti.hasSum_krikunNumber_mul_pow`: for `p ≥ 2` the sum over `n ≥ 0` is
  `6^p (2p - 5)‼ / (8√3 p!)`, where `(2p - 5)‼` is `1` at `p = 2`. For `p = 2` the term `n = 0`
  is `1`: by convention the single edge is the triangulation of the `2`-gon with no inner vertex;
* `TauCeti.hasSum_krikunNumber_succ_one_mul_pow`: for `p = 1` the sum over `n ≥ 1` is
  `(2 - √3) / 4`. The term `n = 0` is left out: no triangulation of the `1`-gon has no inner
  vertex, while `krikunNumber 0 1 = 1 / 2`;
* `TauCeti.hasSum_krikunNumber_succ_mul_pow`: for `p ≥ 1` the sum over `n ≥ 1` is
  `C(2p, p) (3^p / √3 - 2p) / (8 (2p - 1) (2p - 3))`, from which the other two follow.

Moreover `∑ₙ n · krikunNumber n p / (12√3)ⁿ` converges
(`Nat.summable_natCast_mul_krikunNumber_mul_pow`): the mean number of inner vertices of a
critical Boltzmann triangulation of the `p`-gon is finite.

The sum is bundled as `TauCeti.criticalDiskPartition p ∈ ℝ≥0∞`, with the nonexistent
triangulation of the `1`-gon without inner vertices excluded. It provides the weights of the
step law of the critical peeling process.

The proof uses the power series `B = 1 + X B^(3/2)`. By Lagrange inversion `krikunNumber n p` is,
for `n ≥ 1`, a linear combination of the coefficients of `Xⁿ` in `B^(p - 1/2)` and `B^(p - 3/2)`,
up to the factor `8ⁿ`. At `X = 8 / (12√3)` the value `y` of `B^(1/2)` satisfies
`(y - √3)² (2√3 y + 3) = 0`, and `y ≥ 0`, so `y = √3`.

## References

* M. Krikun, *Explicit enumeration of triangulations with multiple boundaries*, Electron. J.
  Combin. 14 (2007), R61, (4)–(6) and Section 3.1.
* J. Bertoin, N. Curien and I. Kortchemski, *Random planar maps & growth-fragmentations*, Ann.
  Probab. 46 (2018), 207–260, (6).
* N. Curien and J.-F. Le Gall, *First-passage percolation and local modifications of distances in
  random triangulations*, Ann. Sci. Éc. Norm. Supér. (4) 52 (2019), 631–701, (8).
* I. Kortchemski, *random-trees-lean* v1.1.3, github.com/igor-kortchemski/random-trees-lean, module
  `BGW.RandomMaps.SimpleBoundaryTriangulationEnumerationAuxCritical`: an earlier Lean evaluation of
  the same sums, which finds the value of the same series at the critical point from the same cubic
  equation. The proofs here were written independently of it; they take the coefficients from
  Lagrange inversion and the convergence from the asymptotics of Krikun's numbers.
-/

public section

open Filter Asymptotics PowerSeries Real
open scoped ENNReal Nat

namespace TauCeti

/-! ### Convergence at the critical weight -/

/-- At the critical weight `1 / (12√3)`, the generating function of the numbers
`n · krikunNumber n p` converges. -/
theorem _root_.Nat.summable_natCast_mul_krikunNumber_mul_pow (p : ℕ) :
    Summable fun n : ℕ => (n : ℝ) * (krikunNumber n p * (12 * √3)⁻¹ ^ n) := by
  -- by the asymptotics of Krikun's numbers, the terms are `O(n^(-3/2))`
  have hO : (fun n : ℕ => (n : ℝ) * (krikunNumber n p * (12 * √3)⁻¹ ^ n)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h := ((isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul
      ((isEquivalent_krikunNumber p).isBigO.mul
        (isBigO_refl (fun n : ℕ => (12 * √3)⁻¹ ^ n) atTop)))
    refine h.trans (IsBigO.of_bound |krikunConstant p| ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow : (12 * √3) ^ n * (12 * √3)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
    have hrpow : (n : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ)) = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [show (-(3 / 2 : ℝ)) = 1 + -(5 / 2) by norm_num, Real.rpow_add hn0, Real.rpow_one]
    have heq : (n : ℝ) * (krikunConstant p * (12 * √3) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ)) *
        (12 * √3)⁻¹ ^ n) = krikunConstant p * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← hrpow]
      linear_combination
        (n : ℝ) * krikunConstant p * (n : ℝ) ^ (-(5 / 2 : ℝ)) * hpow
    rw [heq, norm_mul, Real.norm_eq_abs]
  exact summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by norm_num)) hO

/-- At the critical weight `1 / (12√3)`, the generating function of Krikun's numbers
converges. -/
theorem _root_.Nat.summable_krikunNumber_mul_pow (p : ℕ) :
    Summable fun n : ℕ => krikunNumber n p * (12 * √3)⁻¹ ^ n := by
  refine Summable.of_norm_bounded_eventually_nat
    (Nat.summable_natCast_mul_krikunNumber_mul_pow p) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnn : 0 ≤ krikunNumber n p * (12 * √3)⁻¹ ^ n :=
    mul_nonneg (Nat.krikunNumber_nonneg n p) (by positivity)
  rw [Real.norm_of_nonneg hnn]
  exact le_mul_of_one_le_left hnn (by exact_mod_cast hn)

/-! ### The series `B = 1 + X B^(3/2)` -/

/-- The generalized binomial series with parameter `3 / 2`: the power series `B` with constant
coefficient `1` and `B = 1 + X B^(3/2)`. -/
private noncomputable def binomialB : ℝ⟦X⟧ := 1 + lagrangeSolution (binomialSeries ℝ (3 / 2 : ℝ))

private theorem constantCoeff_binomialB : constantCoeff binomialB = 1 := by
  simp [binomialB]

/-- The square root `Y = B^(1/2)`. -/
private noncomputable def sqrtB : ℝ⟦X⟧ := binomialB.binomialPow (1 / 2 : ℝ)

private theorem sqrtB_pow (k : ℕ) : sqrtB ^ k = binomialB.binomialPow (k / 2 : ℝ) := by
  rw [sqrtB, pow_binomialPow constantCoeff_binomialB, nsmul_eq_mul, mul_one_div]

/-- The functional equation `Y² = 1 + X Y³`. -/
private theorem sqrtB_sq : sqrtB ^ 2 = 1 + X * sqrtB ^ 3 := by
  rw [sqrtB_pow, sqrtB_pow, Nat.cast_ofNat, Nat.cast_ofNat, div_self two_ne_zero,
    binomialPow_one constantCoeff_binomialB]
  exact one_add_lagrangeSolution_binomialSeries_eq (A := ℝ) (3 / 2 : ℝ)

/-- `B^((2m - 1)/2) = Y^(2m + 1) - X Y^(2m + 2)`, for every `m ≥ 0`. -/
private theorem binomialPow_binomialB (m : ℕ) :
    binomialB.binomialPow (((2 * m : ℕ) - 1) / 2 : ℝ) =
      sqrtB ^ (2 * m + 1) - X * sqrtB ^ (2 * m + 2) := by
  have h : binomialB.binomialPow (((2 * m : ℕ) - 1) / 2 : ℝ) * sqrtB = sqrtB ^ (2 * m) := by
    rw [sqrtB_pow, sqrtB, ← binomialPow_add constantCoeff_binomialB]
    congr 1
    ring
  -- multiply `1 = Y (Y - X Y²)` by `B^((2m - 1)/2)`
  linear_combination (sqrtB - X * sqrtB ^ 2) * h -
    binomialB.binomialPow (((2 * m : ℕ) - 1) / 2 : ℝ) * sqrtB_sq

/-- The coefficients of `B^((j - 1)/2)`, by Lagrange inversion:
`2ⁿ (n + 1)! (n + j)‼ [Xⁿ⁺¹] B^((j - 1)/2) = (j - 1)/2 · (3n + j)‼`. -/
private theorem coeff_binomialPow_binomialB (j n : ℕ) :
    2 ^ n * (n + 1)! * (n + j)‼ * coeff (n + 1) (binomialB.binomialPow ((j - 1) / 2 : ℝ)) =
      (j - 1) / 2 * (3 * n + j)‼ := by
  have h := natCast_mul_coeff_binomialPow_one_add_lagrangeSolution_binomialSeries (A := ℝ)
    (3 / 2 : ℝ) ((j - 1) / 2) n.succ_pos
  rw [← binomialB, Algebra.algebraMap_self_apply, Nat.succ_eq_add_one, Nat.add_sub_cancel] at h
  have hd := Nat.cast_doubleFactorial_add_two_mul (R := ℝ)
    (x := (n + 1 : ℕ) * (3 / 2) + (j - 1) / 2 - 1) (n + j) n (by push_cast; ring)
  rw [show n + j + 2 * n = 3 * n + j by ring] at hd
  rw [hd, Nat.factorial_succ, Nat.cast_mul]
  linear_combination 2 ^ n * (n ! : ℝ) * (n + j)‼ * h

/-! ### Krikun's numbers as coefficients -/

/-- Krikun's number in terms of the coefficients of the powers of `B`, for `n ≥ 1` and `p ≥ 1`
(here `n + 1` and `q + 1`). -/
private theorem krikunNumber_succ_succ (n q : ℕ) :
    (2 * q + 1) * (2 * q - 1) * krikunNumber (n + 1) (q + 1) =
      (2 * (q + 1)).choose (q + 1) * 8 ^ n *
        (3 * (q + 1 / 2) * coeff (n + 1) (binomialB.binomialPow (((2 * q : ℕ) - 1) / 2 : ℝ)) -
          (q - 1 / 2) *
            coeff (n + 1) (binomialB.binomialPow (((2 * (q + 1) : ℕ) - 1) / 2 : ℝ))) := by
  have h1 := coeff_binomialPow_binomialB (2 * q) n
  have h2 := coeff_binomialPow_binomialB (2 * (q + 1)) n
  have hK := (eq_krikunNumber_iff (n := n + 1) (p := q + 1)).1 rfl
  rw [show 2 * (q + 1) + (n + 1) - 1 = n + 2 * q + 2 by omega,
    show 2 * (q + 1) + 3 * (n + 1) - 5 = 3 * n + 2 * q by omega,
    Nat.doubleFactorial_add_two] at hK
  rw [show n + 2 * (q + 1) = n + 2 * q + 2 by ring,
    show 3 * n + 2 * (q + 1) = 3 * n + 2 * q + 2 by ring, Nat.doubleFactorial_add_two,
    Nat.doubleFactorial_add_two] at h2
  have hD : (0 : ℝ) < (n + 1)! * (n + 2 * q)‼ * (n + 2 * q + 2) := by
    have : (0 : ℝ) < (n + 2 * q)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
    positivity
  have h8 : (8 : ℝ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  refine mul_left_cancel₀ hD.ne' ?_
  push_cast at h1 h2 hK ⊢
  rw [pow_succ] at hK
  rw [h8]
  linear_combination (2 * q + 1) * (2 * q - 1) / 4 * hK -
    ((2 * (q + 1)).choose (q + 1) : ℝ) * 4 ^ n * 3 * (q + 1 / 2) * (n + 2 * q + 2) * h1 +
    ((2 * (q + 1)).choose (q + 1) : ℝ) * 4 ^ n * (q - 1 / 2) * h2

/-- The coefficients of `Y` in terms of Krikun's numbers of the `1`-gon. -/
private theorem coeff_succ_sqrtB (n : ℕ) :
    coeff (n + 1) sqrtB = (3 * n + 2) / (4 * 8 ^ n) * krikunNumber (n + 1) 1 := by
  have h := coeff_binomialPow_binomialB 2 n
  have hexp : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  have hK := (eq_krikunNumber_iff (n := n + 1) (p := 1)).1 rfl
  rw [hexp, ← sqrtB, Nat.doubleFactorial_add_two (3 * n)] at h
  rw [show 2 * 1 + (n + 1) - 1 = n + 2 by omega, show 2 * 1 + 3 * (n + 1) - 5 = 3 * n by omega,
    pow_succ, Nat.choose_one_right] at hK
  have hD : (0 : ℝ) < (n + 1)! * (n + 2)‼ := by
    have : (0 : ℝ) < (n + 2)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
    positivity
  have h8 : (8 : ℝ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), h8]
  refine mul_left_cancel₀ hD.ne' ?_
  push_cast at h hK ⊢
  linear_combination 4 ^ n * 4 * h - (3 * n + 2) / 4 * hK

/-! ### Values at the critical point -/

/-- The terms of `Y` at the critical point `8 / (12√3)` are absolutely summable. -/
private theorem summable_norm_sqrtB :
    Summable fun n => ‖coeff n sqrtB • (8 * (12 * √3)⁻¹ : ℝ) ^ n‖ := by
  rw [← summable_nat_add_iff 1]
  have hS := (((summable_nat_add_iff 1).2
    (Nat.summable_natCast_mul_krikunNumber_mul_pow 1)).mul_left 6).sub
      (((summable_nat_add_iff 1).2 (Nat.summable_krikunNumber_mul_pow 1)).mul_left 2)
  refine hS.congr fun n => ?_
  have hK := Nat.krikunNumber_nonneg (n + 1) 1
  rw [coeff_succ_sqrtB, smul_eq_mul, Real.norm_of_nonneg (by positivity), mul_pow, pow_succ 8]
  field_simp
  push_cast
  ring

/-- The value of `Y` at the critical point `8 / (12√3)` is `√3`. -/
private theorem evalAt_sqrtB : sqrtB.evalAt (8 * (12 * √3)⁻¹ : ℝ) = √3 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 := (summable_norm_coeff_pow_smul_pow summable_norm_sqrtB 3).of_norm
  have h1 (x : ℝ) : Summable fun n => coeff n (1 : ℝ⟦X⟧) • x ^ n :=
    .of_norm (by simpa using summable_norm_coeff_coe_smul_pow (1 : Polynomial ℝ) x)
  have hfun := evalAt_add_of_summable (h1 _) (hasSum_coeff_X_mul_smul_pow h3).summable
  rw [← sqrtB_sq, evalAt_one, evalAt_X_mul_of_summable h3,
    evalAt_pow_of_summable_norm summable_norm_sqrtB,
    evalAt_pow_of_summable_norm summable_norm_sqrtB] at hfun
  have hy0 : 0 ≤ sqrtB.evalAt (8 * (12 * √3)⁻¹ : ℝ) := by
    rw [evalAt_def]
    refine tsum_nonneg fun n => smul_nonneg ?_ (by positivity)
    cases n with
    | zero => simp [sqrtB, constantCoeff_binomialB]
    | succ n =>
      rw [coeff_succ_sqrtB]
      exact mul_nonneg (by positivity) (Nat.krikunNumber_nonneg _ _)
  generalize sqrtB.evalAt (8 * (12 * √3)⁻¹ : ℝ) = y at hfun hy0
  -- the cubic equation for `y` has the double root `√3` and the root `-√3 / 2`
  have hroot : (y - √3) ^ 2 * (2 * √3 * y + 3) = 0 := by
    field_simp at hfun
    linear_combination (-(√3 / 4)) * hfun + (2 * √3 * y - y ^ 2) * hs
  have hpos : 2 * √3 * y + 3 ≠ 0 := by positivity
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hroot).resolve_right hpos))

/-- The value of `B^((2m - 1)/2)` at the critical point `8 / (12√3)` is `3^m / √3`. -/
private theorem hasSum_binomialPow_binomialB (m : ℕ) :
    HasSum (fun n => coeff n (binomialB.binomialPow (((2 * m : ℕ) - 1) / 2 : ℝ)) *
      (8 * (12 * √3)⁻¹) ^ n) (3 ^ m / √3) := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 := hasSum_evalAt_of_summable_norm
    (summable_norm_coeff_pow_smul_pow summable_norm_sqrtB (2 * m + 1))
  have h2 := hasSum_coeff_X_mul_smul_pow
    (summable_norm_coeff_pow_smul_pow summable_norm_sqrtB (2 * m + 2)).of_norm
  rw [evalAt_pow_of_summable_norm summable_norm_sqrtB, evalAt_sqrtB] at h1
  rw [evalAt_pow_of_summable_norm summable_norm_sqrtB, evalAt_sqrtB] at h2
  convert h1.sub h2 using 1
  · funext n
    rw [binomialPow_binomialB, map_sub, ← sub_smul, smul_eq_mul]
  · rw [pow_add, pow_add, pow_mul, hs]
    field_simp
    linear_combination (-12 : ℝ) * hs

/-! ### The critical partition function -/

/-- For `p ≥ 1`, the sum over `n ≥ 1` of Krikun's numbers at the critical weight `1 / (12√3)` is
`C(2p, p) (3^p / √3 - 2p) / (8 (2p - 1) (2p - 3))`. For `p = 0` the sum is `0` and the right-hand
side is not. -/
theorem hasSum_krikunNumber_succ_mul_pow {p : ℕ} (hp : p ≠ 0) :
    HasSum (fun n : ℕ => krikunNumber (n + 1) p * (12 * √3)⁻¹ ^ (n + 1))
      ((2 * p).choose p * (3 ^ p / √3 - 2 * p) / (8 * (2 * p - 1) * (2 * p - 3))) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp
  have hq : (2 * q - 1 : ℝ) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (by omega : 2 * q ≠ 1)
  have hq' : (2 * q + 1 : ℝ) ≠ 0 := by positivity
  have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_binomialPow_binomialB q)
  have h2 := (hasSum_nat_add_iff' 1).2 (hasSum_binomialPow_binomialB (q + 1))
  simp only [Finset.sum_range_one, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_binomialPow constantCoeff_binomialB] at h1 h2
  have h := ((h1.mul_left (3 * (q + 1 / 2 : ℝ))).sub (h2.mul_left (q - 1 / 2 : ℝ))).mul_left
    ((2 * (q + 1)).choose (q + 1) / (8 * ((2 * q + 1) * (2 * q - 1))) : ℝ)
  convert h using 1
  · funext n
    have hK := krikunNumber_succ_succ n q
    rw [mul_pow, pow_succ (8 : ℝ)]
    field_simp
    linear_combination 2 * hK
  · push_cast
    rw [show (2 * (q + 1) - 1 : ℝ) = 2 * q + 1 by ring,
      show (2 * (q + 1) - 3 : ℝ) = 2 * q - 1 by ring]
    field_simp
    ring

/-- **The critical partition function of the `1`-gon** (Bertoin–Curien–Kortchemski, (6)): the sum
over `n ≥ 1` of `krikunNumber n 1 / (12√3)ⁿ` is `(2 - √3) / 4`. The term `n = 0` is left out: no
triangulation of the `1`-gon has no inner vertex, while `krikunNumber 0 1 = 1 / 2`. -/
theorem hasSum_krikunNumber_succ_one_mul_pow :
    HasSum (fun n : ℕ => krikunNumber (n + 1) 1 * (12 * √3)⁻¹ ^ (n + 1)) ((2 - √3) / 4) := by
  have h := hasSum_krikunNumber_succ_mul_pow one_ne_zero
  convert h using 1
  rw [Nat.choose_one_right]
  norm_num
  field_simp
  ring

/-- **The critical partition function of the `p`-gon** for `p ≥ 2` (Bertoin–Curien–Kortchemski,
(6)): the sum over `n ≥ 0` of `krikunNumber n p / (12√3)ⁿ` is `6^p (2p - 5)‼ / (8√3 p!)`, where
`(2p - 5)‼ = 1` at `p = 2`. -/
theorem hasSum_krikunNumber_mul_pow {p : ℕ} (hp : 2 ≤ p) :
    HasSum (fun n : ℕ => krikunNumber n p * (12 * √3)⁻¹ ^ n)
      (6 ^ p * (2 * p - 5)‼ / (8 * √3 * p !)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hdf : ((2 * k + 3)‼ : ℝ) = (2 * k + 3) * ((2 * k + 1) * (2 * k - 1)‼) := by
    rw [Nat.doubleFactorial_two_mul_add_three]
    push_cast
    ring
  have : (0 : ℝ) < (2 * k - 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
  have hidx : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  have hidx' : 2 * (k + 2) - 5 = 2 * k - 1 := by omega
  -- the term `n = 0`
  have hzero : krikunNumber 0 (k + 2) =
      (k + 2) * (2 * (k + 2)).choose (k + 2) / (4 * ((2 * k + 3) * (2 * k + 1))) := by
    rw [krikunNumber_def, mul_zero, add_zero, hidx, hidx', hdf]
    simp only [pow_zero, Nat.factorial_zero]
    push_cast
    field_simp
  -- the closed form in terms of the central binomial coefficient
  have hclosed : 6 ^ (k + 2) * (2 * (k + 2) - 5)‼ / (8 * √3 * (k + 2)!) =
      (2 * (k + 2)).choose (k + 2) * 3 ^ (k + 2) / (8 * √3 * ((2 * k + 3) * (2 * k + 1))) := by
    have hC : ((2 * (k + 2)).choose (k + 2) : ℝ) * (k + 2)! = 2 ^ (k + 2) * (2 * k + 3)‼ := by
      have h := Nat.centralBinom_mul_factorial (k + 2)
      rw [Nat.centralBinom_eq_two_mul_choose, hidx] at h
      exact_mod_cast h
    have h6 : (6 : ℝ) ^ (k + 2) = 2 ^ (k + 2) * 3 ^ (k + 2) := by rw [← mul_pow]; norm_num
    rw [hdf] at hC
    rw [hidx', h6, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(3 : ℝ) ^ (k + 2) * (8 * √3)) * hC
  refine (hasSum_nat_add_iff' 1).1 ?_
  convert hasSum_krikunNumber_succ_mul_pow (Nat.succ_ne_zero (k + 1)) using 1
  have h1 : (2 * ((k + 2 : ℕ) : ℝ) - 1) = 2 * k + 3 := by push_cast; ring
  have h3 : (2 * ((k + 2 : ℕ) : ℝ) - 3) = 2 * k + 1 := by push_cast; ring
  rw [Finset.sum_range_one, pow_zero, mul_one, hzero, hclosed, Nat.succ_eq_add_one, h1, h3]
  push_cast
  field_simp
  ring

/-! ### The critical partition function as an extended nonnegative real -/

/-- **The critical partition function of the `p`-gon**,
`Z(p) = ∑ₙ a(n, p) (12√3)⁻ⁿ`, where `a(n, p)` is given by Krikun's number, except at
`(n, p) = (0, 1)`, where it is zero. -/
noncomputable def criticalDiskPartition (p : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal
    ((if n = 0 ∧ p = 1 then 0 else krikunNumber n p) * (12 * √3)⁻¹ ^ n)

/-- Unfolding formula for `TauCeti.criticalDiskPartition`. -/
theorem criticalDiskPartition_def (p : ℕ) :
    criticalDiskPartition p =
      ∑' n : ℕ, ENNReal.ofReal
        ((if n = 0 ∧ p = 1 then 0 else krikunNumber n p) * (12 * √3)⁻¹ ^ n) :=
  (rfl)

/-- The critical partition function vanishes at perimeter zero. -/
@[simp]
theorem criticalDiskPartition_zero : criticalDiskPartition 0 = 0 := by
  simp [criticalDiskPartition]

private theorem tsum_ofReal_of_hasSum {f : ℕ → ℝ} {a : ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : HasSum f a) : ∑' n, ENNReal.ofReal (f n) = ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hf h.summable, h.tsum_eq]

/-- The critical partition function of the `1`-gon is `(2 - √3) / 4`. -/
@[simp]
theorem criticalDiskPartition_one :
    criticalDiskPartition 1 = ENNReal.ofReal ((2 - √3) / 4) := by
  rw [criticalDiskPartition_def]
  refine tsum_ofReal_of_hasSum (fun n => ?_) ?_
  · have := Nat.krikunNumber_nonneg n 1
    split_ifs <;> positivity
  · apply (hasSum_nat_add_iff' 1).mp
    simpa using hasSum_krikunNumber_succ_one_mul_pow

/-- The critical partition function of the `p`-gon for `p ≥ 2` is
`6^p (2p - 5)‼ / (8√3 p!)`. -/
theorem criticalDiskPartition_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    criticalDiskPartition p =
      ENNReal.ofReal (6 ^ p * (2 * p - 5)‼ / (8 * √3 * p !)) := by
  rw [criticalDiskPartition_def]
  have hp1 : p ≠ 1 := by omega
  simp only [hp1, and_false, ↓reduceIte]
  exact tsum_ofReal_of_hasSum
    (fun n => mul_nonneg (Nat.krikunNumber_nonneg n p) (by positivity))
    (hasSum_krikunNumber_mul_pow hp)

/-- The critical partition function is finite at every perimeter. -/
theorem criticalDiskPartition_ne_top (p : ℕ) : criticalDiskPartition p ≠ ∞ := by
  rcases p with _ | _ | p
  · simp
  · simp
  · rw [criticalDiskPartition_of_two_le (by omega)]
    exact ENNReal.ofReal_ne_top

end TauCeti
