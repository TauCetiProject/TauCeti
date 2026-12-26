/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Units
public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Symmetrization
import Mathlib.Tactic.FinCases

/-!
# Examples of formal Nahm series and their symmetrizations

The `q`-difference system of the formal Nahm series holds over the rational function field `ℚ(q)`
for every symmetric integral matrix, and so does the product formula for `F_A F_{1 - A}`. The
remaining examples evaluate exponents and coefficients:

* for `A = -1` the exponent at `n = 2` is `-3`, so negative powers of `q` occur;
* for `A = !![0, 1; 0, 0]` and `n = (1, 1)` the numerator of the exponent is `1`, so the exponent
  identity fails without symmetry;
* for `A = 3` and `q = 2` the coefficients of `1`, `t` and `t ^ 2` are `1`, `8` and `512 / 3`.

The symmetrization `S_0(t, q)` (`TauCeti.formalNahmSymmetrization` with shift `0`) has Laurent
polynomials in `q` as coefficients. It is defined at every unit `q` of a commutative ring, and for
symmetric `A` it equals the product `F_A(t, q) F_A(t, q⁻¹)` when every `1 - q ^ n` with `n > 0` is a
unit (`TauCeti.formalNahmSeries_mul_formalNahmSeries_inv`). Its coefficients in two cases:

* for `A = 3` the coefficient of `t ^ k` is `q ^ (-k (k + 1)) [3 k + 2, k]_q`. For `k = 1` this is
  `q⁻² + q⁻¹ + 1 + q + q²`;
* for `A = -1` the upper index of the Gaussian binomial is negative, and the coefficient of `t ^ 2`
  at `q = 2` is `155 / 8`, not `0`.

## Main results

* `TauCeti.Examples.formalNahmSeries_ratFunc_qDifference`: the `q`-difference system over `ℚ(q)`.
* `TauCeti.Examples.coeff_one_formalNahmSeries_three`,
  `TauCeti.Examples.coeff_two_formalNahmSeries_three`: the coefficients for `A = 3`, `q = 2`.
* `TauCeti.Examples.coeff_formalNahmSeries_ratFunc_mul_one_sub`: the product formula over `ℚ(q)`.
* `TauCeti.Examples.coeff_formalNahmSymmetrization_three`,
  `TauCeti.Examples.coeff_one_formalNahmSymmetrization_three`,
  `TauCeti.Examples.coeff_two_formalNahmSymmetrization_neg_one`: coefficients of the
  symmetrization for `A = 3` and `A = -1`.

## References

* S. Garoufalidis and C. Wheeler, *Explicit classes in Habiro cohomology*, arXiv:2505.19885,
  Proposition 1.14, for the product `F_A(t, q) F_A(t, q⁻¹)`.
-/

public section

open Matrix MvPowerSeries

namespace TauCeti.Examples

/-- The `q`-difference system of the formal Nahm series over the rational function field `ℚ(q)`. -/
theorem formalNahmSeries_ratFunc_qDifference {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : (RatFunc ℚ)ˣ} (hq : (q : RatFunc ℚ) = RatFunc.X)
    (j : ι) :
    formalNahmSeries A q - torusScale q (Pi.single j 1) (formalNahmSeries A q) =
      C (((-q) ^ A j j : (RatFunc ℚ)ˣ) : RatFunc ℚ) * X j *
        torusScale q (A.col j) (formalNahmSeries A q) :=
  formalNahmSeries_qDifference hA (fun n ↦ hq ▸ RatFunc.isUnit_one_sub_X_pow_succ n) j

/-- For `A = -1` the exponent at `n = 2` is `-3`. -/
theorem formalExponent_neg_one_two : formalExponent !![(-1 : ℤ)] ![2] = -3 := by
  rw [formalExponent_def]
  decide

/-- For the nonsymmetric matrix `!![0, 1; 0, 0]` the numerator of the exponent at `(1, 1)` is `1`,
which is not twice the exponent. -/
theorem formalExponent_zero_one_zero_zero_one_one :
    ![1, 1] ⬝ᵥ !![(0 : ℤ), 1; 0, 0] *ᵥ ![1, 1] + !![(0 : ℤ), 1; 0, 0].diag ⬝ᵥ ![1, 1] = 1 ∧
      formalExponent !![(0 : ℤ), 1; 0, 0] ![1, 1] = 0 := by
  rw [formalExponent_def]
  decide

/-- For `A = 3` and `q = 2` the coefficient of `t` is `8`. -/
theorem coeff_one_formalNahmSeries_three {q : ℚˣ} (hq : (q : ℚ) = 2) :
    coeff (Finsupp.single 0 1) (formalNahmSeries !![(3 : ℤ)] q) = 8 := by
  have hn : (fun i : Fin 1 ↦ ((Finsupp.single 0 1 : Fin 1 →₀ ℕ) i : ℤ)) = ![1] := by
    ext i; fin_cases i; simp
  have he : formalExponent !![(3 : ℤ)] ![1] = 3 := by rw [formalExponent_def]; decide
  have hd : !![(3 : ℤ)].diag ⬝ᵥ ![1] = 3 := by decide
  rw [coeff_formalNahmSeries, hn, he, hd]
  norm_num [qPochhammer_def, hq, Finset.prod_range_succ, Units.val_zpow_eq_zpow_val]

/-- For `A = 3` and `q = 2` the coefficient of `t ^ 2` is `512 / 3`. -/
theorem coeff_two_formalNahmSeries_three {q : ℚˣ} (hq : (q : ℚ) = 2) :
    coeff (Finsupp.single 0 2) (formalNahmSeries !![(3 : ℤ)] q) = 512 / 3 := by
  have hn : (fun i : Fin 1 ↦ ((Finsupp.single 0 2 : Fin 1 →₀ ℕ) i : ℤ)) = ![2] := by
    ext i; fin_cases i; simp
  have he : formalExponent !![(3 : ℤ)] ![2] = 9 := by rw [formalExponent_def]; decide
  have hd : !![(3 : ℤ)].diag ⬝ᵥ ![2] = 6 := by decide
  rw [coeff_formalNahmSeries, hn, he, hd]
  norm_num [qPochhammer_def, hq, Finset.prod_range_succ, Units.val_zpow_eq_zpow_val]

/-- The product formula for `F_A F_{1 - A}` over the rational function field `ℚ(q)`, for every
symmetric integral matrix `A`. -/
theorem coeff_formalNahmSeries_ratFunc_mul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : (RatFunc ℚ)ˣ} (hq : (q : RatFunc ℚ) = RatFunc.X)
    (n : ι →₀ ℕ) :
    coeff n (formalNahmSeries A q * formalNahmSeries (1 - A) q) =
      (((-1) ^ ((A - 1).diag ⬝ᵥ fun i ↦ (n i : ℤ)) *
        q ^ (-formalExponent (A - 1) fun i ↦ (n i : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        ∏ i, signedGaussianBinomial q ((A *ᵥ fun i ↦ (n i : ℤ)) i + A i i - 1) (n i) :=
  coeff_formalNahmSeries_mul_formalNahmSeries_one_sub hA
    (fun n ↦ hq ▸ RatFunc.isUnit_one_sub_X_pow_succ n) n

/-- For `A = 3` the coefficient of `t ^ k` in the symmetrization `S_0(t, q)` is
`q ^ (-k (k + 1)) [3 k + 2, k]_q`, at every unit `q` of a commutative ring. When every `1 - q ^ n`
with `n > 0` is a unit, `S_0(t, q)` is the product `F_A(t, q) F_A(t, q⁻¹)`
(`formalNahmSeries_mul_formalNahmSeries_inv`). -/
theorem coeff_formalNahmSymmetrization_three {R : Type*} [CommRing R] (q : Rˣ) (k : ℕ) :
    coeff (Finsupp.single 0 k) (formalNahmSymmetrization !![(3 : ℤ)] q 0) =
      ((q ^ (-(k * (k + 1) : ℤ)) : Rˣ) : R) * gaussianBinomial (q : R) (3 * k + 2) k := by
  have hn : (fun i : Fin 1 ↦ ((Finsupp.single 0 k : Fin 1 →₀ ℕ) i : ℤ)) = ![(k : ℤ)] := by
    ext i; fin_cases i; simp
  have hA : !![(3 : ℤ)] - 1 = !![(2 : ℤ)] := by decide
  have hd : !![(2 : ℤ)].diag ⬝ᵥ ![(k : ℤ)] = 2 * k := by simp [dotProduct]
  have he : formalExponent !![(2 : ℤ)] ![(k : ℤ)] = k * (k + 1) := by
    rw [formalExponent_def, hd]
    refine Int.ediv_eq_of_eq_mul_right two_ne_zero ?_
    simp [dotProduct, mulVec]
    ring
  have hidx : (!![(3 : ℤ)] *ᵥ ![(k : ℤ)]) 0 + !![(3 : ℤ)] 0 0 + (0 : Fin 1 → ℤ) 0 - 1 =
      ((3 * k + 2 : ℕ) : ℤ) := by
    simp [mulVec, dotProduct]
    ring
  rw [coeff_formalNahmSymmetrization, hn, hA, hd, he, Fin.prod_univ_one, hidx,
    Finsupp.single_eq_same, signedGaussianBinomial_natCast, _root_.zpow_mul]
  simp

/-- For `A = 3` the coefficient of `t` in the symmetrization `S_0(t, q)` is
`q⁻² + q⁻¹ + 1 + q + q²`, at every unit `q` of a commutative ring. -/
theorem coeff_one_formalNahmSymmetrization_three {R : Type*} [CommRing R] (q : Rˣ) :
    coeff (Finsupp.single 0 1) (formalNahmSymmetrization !![(3 : ℤ)] q 0) =
      ((q⁻¹ : Rˣ) : R) ^ 2 + ((q⁻¹ : Rˣ) : R) + 1 + q + (q : R) ^ 2 := by
  have h : ((q⁻¹ : Rˣ) : R) * q = 1 := q.inv_mul
  have h5 : gaussianBinomial (q : R) 5 1 = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
    simp [gaussianBinomial_succ_succ]
    ring
  have h2 : q ^ (-((1 : ℕ) * ((1 : ℕ) + 1) : ℤ)) = q⁻¹ ^ 2 := by
    rw [← zpow_natCast, _root_.inv_zpow']
    simp
  rw [coeff_formalNahmSymmetrization_three, h2, h5, Units.val_pow_eq_pow_val]
  linear_combination (((q⁻¹ : Rˣ) : R) + (1 + ((q⁻¹ : Rˣ) : R) * q) * (1 + q + (q : R) ^ 2)) * h

/-- For `A = -1` and `q = 2` the coefficient of `t ^ 2` in the symmetrization `S_0(t, q)` is
`155 / 8`. The Gaussian binomial in it is `[-4, 2]_2 = 155 / 512`. -/
theorem coeff_two_formalNahmSymmetrization_neg_one {q : ℚˣ} (hq : (q : ℚ) = 2) :
    coeff (Finsupp.single 0 2) (formalNahmSymmetrization !![(-1 : ℤ)] q 0) = 155 / 8 := by
  have hn : (fun i : Fin 1 ↦ ((Finsupp.single 0 2 : Fin 1 →₀ ℕ) i : ℤ)) = ![2] := by
    ext i; fin_cases i; simp
  have hA : !![(-1 : ℤ)] - 1 = !![(-2 : ℤ)] := by decide
  have hd : !![(-2 : ℤ)].diag ⬝ᵥ ![2] = -4 := by decide
  have he : formalExponent !![(-2 : ℤ)] ![2] = -6 := by rw [formalExponent_def]; decide
  have hidx : (!![(-1 : ℤ)] *ᵥ ![2]) 0 + !![(-1 : ℤ)] 0 0 + (0 : Fin 1 → ℤ) 0 - 1 =
      -((3 : ℕ) + 1) := by decide
  rw [coeff_formalNahmSymmetrization, hn, hA, hd, he, Fin.prod_univ_one, hidx,
    Finsupp.single_eq_same, signedGaussianBinomial_neg_succ]
  norm_num [gaussianBinomial_succ_succ, hq, Units.val_zpow_eq_zpow_val]

end TauCeti.Examples
