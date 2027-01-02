/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Log.Unit
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Int.Interval
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Zhu square-bracket coefficients

For a state of natural weight `k`, Zhu's logarithmic coordinate change uses the coefficients

`c(k,m,i) = [X^(i-m)] ((1+X)^(k-1) u^m)`,

where `u = log(1+X)/X` and all three mode indices are integers.  Both factors are units, so the
definition covers negative modes and the vacuum weight `k = 0` without truncating an exponent.

The construction follows Zhu, JAMS 9 (1996), section 4, and Gannon, *Moonshine beyond the
Monster*, equation (5.3.16).  The formalization is adapted from work of Fedor K. Popov and
Leonardo Rastelli in *Vertex Operator Algebras in Lean*, developed with Claude.
-/

public section

namespace TauCeti

open PowerSeries

/-- The series `1 + X` is a unit. -/
theorem isUnit_one_add_X : IsUnit (1 + X : ℂ⟦X⟧) :=
  isUnit_iff_constantCoeff.mpr (by simp)

/-- The unit `1 + X`, used with integer exponents at vacuum weight zero. -/
noncomputable def oneAddXUnit : ℂ⟦X⟧ˣ :=
  isUnit_one_add_X.unit

/-- The underlying series of `oneAddXUnit` is `1 + X`. -/
@[simp] theorem coe_oneAddXUnit : (oneAddXUnit : ℂ⟦X⟧) = 1 + X :=
  IsUnit.unit_spec _

/-- At a nonnegative integer exponent, the value of the unit power is the ordinary power. -/
theorem coe_oneAddXUnit_zpow_natCast (n : ℕ) :
    (↑(oneAddXUnit ^ (n : ℤ)) : ℂ⟦X⟧) = (1 + X) ^ n := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_oneAddXUnit]

/-- At weight `k ≥ 1`, the exponent `k - 1` is the ordinary natural exponent. -/
theorem coe_oneAddXUnit_zpow_weight {k : ℕ} (hk : 1 ≤ k) :
    (↑(oneAddXUnit ^ ((k : ℤ) - 1)) : ℂ⟦X⟧) = (1 + X) ^ (k - 1) := by
  have h : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  rw [h, coe_oneAddXUnit_zpow_natCast]

/-- The natural-index square-bracket coefficient
`[X^i] ((1+X)^(k-1) * log(1+X)^m)`. -/
noncomputable def squareBracketCoeffNat (k m i : ℕ) : ℂ :=
  coeff i
    ((↑(oneAddXUnit ^ ((k : ℤ) - 1)) : ℂ⟦X⟧) * (PowerSeries.log ℂ) ^ m)

/-- At mode zero and positive weight, square-bracket coefficients are binomial coefficients. -/
theorem squareBracketCoeffNat_zero (k i : ℕ) (hk : 1 ≤ k) :
    squareBracketCoeffNat k 0 i = ((k - 1).choose i : ℂ) := by
  have hpoly : ((1 + X : ℂ⟦X⟧) ^ (k - 1)) =
      (((1 + Polynomial.X : Polynomial ℂ) ^ (k - 1) : Polynomial ℂ) : ℂ⟦X⟧) := by
    simp only [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [squareBracketCoeffNat, pow_zero, mul_one, coe_oneAddXUnit_zpow_weight hk, hpoly,
    Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- The all-integer Zhu square-bracket coefficient.  It is zero below the lower-triangular
boundary `i = m`. -/
noncomputable def squareBracketCoeff (k : ℕ) (m i : ℤ) : ℂ :=
  if 0 ≤ i - m then
    coeff (i - m).toNat
      ((↑(oneAddXUnit ^ ((k : ℤ) - 1)) : ℂ⟦X⟧) *
        (↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧))
  else 0

/-- Square-bracket coefficients vanish below their lower-triangular boundary. -/
theorem squareBracketCoeff_of_lt (k : ℕ) {m i : ℤ} (h : i < m) :
    squareBracketCoeff k m i = 0 := by
  rw [squareBracketCoeff, ite_eq_right (by omega)]

/-- A natural power of the logarithmic unit has the expected underlying series. -/
theorem coe_logUnit_zpow_natCast (m : ℕ) :
    (↑(PowerSeries.logUnit ℂ ^ (m : ℤ)) : ℂ⟦X⟧) =
      (PowerSeries.logUnitSeries ℂ) ^ m := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, PowerSeries.coe_logUnit]

/-- The derivative rule for a natural power of the logarithmic unit. -/
theorem derivative_logUnit_natZpow (k : ℕ) :
    d⁄dX (↑(PowerSeries.logUnit ℂ ^ (k : ℤ)) : ℂ⟦X⟧) =
      (k : ℂ⟦X⟧) * (↑(PowerSeries.logUnit ℂ ^ ((k : ℤ) - 1)) : ℂ⟦X⟧) *
        d⁄dX (PowerSeries.logUnitSeries ℂ) := by
  have hk : (↑(PowerSeries.logUnit ℂ ^ (k : ℤ)) : ℂ⟦X⟧) =
      (PowerSeries.logUnitSeries ℂ) ^ k := coe_logUnit_zpow_natCast k
  rcases k with _ | j
  · rw [hk, pow_zero, PowerSeries.derivative_one]
    simp
  · have hk1 : (↑(PowerSeries.logUnit ℂ ^ (((j + 1 : ℕ) : ℤ) - 1)) : ℂ⟦X⟧) =
        (PowerSeries.logUnitSeries ℂ) ^ j := by
      rw [show (((j + 1 : ℕ) : ℤ) - 1) = ((j : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, Units.val_pow_eq_pow_val, PowerSeries.coe_logUnit]
    rw [hk, hk1]
    have h := PowerSeries.derivative_pow (g := PowerSeries.logUnitSeries ℂ) (n := j + 1)
    rw [Nat.add_sub_cancel] at h
    exact h

/-- The derivative rule for a nonnegative integer power of the logarithmic unit. -/
theorem derivative_logUnit_zpow_nonneg {a : ℤ} (ha : 0 ≤ a) :
    d⁄dX (↑(PowerSeries.logUnit ℂ ^ a) : ℂ⟦X⟧) =
      (a : ℂ⟦X⟧) * (↑(PowerSeries.logUnit ℂ ^ (a - 1)) : ℂ⟦X⟧) *
        d⁄dX (PowerSeries.logUnitSeries ℂ) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ha
  exact_mod_cast derivative_logUnit_natZpow k

private theorem logUnit_neg_zpow_mul_derivative {m : ℤ} (hm : m < 0) :
    (↑(PowerSeries.logUnit ℂ ^ (-m)) : ℂ⟦X⟧) *
        d⁄dX (↑(PowerSeries.logUnit ℂ ^ m)) =
      (m : ℂ⟦X⟧) * (↑(PowerSeries.logUnit ℂ ^ (-1 : ℤ)) : ℂ⟦X⟧) *
        d⁄dX (PowerSeries.logUnitSeries ℂ) := by
  have h0 : (↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) *
      ↑(PowerSeries.logUnit ℂ ^ (-m)) = 1 := by
    rw [← Units.val_mul, ← zpow_add, show m + -m = (0 : ℤ) by ring, zpow_zero,
      Units.val_one]
  have hleib : (↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) *
        d⁄dX (↑(PowerSeries.logUnit ℂ ^ (-m))) +
      (↑(PowerSeries.logUnit ℂ ^ (-m)) : ℂ⟦X⟧) *
        d⁄dX (↑(PowerSeries.logUnit ℂ ^ m)) = 0 := by
    have hmul := PowerSeries.derivative.leibniz
      (↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) (↑(PowerSeries.logUnit ℂ ^ (-m)) : ℂ⟦X⟧)
    rw [h0, PowerSeries.derivative_one] at hmul
    simpa only [smul_eq_mul] using hmul.symm
  have dneg := derivative_logUnit_zpow_nonneg (a := -m) (by omega)
  have h1 : (↑(PowerSeries.logUnit ℂ ^ (-m)) : ℂ⟦X⟧) *
      d⁄dX (↑(PowerSeries.logUnit ℂ ^ m)) =
      -((↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) *
        d⁄dX (↑(PowerSeries.logUnit ℂ ^ (-m)))) := by
    linear_combination hleib
  rw [h1, dneg,
    show (↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) *
          (((-m : ℤ) : ℂ⟦X⟧) * ↑(PowerSeries.logUnit ℂ ^ (-m - 1)) *
            d⁄dX (PowerSeries.logUnitSeries ℂ)) =
        ((-m : ℤ) : ℂ⟦X⟧) *
          ((↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) *
            ↑(PowerSeries.logUnit ℂ ^ (-m - 1))) *
          d⁄dX (PowerSeries.logUnitSeries ℂ) by ring,
    ← Units.val_mul, ← zpow_add, show m + (-m - 1) = (-1 : ℤ) by ring]
  push_cast
  ring

private theorem derivative_logUnit_zpow_of_neg {m : ℤ} (hm : m < 0) :
    d⁄dX (↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) =
      (m : ℂ⟦X⟧) * (↑(PowerSeries.logUnit ℂ ^ (m - 1)) : ℂ⟦X⟧) *
        d⁄dX (PowerSeries.logUnitSeries ℂ) := by
  have e1 := logUnit_neg_zpow_mul_derivative hm
  have e2 : (↑(PowerSeries.logUnit ℂ ^ (-m)) : ℂ⟦X⟧) *
        ((m : ℂ⟦X⟧) * (↑(PowerSeries.logUnit ℂ ^ (m - 1)) : ℂ⟦X⟧) *
          d⁄dX (PowerSeries.logUnitSeries ℂ)) =
      (m : ℂ⟦X⟧) * (↑(PowerSeries.logUnit ℂ ^ (-1 : ℤ)) : ℂ⟦X⟧) *
        d⁄dX (PowerSeries.logUnitSeries ℂ) := by
    rw [show (↑(PowerSeries.logUnit ℂ ^ (-m)) : ℂ⟦X⟧) *
            ((m : ℂ⟦X⟧) * (↑(PowerSeries.logUnit ℂ ^ (m - 1)) : ℂ⟦X⟧) *
              d⁄dX (PowerSeries.logUnitSeries ℂ)) =
          (m : ℂ⟦X⟧) * ((↑(PowerSeries.logUnit ℂ ^ (-m)) : ℂ⟦X⟧) *
            ↑(PowerSeries.logUnit ℂ ^ (m - 1))) *
              d⁄dX (PowerSeries.logUnitSeries ℂ) by ring,
      ← Units.val_mul, ← zpow_add, show -m + (m - 1) = (-1 : ℤ) by ring]
  exact mul_left_cancel₀ (Units.ne_zero (PowerSeries.logUnit ℂ ^ (-m))) (by rw [e1, e2])

/-- The derivative rule `d(u^m) = m u^(m-1) d(u)` for every integer `m`. -/
theorem derivative_logUnit_zpow (m : ℤ) :
    d⁄dX (↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) =
      (m : ℂ⟦X⟧) * (↑(PowerSeries.logUnit ℂ ^ (m - 1)) : ℂ⟦X⟧) *
        d⁄dX (PowerSeries.logUnitSeries ℂ) := by
  by_cases hm : 0 ≤ m
  · exact derivative_logUnit_zpow_nonneg hm
  · exact derivative_logUnit_zpow_of_neg (by omega)

/-- Integer coefficients extend the plain natural-index logarithmic coefficients. -/
theorem squareBracketCoeff_natCast (k m i : ℕ) :
    squareBracketCoeff k (m : ℤ) (i : ℤ) = squareBracketCoeffNat k m i := by
  have hrewrite : squareBracketCoeffNat k m i =
      coeff i
        (X ^ m * ((↑(oneAddXUnit ^ ((k : ℤ) - 1)) : ℂ⟦X⟧) *
          (PowerSeries.logUnitSeries ℂ) ^ m)) := by
    rw [squareBracketCoeffNat, ← PowerSeries.X_mul_logUnitSeries ℂ, mul_pow]
    congr 1
    ring
  rw [squareBracketCoeff, hrewrite, coeff_X_pow_mul']
  by_cases h : m ≤ i
  · rw [ite_eq_left (by omega), ite_eq_left h, coe_logUnit_zpow_natCast,
      show ((i : ℤ) - (m : ℤ)).toNat = i - m from by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- The weight-two coefficient generating series used by the transported Witt bracket. -/
noncomputable def squareBracketWittSeries (m : ℤ) : ℂ⟦X⟧ :=
  (1 + X) * (↑(PowerSeries.logUnit ℂ ^ (m + 1)) : ℂ⟦X⟧)

/-- The derivative of the weight-two coefficient generating series. -/
theorem derivative_squareBracketWittSeries (m : ℤ) :
    d⁄dX (squareBracketWittSeries m) =
      (1 + X) * ((m + 1 : ℤ) : ℂ⟦X⟧) *
          (↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) *
            d⁄dX (PowerSeries.logUnitSeries ℂ) +
        (↑(PowerSeries.logUnit ℂ ^ (m + 1)) : ℂ⟦X⟧) := by
  have hdX : d⁄dX (1 + X : ℂ⟦X⟧) = 1 := by
    rw [map_add, PowerSeries.derivative_one, zero_add, PowerSeries.derivative_X]
  simp only [squareBracketWittSeries]
  rw [PowerSeries.derivative.leibniz, derivative_logUnit_zpow (m + 1),
    show m + 1 - 1 = m by ring, hdX]
  simp only [smul_eq_mul, mul_one]
  ring

/-- The transported Witt identity for the square-bracket generating series. -/
theorem squareBracketWittSeries_witt (m n : ℤ) :
    ((m - n : ℤ) : ℂ⟦X⟧) *
        (squareBracketWittSeries m * squareBracketWittSeries n -
          squareBracketWittSeries (m + n)) +
      X * (d⁄dX (squareBracketWittSeries m) * squareBracketWittSeries n -
        squareBracketWittSeries m * d⁄dX (squareBracketWittSeries n)) = 0 := by
  have ha1 : (↑(PowerSeries.logUnit ℂ ^ (m + 1)) : ℂ⟦X⟧) =
      (↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) * PowerSeries.logUnitSeries ℂ := by
    rw [← PowerSeries.coe_logUnit, ← Units.val_mul, ← zpow_add_one]
  have hb1 : (↑(PowerSeries.logUnit ℂ ^ (n + 1)) : ℂ⟦X⟧) =
      (↑(PowerSeries.logUnit ℂ ^ n) : ℂ⟦X⟧) * PowerSeries.logUnitSeries ℂ := by
    rw [← PowerSeries.coe_logUnit, ← Units.val_mul, ← zpow_add_one]
  have hab1 : (↑(PowerSeries.logUnit ℂ ^ (m + n + 1)) : ℂ⟦X⟧) =
      (↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) *
        ↑(PowerSeries.logUnit ℂ ^ n) * PowerSeries.logUnitSeries ℂ := by
    rw [← PowerSeries.coe_logUnit, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
      ← zpow_add_one]
  rw [derivative_squareBracketWittSeries m, derivative_squareBracketWittSeries n]
  simp only [squareBracketWittSeries]
  rw [ha1, hb1, hab1]
  have hODE := PowerSeries.one_add_X_mul_logUnitSeries_add_X_mul_derivative ℂ
  push_cast
  linear_combination
    (((m : ℤ) : ℂ⟦X⟧) - ((n : ℤ) : ℂ⟦X⟧)) * (1 + X) *
      (↑(PowerSeries.logUnit ℂ ^ m) : ℂ⟦X⟧) *
        (↑(PowerSeries.logUnit ℂ ^ n) : ℂ⟦X⟧) * PowerSeries.logUnitSeries ℂ * hODE

/-- The weight-two coefficient is a coefficient of `squareBracketWittSeries`. -/
theorem squareBracketCoeff_two_eq_coeff_wittSeries (m a : ℤ) :
    squareBracketCoeff 2 (m + 1) (a + 1) =
      if 0 ≤ a - m then coeff (a - m).toNat (squareBracketWittSeries m) else 0 := by
  have htwo : (↑(oneAddXUnit ^ (((2 : ℕ) : ℤ) - 1)) : ℂ⟦X⟧) = 1 + X := by
    rw [show (((2 : ℕ) : ℤ) - 1) = (1 : ℤ) by norm_num, zpow_one, coe_oneAddXUnit]
  unfold squareBracketCoeff squareBracketWittSeries
  rw [show (a + 1) - (m + 1) = a - m by ring, htwo]

/-- The antidiagonal coefficient form of Gannon's square-bracket identity. -/
theorem squareBracketWitt_antidiag (m n : ℤ) (J : ℕ) :
    ∑ p ∈ Finset.antidiagonal J,
        coeff p.1 (squareBracketWittSeries m) * coeff p.2 (squareBracketWittSeries n) *
          (((m - n : ℤ) : ℂ) + (p.1 : ℂ) - (p.2 : ℂ)) =
      ((m - n : ℤ) : ℂ) * coeff J (squareBracketWittSeries (m + n)) := by
  have hInt : ∀ (c : ℤ) (g : ℂ⟦X⟧) (k : ℕ),
      coeff k ((c : ℂ⟦X⟧) * g) = (c : ℂ) * coeff k g := by
    intro c g k
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  have hsplit : ∀ p ∈ Finset.antidiagonal J,
      coeff p.1 (squareBracketWittSeries m) * coeff p.2 (squareBracketWittSeries n) *
          (((m - n : ℤ) : ℂ) + (p.1 : ℂ) - (p.2 : ℂ)) =
        ((m - n : ℤ) : ℂ) *
            (coeff p.1 (squareBracketWittSeries m) *
              coeff p.2 (squareBracketWittSeries n)) +
          coeff p.1 (X * d⁄dX (squareBracketWittSeries m)) *
              coeff p.2 (squareBracketWittSeries n) -
            coeff p.1 (squareBracketWittSeries m) *
              coeff p.2 (X * d⁄dX (squareBracketWittSeries n)) := by
    intro p _
    rw [PowerSeries.coeff_X_mul_derivative, PowerSeries.coeff_X_mul_derivative]
    push_cast
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← coeff_mul, ← coeff_mul, ← coeff_mul]
  have hw := congrArg (coeff J) (squareBracketWittSeries_witt m n)
  rw [map_add, map_zero, hInt, map_sub] at hw
  have hbr :
      coeff J (X * d⁄dX (squareBracketWittSeries m) * squareBracketWittSeries n) -
          coeff J (squareBracketWittSeries m *
            (X * d⁄dX (squareBracketWittSeries n))) =
        coeff J (X * (d⁄dX (squareBracketWittSeries m) * squareBracketWittSeries n -
          squareBracketWittSeries m * d⁄dX (squareBracketWittSeries n))) := by
    rw [← map_sub]
    congr 1
    ring
  rw [add_sub_assoc, hbr]
  linear_combination hw

private noncomputable def squareBracketWittSummand (m n j a : ℤ) : ℂ :=
  squareBracketCoeff 2 (m + 1) (a + 1) *
    squareBracketCoeff 2 (n + 1) ((j - a) + 1) * ((2 * a - j : ℤ) : ℂ)

private theorem squareBracketWittSummand_support (m n j : ℤ) :
    Function.support (squareBracketWittSummand m n j) ⊆ ↑(Finset.Icc m (j - n)) := by
  intro a ha
  simp only [Function.mem_support, ne_eq] at ha
  simp only [Finset.coe_Icc, Set.mem_Icc]
  by_contra hc
  push Not at hc
  by_cases h1 : m ≤ a
  · exact ha (by
      unfold squareBracketWittSummand
      rw [squareBracketCoeff_of_lt 2 (show (j - a) + 1 < n + 1 by omega),
        mul_zero, zero_mul])
  · exact ha (by
      unfold squareBracketWittSummand
      rw [squareBracketCoeff_of_lt 2 (show a + 1 < m + 1 by omega), zero_mul, zero_mul])

private theorem squareBracketWitt_weight_reindex (m n j a : ℤ) (ha : m ≤ a ∧ a ≤ j - n) :
    ((2 * a - j : ℤ) : ℂ) =
      ((m - n : ℤ) : ℂ) + (((a - m).toNat : ℤ) : ℂ) -
        (((j - n - a).toNat : ℤ) : ℂ) := by
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ a - m),
    Int.toNat_of_nonneg (by omega : 0 ≤ j - n - a)]
  push_cast
  ring

private theorem squareBracketWittSummand_finsum (m n j : ℤ) (J : ℕ)
    (hJz : (J : ℤ) = j - m - n) :
    ∑ᶠ a : ℤ, squareBracketWittSummand m n j a =
      ∑ p ∈ Finset.antidiagonal J,
        coeff p.1 (squareBracketWittSeries m) * coeff p.2 (squareBracketWittSeries n) *
          (((m - n : ℤ) : ℂ) + (p.1 : ℂ) - (p.2 : ℂ)) := by
  rw [finsum_eq_finsetSum_of_support_subset _ (squareBracketWittSummand_support m n j)]
  refine Finset.sum_nbij' (fun a => ((a - m).toNat, (j - n - a).toNat))
    (fun p => m + (p.1 : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    rw [Finset.mem_antidiagonal]
    dsimp only
    omega
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    simp only [Finset.mem_Icc]
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    dsimp only
    omega
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    obtain ⟨p1, p2⟩ := p
    dsimp only
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    dsimp only
    unfold squareBracketWittSummand
    rw [squareBracketCoeff_two_eq_coeff_wittSeries m a, ite_eq_left (by omega),
      squareBracketCoeff_two_eq_coeff_wittSeries n (j - a), ite_eq_left (by omega),
      show ((j - a) - n).toNat = (j - n - a).toNat by omega,
      squareBracketWitt_weight_reindex m n j a ha]
    push_cast
    ring

private theorem squareBracketWittSummand_eq_zero_of_lt {m n j : ℤ} (hJ : j < m + n) :
    squareBracketWittSummand m n j = fun _ => 0 := by
  funext a
  unfold squareBracketWittSummand
  by_cases h1 : m ≤ a
  · rw [squareBracketCoeff_of_lt 2 (show (j - a) + 1 < n + 1 by omega),
      mul_zero, zero_mul]
  · rw [squareBracketCoeff_of_lt 2 (show a + 1 < m + 1 by omega), zero_mul, zero_mul]

/-- Gannon's square-bracket identity
`Σ_a d[m,a] d[n,j-a] (2a-j) = (m-n) d[m+n,j]`. -/
theorem squareBracketCoeff_witt_identity (m n j : ℤ) :
    ∑ᶠ a : ℤ,
        squareBracketCoeff 2 (m + 1) (a + 1) *
            squareBracketCoeff 2 (n + 1) ((j - a) + 1) * ((2 * a - j : ℤ) : ℂ) =
      ((m - n : ℤ) : ℂ) * squareBracketCoeff 2 (m + n + 1) (j + 1) := by
  change (∑ᶠ a : ℤ, squareBracketWittSummand m n j a) = _
  by_cases hJ : m + n ≤ j
  · obtain ⟨J, hJz⟩ : ∃ J : ℕ, (J : ℤ) = j - m - n :=
      ⟨(j - m - n).toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [squareBracketWittSummand_finsum m n j J hJz,
      squareBracketWitt_antidiag m n J,
      squareBracketCoeff_two_eq_coeff_wittSeries, ite_eq_left (by omega),
      show (j - (m + n)).toNat = J by omega]
  · push Not at hJ
    rw [squareBracketWittSummand_eq_zero_of_lt hJ, finsum_zero,
      squareBracketCoeff_of_lt 2 (show j + 1 < m + n + 1 by omega), mul_zero]

end TauCeti
