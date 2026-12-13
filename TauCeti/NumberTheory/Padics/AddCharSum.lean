/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.PadicNumbers

/-!
# Character sums of additive characters of `ℚ_p`

Let `ε` be an additive character of `ℚ_p` with values in a commutative ring `K`, trivial on `ℤ_p`
and with `ε(p⁻¹) - 1` a unit of `K`, as for the character with values in `L_∞ = L(μ_{p^∞})`
attached to a compatible system of `p`-power roots of unity. Then `ε(z) - 1` is a unit whenever
`‖z‖ > 1`: some natural multiple `b z` of `z` differs from `p⁻¹` by an element of `ℤ_p`, so
`ε(p⁻¹) - 1 = ε(z)^b - 1` is a multiple of `ε(z) - 1`.

The character sums `∑_{i < p^n} ε(i x)` are then

* `p^n`, a unit when `K` is a `ℚ_p`-algebra, for `x ∈ ℤ_p`;
* a unit when `‖x‖ > p^n`, since `(∑_{i < p^n} ε(x)^i) (ε(x) - 1) = ε(p^n x) - 1`;
* zero when `1 < ‖x‖ ≤ p^n`, for the same reason.

## Main results

* `AddChar.isUnit_sub_one_of_one_lt_norm`: `ε(z) - 1` is a unit for `‖z‖ > 1`.
* `AddChar.isUnit_sum_range_of_norm_le_one`, `AddChar.isUnit_sum_range_of_lt_norm`,
  `AddChar.sum_range_nat_mul_eq_zero_of_one_lt_norm`: the three cases above.

## References

* G. Dospinescu, A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands p-adique*, Ann. of Math. 186 (2017), proof of Proposition 7.6.
-/

public section

open Finset

namespace AddChar

variable {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] (ε : AddChar ℚ_[p] K)

/-- **`ε(z) - 1` is a unit for `‖z‖ > 1`** when `ε` is trivial on `ℤ_p` and `ε(p⁻¹) - 1` is a
unit: a natural multiple `b z` of `z` lies in `p⁻¹ + ℤ_p`, so `ε(p⁻¹) = ε(z)^b`. -/
theorem isUnit_sub_one_of_one_lt_norm (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεp : IsUnit (ε (p : ℚ_[p])⁻¹ - 1)) {z : ℚ_[p]} (hz : 1 < ‖z‖) : IsUnit (ε z - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
  -- Norms are powers of `p`, so `‖z‖ ≥ p` and `q = (p z)⁻¹` lies in `ℤ_p`.
  have hpz : (p : ℝ) ≤ ‖z‖ := by
    simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one z 0).not.1 (by simpa using hz)
  have hq : ‖((p : ℚ_[p]) * z)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by rwa [inv_mul_eq_div, one_le_div₀ hp])
  -- A natural number `b` close enough to `q` has `b z - p⁻¹ = (b - q) z ∈ ℤ_p`.
  obtain ⟨b, hb⟩ := PadicInt.denseRange_natCast.exists_dist_lt (Padic.lift _ hq)
    (inv_pos.2 (one_pos.trans hz))
  rw [dist_comm, dist_eq_norm, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast,
    PadicInt.coe_lift] at hb
  have hbz : ‖(b : ℚ_[p]) * z - (p : ℚ_[p])⁻¹‖ ≤ 1 := by
    have h : (b : ℚ_[p]) * z - (p : ℚ_[p])⁻¹ = ((b : ℚ_[p]) - ((p : ℚ_[p]) * z)⁻¹) * z := by
      field_simp
    rw [h, norm_mul]
    exact (mul_le_mul_of_nonneg_right hb.le (norm_nonneg z)).trans_eq
      (inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0))
  have h : ε (p : ℚ_[p])⁻¹ = ε z ^ b := by
    have h1 : ε ((b : ℚ_[p]) * z - (p : ℚ_[p])⁻¹) = 1 := by simpa using hε (Padic.lift _ hbz)
    rw [← map_nsmul_eq_pow, nsmul_eq_mul, ← sub_add_cancel ((b : ℚ_[p]) * z) (p : ℚ_[p])⁻¹,
      map_add_eq_mul, h1, one_mul]
  refine isUnit_of_mul_isUnit_right (x := ∑ i ∈ range b, ε z ^ i) ?_
  rwa [geom_sum_mul, ← h]

/-- **For `x ∈ ℤ_p`, the sum `∑_{i < p^n} ε(i x)` is the unit `p^n`.** -/
theorem isUnit_sum_range_of_norm_le_one [Algebra ℚ_[p] K] (hε : ∀ c : ℤ_[p], ε c = 1)
    {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) (n : ℕ) : IsUnit (∑ i ∈ range (p ^ n), ε ((i : ℚ_[p]) * x)) := by
  have h1 (i : ℕ) : ε ((i : ℚ_[p]) * x) = 1 := by
    simpa using hε ((i : ℤ_[p]) * Padic.lift x hx)
  have hp : IsUnit ((p : ℚ_[p]) ^ n) :=
    (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).pow n
  simpa [h1] using hp.map (algebraMap ℚ_[p] K)

/-- **For `‖x‖ > p^n`, the sum `∑_{i < p^n} ε(i x)` is a unit**, since its product with
`ε(x) - 1` is `ε(p^n x) - 1`. -/
theorem isUnit_sum_range_of_lt_norm (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεp : IsUnit (ε (p : ℚ_[p])⁻¹ - 1)) {x : ℚ_[p]} {n : ℕ} (hx : (p : ℝ) ^ n < ‖x‖) :
    IsUnit (∑ i ∈ range (p ^ n), ε ((i : ℚ_[p]) * x)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine isUnit_of_mul_isUnit_left (y := ε x - 1) ?_
  simp_rw [← nsmul_eq_mul, map_nsmul_eq_pow, geom_sum_mul, ← map_nsmul_eq_pow, nsmul_eq_mul]
  refine ε.isUnit_sub_one_of_one_lt_norm hε hεp ?_
  simpa [Padic.norm_p_pow, lt_inv_mul_iff₀ (pow_pos hp n)] using hx

/-- **For `1 < ‖x‖ ≤ p^n`, the sum `∑_{i < p^n} ε(i x)` vanishes**, since its product with the
unit `ε(x) - 1` is `ε(p^n x) - 1 = 0`. -/
theorem sum_range_nat_mul_eq_zero_of_one_lt_norm (hε : ∀ c : ℤ_[p], ε c = 1)
    (hεp : IsUnit (ε (p : ℚ_[p])⁻¹ - 1)) {x : ℚ_[p]} {n : ℕ} (hx₁ : 1 < ‖x‖)
    (hxn : ‖x‖ ≤ (p : ℝ) ^ n) : ∑ i ∈ range (p ^ n), ε ((i : ℚ_[p]) * x) = 0 := by
  have hy : ‖(p : ℚ_[p]) ^ (n : ℤ) * x‖ ≤ 1 := Padic.norm_p_zpow_mul_le_one_iff.2 (by simpa)
  rw [zpow_natCast] at hy
  have h := geom_sum_mul (ε x) (p ^ n)
  simp_rw [← map_nsmul_eq_pow, nsmul_eq_mul] at h
  rw [Nat.cast_pow, show ε ((p : ℚ_[p]) ^ n * x) = 1 from hε (Padic.lift _ hy), sub_self] at h
  exact ((ε.isUnit_sub_one_of_one_lt_norm hε hεp hx₁).mul_left_eq_zero).1 h

end AddChar
