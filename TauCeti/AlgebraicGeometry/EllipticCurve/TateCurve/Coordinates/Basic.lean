/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Field.Basic
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Evaluation
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# The coordinate series for Tate uniformisation

For a unit `q` of norm less than one in a complete normed field, the
classical Tate coordinates are

`X(u) = ∑_{n ∈ ℤ} qⁿu / (1 - qⁿu)² - 2 s₁(q)`,
`Y(u) = ∑_{n ∈ ℤ} (qⁿu)² / (1 - qⁿu)³ + s₁(q)`.

This file proves convergence of both bilateral series and of the one-sided series into which
they split, their invariance under `u ↦ qu`,
and the inversion laws `X(u⁻¹) = X(u)` and `Y(u⁻¹) = -Y(u) - X(u)`. These are the
analytic coordinates used to construct the map from the multiplicative group modulo `q^ℤ`
to the Tate curve over a non-archimedean field. The Weierstrass equation and the homomorphism
property are not proved here.

The coordinates are intended for `u ∉ q^ℤ`. The definitions are total: at an element of
`q^ℤ`, the summand with zero denominator is zero by the field's inverse convention. Such
values do not represent the point at infinity and are not asserted to lie on the curve.
Convergence and the reindexing identities hold even with this convention.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, V.3.
* J. Tate, *A review of non-Archimedean elliptic functions* (1995).
-/

public section

open Filter Topology

namespace TauCeti

section Field

variable {K : Type*} [Field K]

private def xTerm (x : K) : K := x / (1 - x) ^ 2
private def yTerm (x : K) : K := x ^ 2 / (1 - x) ^ 3

private theorem xTerm_zpow_neg (q u : Kˣ) (n : ℤ) :
    xTerm ((q : K) ^ (-n) * (u : K)) = xTerm ((q : K) ^ n * (u : K)⁻¹) := by
  rw [zpow_neg]
  simpa only [xTerm, mul_inv, inv_inv] using
    inv_div_one_sub_inv_sq ((q : K) ^ n * (u : K)⁻¹)

private theorem yTerm_zpow_neg (q u : Kˣ) (n : ℤ) :
    yTerm ((q : K) ^ (-n) * (u : K)) =
      -yTerm ((q : K) ^ n * (u : K)⁻¹) - xTerm ((q : K) ^ n * (u : K)⁻¹) := by
  rw [zpow_neg]
  simpa only [yTerm, xTerm, mul_inv, inv_inv] using
    inv_sq_div_one_sub_inv_cube_eq_neg_sub ((q : K) ^ n * (u : K)⁻¹)

end Field

variable {K : Type*} [NormedField K]

/-- The first Tate coordinate series, for a multiplicative parameter `u`.
It gives a uniformisation coordinate when `‖q‖ < 1` and `u ∉ q^ℤ`; at a pole its
zero-denominator summand is totalised to zero. -/
noncomputable def tateUniformizationX (q u : Kˣ) : K :=
  (∑' n : ℤ, (q : K) ^ n * (u : K) / (1 - (q : K) ^ n * (u : K)) ^ 2) -
    2 * divisorSumAt 1 (q : K)

/-- The second Tate coordinate series. The same convergence and pole conventions as
`tateUniformizationX` apply. -/
noncomputable def tateUniformizationY (q u : Kˣ) : K :=
  (∑' n : ℤ, ((q : K) ^ n * (u : K)) ^ 2 / (1 - (q : K) ^ n * (u : K)) ^ 3) +
    divisorSumAt 1 (q : K)

/-- The series formula for the first Tate coordinate. -/
theorem tateUniformizationX_def (q u : Kˣ) :
    tateUniformizationX q u =
      (∑' n : ℤ, (q : K) ^ n * (u : K) / (1 - (q : K) ^ n * (u : K)) ^ 2) -
        2 * divisorSumAt 1 (q : K) := (rfl)

/-- The series formula for the second Tate coordinate. -/
theorem tateUniformizationY_def (q u : Kˣ) :
    tateUniformizationY q u =
      (∑' n : ℤ, ((q : K) ^ n * (u : K)) ^ 2 / (1 - (q : K) ^ n * (u : K)) ^ 3) +
        divisorSumAt 1 (q : K) := (rfl)

/-- The first Tate coordinate is constant on the multiplicative cosets of `q^ℤ`. -/
@[simp]
theorem tateUniformizationX_zpow_mul (q u : Kˣ) (k : ℤ) :
    tateUniformizationX q (q ^ k * u) = tateUniformizationX q u := by
  rw [tateUniformizationX_def, tateUniformizationX_def]
  congr 1
  have h := (Equiv.addRight k).tsum_eq
    (fun n : ℤ ↦ (q : K) ^ n * (u : K) / (1 - (q : K) ^ n * (u : K)) ^ 2)
  simpa [zpow_add₀ q.ne_zero, mul_assoc] using h

/-- The second Tate coordinate is constant on the multiplicative cosets of `q^ℤ`. -/
@[simp]
theorem tateUniformizationY_zpow_mul (q u : Kˣ) (k : ℤ) :
    tateUniformizationY q (q ^ k * u) = tateUniformizationY q u := by
  rw [tateUniformizationY_def, tateUniformizationY_def]
  congr 1
  have h := (Equiv.addRight k).tsum_eq
    (fun n : ℤ ↦ ((q : K) ^ n * (u : K)) ^ 2 / (1 - (q : K) ^ n * (u : K)) ^ 3)
  simpa [zpow_add₀ q.ne_zero, mul_assoc] using h

/-- At `q = 1` the first Tate coordinate is `0`, by the conventions on divergent sums and at
poles. -/
@[simp]
theorem tateUniformizationX_one_left (u : Kˣ) : tateUniformizationX 1 u = 0 := by
  simp [tateUniformizationX_def, tsum_const]

/-- At `q = 1` the second Tate coordinate is `0`, by the conventions on divergent sums and at
poles. -/
@[simp]
theorem tateUniformizationY_one_left (u : Kˣ) : tateUniformizationY 1 u = 0 := by
  simp [tateUniformizationY_def, tsum_const]

/-- Multiplication of the parameter by `q` leaves the first Tate coordinate unchanged. -/
@[simp]
theorem tateUniformizationX_self_mul (q u : Kˣ) :
    tateUniformizationX q (q * u) = tateUniformizationX q u := by
  simpa using tateUniformizationX_zpow_mul q u 1

/-- Multiplication of the parameter by `q` leaves the second Tate coordinate unchanged. -/
@[simp]
theorem tateUniformizationY_self_mul (q u : Kˣ) :
    tateUniformizationY q (q * u) = tateUniformizationY q u := by
  simpa using tateUniformizationY_zpow_mul q u 1

/-- Multiplication of the parameter by a natural power of `q` leaves the first Tate
coordinate unchanged. -/
@[simp]
theorem tateUniformizationX_pow_mul (q u : Kˣ) (n : ℕ) :
    tateUniformizationX q (q ^ n * u) = tateUniformizationX q u := by
  simpa only [zpow_natCast] using tateUniformizationX_zpow_mul q u n

/-- Multiplication of the parameter by a natural power of `q` leaves the second Tate
coordinate unchanged. -/
@[simp]
theorem tateUniformizationY_pow_mul (q u : Kˣ) (n : ℕ) :
    tateUniformizationY q (q ^ n * u) = tateUniformizationY q u := by
  simpa only [zpow_natCast] using tateUniformizationY_zpow_mul q u n

/-- Multiplication of the parameter by `q⁻¹` leaves the first Tate coordinate unchanged. -/
@[simp]
theorem tateUniformizationX_inv_mul (q u : Kˣ) :
    tateUniformizationX q (q⁻¹ * u) = tateUniformizationX q u := by
  simpa only [zpow_neg_one] using tateUniformizationX_zpow_mul q u (-1)

/-- Multiplication of the parameter by `q⁻¹` leaves the second Tate coordinate unchanged. -/
@[simp]
theorem tateUniformizationY_inv_mul (q u : Kˣ) :
    tateUniformizationY q (q⁻¹ * u) = tateUniformizationY q u := by
  simpa only [zpow_neg_one] using tateUniformizationY_zpow_mul q u (-1)

/-- Inverting the multiplicative parameter leaves the first Tate coordinate unchanged. -/
@[simp]
theorem tateUniformizationX_inv (q u : Kˣ) :
    tateUniformizationX q u⁻¹ = tateUniformizationX q u := by
  rw [tateUniformizationX_def, tateUniformizationX_def]
  congr 1
  have h := (Equiv.neg ℤ).tsum_eq
    (fun n : ℤ ↦ xTerm ((q : K) ^ n * (u : K)))
  simp only [Equiv.neg_apply] at h
  simp_rw [xTerm_zpow_neg] at h
  simpa only [xTerm, Units.val_inv_eq_inv_val] using h

variable [CompleteSpace K]

private theorem summable_xTerm_nat (q : K) (hq : ‖q‖ < 1) (u : K) :
    Summable (fun n : ℕ ↦ xTerm (q ^ n * u)) := by
  have hp : Tendsto (fun n : ℕ ↦ q ^ n * u) cofinite (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const u
  have hs : Summable (fun n : ℕ ↦ ‖q ^ n * u‖) := by
    simpa only [norm_mul] using
      (_root_.summable_norm_geometric_of_norm_lt_one hq).mul_right ‖u‖
  have hi : Tendsto (fun n : ℕ ↦ ((1 - q ^ n * u) ^ 2)⁻¹) cofinite (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : K))).sub hp).pow 2 |>.inv₀ (by simp)
  simpa only [xTerm, div_eq_mul_inv] using hs.mul_tendsto_const hi

private theorem summable_yTerm_nat (q : K) (hq : ‖q‖ < 1) (u : K) :
    Summable (fun n : ℕ ↦ yTerm (q ^ n * u)) := by
  have hp : Tendsto (fun n : ℕ ↦ q ^ n * u) cofinite (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const u
  have hs : Summable (fun n : ℕ ↦ ‖q ^ n * u‖) := by
    simpa only [norm_mul] using
      (_root_.summable_norm_geometric_of_norm_lt_one hq).mul_right ‖u‖
  have hi : Tendsto (fun n : ℕ ↦ q ^ n * u / (1 - q ^ n * u) ^ 3) cofinite (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using
      hp.div (((tendsto_const_nhds (x := (1 : K))).sub hp).pow 3) (by simp)
  simpa only [yTerm, pow_two, div_eq_mul_inv, mul_assoc] using hs.mul_tendsto_const hi

/-- The bilateral series defining the first Tate coordinate converges for every unit `u`
when `‖q‖ < 1`. -/
theorem summable_tateUniformizationX (q : Kˣ) (hq : ‖(q : K)‖ < 1) (u : Kˣ) :
    Summable (fun n : ℤ ↦ (q : K) ^ n * (u : K) / (1 - (q : K) ^ n * (u : K)) ^ 2) := by
  suffices h : Summable (fun n : ℤ ↦ xTerm ((q : K) ^ n * (u : K))) by
    simpa only [xTerm] using h
  apply Summable.of_nat_of_neg
  · simpa only [zpow_natCast] using summable_xTerm_nat (q : K) hq (u : K)
  · simpa only [xTerm_zpow_neg, zpow_natCast] using
      summable_xTerm_nat (q : K) hq (u : K)⁻¹

/-- The bilateral series defining the second Tate coordinate converges for every unit `u`
when `‖q‖ < 1`. -/
theorem summable_tateUniformizationY (q : Kˣ) (hq : ‖(q : K)‖ < 1) (u : Kˣ) :
    Summable (fun n : ℤ ↦ ((q : K) ^ n * (u : K)) ^ 2 /
      (1 - (q : K) ^ n * (u : K)) ^ 3) := by
  suffices h : Summable (fun n : ℤ ↦ yTerm ((q : K) ^ n * (u : K))) by
    simpa only [yTerm] using h
  apply Summable.of_nat_of_neg
  · simpa only [zpow_natCast] using summable_yTerm_nat (q : K) hq (u : K)
  · simpa only [yTerm_zpow_neg, zpow_natCast] using
      (summable_yTerm_nat (q : K) hq (u : K)⁻¹).neg.sub
        (summable_xTerm_nat (q : K) hq (u : K)⁻¹)

/-- The one-sided series `∑_{n ≥ 1} qⁿw / (1 - qⁿw)²` of `tateUniformizationX_eq_tsum_nat`
converges for every `w` when `‖q‖ < 1`; there `w` is `u` or `u⁻¹`. -/
theorem summable_tateUniformizationX_nat (q : K) (hq : ‖q‖ < 1) (w : K) :
    Summable fun n : ℕ ↦ q ^ (n + 1) * w / (1 - q ^ (n + 1) * w) ^ 2 :=
  (summable_nat_add_iff 1).mpr (summable_xTerm_nat q hq w)

/-- The one-sided series `∑_{n ≥ 1} (qⁿw)² / (1 - qⁿw)³` of `tateUniformizationY_eq_tsum_nat`
converges for every `w` when `‖q‖ < 1`; there `w` is `u`. -/
theorem summable_tateUniformizationY_nat (q : K) (hq : ‖q‖ < 1) (w : K) :
    Summable fun n : ℕ ↦ (q ^ (n + 1) * w) ^ 2 / (1 - q ^ (n + 1) * w) ^ 3 :=
  (summable_nat_add_iff 1).mpr (summable_yTerm_nat q hq w)

/-- The one-sided series `∑_{n ≥ 1} -qⁿw / (1 - qⁿw)³` of `tateUniformizationY_eq_tsum_nat`,
which collects the terms of negative index, converges for every `w` when `‖q‖ < 1`; there `w` is
`u⁻¹`. -/
theorem summable_tateUniformizationY_nat_neg (q : K) (hq : ‖q‖ < 1) (w : K) :
    Summable fun n : ℕ ↦ -(q ^ (n + 1) * w) / (1 - q ^ (n + 1) * w) ^ 3 :=
  ((summable_tateUniformizationY_nat q hq w).neg.sub
    (summable_tateUniformizationX_nat q hq w)).congr fun _ ↦
      ((inv_sq_div_one_sub_inv_cube _).symm.trans (inv_sq_div_one_sub_inv_cube_eq_neg_sub _)).symm

/-- The first Tate coordinate as its central term plus two one-sided series:
`X(u) = u / (1 - u)² + ∑_{n ≥ 1} qⁿu / (1 - qⁿu)² + ∑_{n ≥ 1} qⁿu⁻¹ / (1 - qⁿu⁻¹)² - 2 s₁(q)`. -/
theorem tateUniformizationX_eq_tsum_nat (q : Kˣ) (hq : ‖(q : K)‖ < 1) (u : Kˣ) :
    tateUniformizationX q u =
      (u : K) / (1 - u) ^ 2 +
        ∑' n : ℕ, (q : K) ^ (n + 1) * u / (1 - (q : K) ^ (n + 1) * u) ^ 2 +
        ∑' n : ℕ, (q : K) ^ (n + 1) * (u : K)⁻¹ / (1 - (q : K) ^ (n + 1) * (u : K)⁻¹) ^ 2 -
        2 * divisorSumAt 1 (q : K) := by
  have e (n : ℤ) : (q : K) ^ (-n) * u / (1 - (q : K) ^ (-n) * u) ^ 2 =
      (q : K) ^ n * (u : K)⁻¹ / (1 - (q : K) ^ n * (u : K)⁻¹) ^ 2 := by
    simpa only [xTerm] using xTerm_zpow_neg q u n
  rw [tateUniformizationX_def, tsum_int_eq_zero_add_tsum_pnat (summable_tateUniformizationX q hq u),
    tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ ↦ (q : K) ^ (n : ℤ) * u / (1 - (q : K) ^ (n : ℤ) * u) ^ 2),
    tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ ↦ (q : K) ^ (-(n : ℤ)) * u / (1 - (q : K) ^ (-(n : ℤ)) * u) ^ 2)]
  simp only [e, zpow_natCast, zpow_zero, one_mul]

/-- The second Tate coordinate as its central term plus two one-sided series:
`Y(u) = u² / (1 - u)³ + ∑_{n ≥ 1} (qⁿu)² / (1 - qⁿu)³ - ∑_{n ≥ 1} qⁿu⁻¹ / (1 - qⁿu⁻¹)³ + s₁(q)`. -/
theorem tateUniformizationY_eq_tsum_nat (q : Kˣ) (hq : ‖(q : K)‖ < 1) (u : Kˣ) :
    tateUniformizationY q u =
      (u : K) ^ 2 / (1 - u) ^ 3 +
        ∑' n : ℕ, ((q : K) ^ (n + 1) * u) ^ 2 / (1 - (q : K) ^ (n + 1) * u) ^ 3 +
        ∑' n : ℕ, -((q : K) ^ (n + 1) * (u : K)⁻¹) / (1 - (q : K) ^ (n + 1) * (u : K)⁻¹) ^ 3 +
        divisorSumAt 1 (q : K) := by
  have e (n : ℤ) : ((q : K) ^ (-n) * u) ^ 2 / (1 - (q : K) ^ (-n) * u) ^ 3 =
      -((q : K) ^ n * (u : K)⁻¹) / (1 - (q : K) ^ n * (u : K)⁻¹) ^ 3 := by
    rw [← inv_sq_div_one_sub_inv_cube, zpow_neg, mul_inv, inv_inv]
  rw [tateUniformizationY_def, tsum_int_eq_zero_add_tsum_pnat (summable_tateUniformizationY q hq u),
    tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ ↦ ((q : K) ^ (n : ℤ) * u) ^ 2 / (1 - (q : K) ^ (n : ℤ) * u) ^ 3),
    tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ ↦ ((q : K) ^ (-(n : ℤ)) * u) ^ 2 / (1 - (q : K) ^ (-(n : ℤ)) * u) ^ 3)]
  simp only [e, zpow_natCast, zpow_zero, one_mul]

/-- The first Tate coordinate series vanishes at the pole `u = 1`, where its central term
`u / (1 - u)²` is `0` by the convention on division by zero. -/
@[simp]
theorem tateUniformizationX_one (q : Kˣ) (hq : ‖(q : K)‖ < 1) : tateUniformizationX q 1 = 0 := by
  simp [tateUniformizationX_eq_tsum_nat q hq, divisorSumAt_one_eq_tsum hq, two_mul]

/-- The second Tate coordinate series vanishes at the pole `u = 1`, where its central term
`u² / (1 - u)³` is `0` by the convention on division by zero. -/
@[simp]
theorem tateUniformizationY_one (q : Kˣ) (hq : ‖(q : K)‖ < 1) : tateUniformizationY q 1 = 0 := by
  -- at `u = 1` the terms of index `c` in the three series cancel
  have h (c : ℕ) : ((q : K) ^ (c + 1) * 1) ^ 2 / (1 - (q : K) ^ (c + 1) * 1) ^ 3 +
      -((q : K) ^ (c + 1) * 1) / (1 - (q : K) ^ (c + 1) * 1) ^ 3 +
        (q : K) ^ (c + 1) * 1 / (1 - (q : K) ^ (c + 1) * 1) ^ 2 = 0 := by
    have h₁ : (1 : K) - (q : K) ^ (c + 1) ≠ 0 := one_sub_pow_ne_zero hq c.succ_ne_zero
    field_simp
    ring
  have hs := (((summable_tateUniformizationY_nat (q : K) hq 1).hasSum.add
    (summable_tateUniformizationY_nat_neg (q : K) hq 1).hasSum).add
      (summable_tateUniformizationX_nat (q : K) hq 1).hasSum).unique (hasSum_zero.congr_fun h)
  simpa [tateUniformizationY_eq_tsum_nat q hq, divisorSumAt_one_eq_tsum hq] using hs

/-- Inversion gives the negation formula of the Tate equation `y² + xy = x³ + a₄x + a₆`:
`Y(u⁻¹) = -Y(u) - X(u)`. -/
@[simp]
theorem tateUniformizationY_inv (q : Kˣ) (hq : ‖(q : K)‖ < 1) (u : Kˣ) :
    tateUniformizationY q u⁻¹ = -tateUniformizationY q u - tateUniformizationX q u := by
  have hx := summable_tateUniformizationX q hq u
  have hy := summable_tateUniformizationY q hq u
  have h := (Equiv.neg ℤ).tsum_eq
    (fun n : ℤ ↦ yTerm ((q : K) ^ n * (u⁻¹ : Kˣ)))
  simp only [Equiv.neg_apply] at h
  simp_rw [yTerm_zpow_neg, Units.val_inv_eq_inv_val, inv_inv] at h
  have hys : Summable (fun n : ℤ ↦ -yTerm ((q : K) ^ n * (u : K))) := by
    simpa only [yTerm] using hy.neg
  have hxs : Summable (fun n : ℤ ↦ xTerm ((q : K) ^ n * (u : K))) := by
    simpa only [xTerm] using hx
  rw [hys.tsum_sub hxs, tsum_neg] at h
  simp only [tateUniformizationY_def, tateUniformizationX_def, yTerm, xTerm,
    Units.val_inv_eq_inv_val] at h ⊢
  rw [← h]
  ring

end TauCeti
