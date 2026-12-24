/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Quotient
import Mathlib.Tactic.LinearCombination

/-!
# Inverting the base of integer-indexed q-Pochhammer products

For units `a` and `q` of a commutative ring, every factor of `(a⁻¹; q⁻¹)_j` is a unit multiple of
the corresponding factor of `(a; q)_j`, since `1 - a⁻¹ q⁻ⁱ = -a⁻¹ q⁻ⁱ (1 - a qⁱ)`. Collecting the
unit multiples gives the inverse-base identity
`(a⁻¹; q⁻¹)_j = (-a⁻¹) ^ j q⁻¹ ^ (j (j - 1) / 2) (a; q)_j`
for every integer `j`, where at negative `j` both sides are inverses of finite products. The
finite case `j = n ≥ 0` is `TauCeti.qPochhammer_inv`.

For parameter lists the same factors appear once per entry, with multiplicity, so the regular
quotient `Q_j(A; B; q)` of `List.qPochhammerRatio` satisfies
`Q_j(A⁻¹; B⁻¹; q⁻¹) = c ^ j q ^ ((|B| - |A|) j (j - 1) / 2) Q_j(A; B; q)` with
`c = ∏_{b ∈ B} (-b) / ∏_{a ∈ A} (-a)`, at every admissible integer index. Term by term, this
rewrites the coefficients of a basic hypergeometric series in the base `q⁻¹` as coefficients in
the base `q`.

Inverting the parameters and the base does not change the domains: an index is admissible for
the inverted parameters exactly when it is admissible for the original ones.

## Main results

* `TauCeti.mem_qPochhammerIntDomain_inv_iff`: `(a⁻¹; q⁻¹)_j` is defined exactly when `(a; q)_j` is.
* `TauCeti.qPochhammerInt_inv`: the inverse-base identity for integer indices.
* `List.mem_qPochhammerRatioDomain_map_inv_iff`, `List.qPochhammerRatio_map_inv`: the domain and
  the inverse-base identity for regular quotients of parameter lists.

## References

* George Gasper, *Lecture notes for an introductory minicourse on q-series* (1995),
  equation (1.3.10), and equations (2.1.8) and (3.1.13) for the regular quotient.
* G. Gasper, M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and
  its Applications 96, Cambridge University Press, 2004, Appendix I.
-/

public section

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- Each factor of `(a⁻¹; q⁻¹)_j` is a unit multiple of the corresponding factor of `(a; q)_j`:
`1 - a⁻¹ q⁻ⁱ = -(a⁻¹ q⁻ⁱ) (1 - a qⁱ)`. -/
private theorem one_sub_inv_mul_inv_zpow (a q : Rˣ) (i : ℤ) :
    1 - (↑a⁻¹ : R) * ↑(q⁻¹ ^ i) = ↑(-(a⁻¹ * q⁻¹ ^ i)) * (1 - a * ↑(q ^ i)) := by
  have h : (↑a⁻¹ : R) * ↑(q⁻¹ ^ i) * (a * ↑(q ^ i)) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, Units.val_eq_one, mul_mul_mul_comm,
      inv_mul_cancel, inv_zpow', zpow_neg, inv_mul_cancel, one_mul]
  rw [Units.val_neg, Units.val_mul]
  linear_combination -h

/-- `(a⁻¹; q⁻¹)_j` is defined exactly when `(a; q)_j` is: inverting the parameter and the base
multiplies every factor `1 - a q ^ i` by a unit. -/
@[simp]
theorem mem_qPochhammerIntDomain_inv_iff {a q : Rˣ} {j : ℤ} :
    j ∈ qPochhammerIntDomain (↑a⁻¹ : R) q⁻¹ ↔ j ∈ qPochhammerIntDomain (a : R) q := by
  simp only [mem_qPochhammerIntDomain, one_sub_inv_mul_inv_zpow, Units.isUnit_units_mul]

/-- The exponent `n (n - 1) / 2` of the finite inversion formula, computed in `ℕ`, is the
exponent `j (j - 1) / 2` of the integer-index formula at `j = n`. -/
private theorem natCast_mul_sub_one_div_two (n : ℕ) :
    ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * (n - 1) / 2 := by
  rcases n with _ | n
  · simp
  · rw [Int.natCast_div, Nat.cast_mul, Nat.add_sub_cancel, Nat.cast_ofNat, Nat.cast_succ,
      add_sub_cancel_right]

/-- The exponent `j (j - 1) / 2` at `j = -n`, in terms of the exponent `n (n - 1) / 2` of the
finite inversion formula: `-n (-n - 1) / 2 = n * n - n (n - 1) / 2`. -/
private theorem neg_mul_neg_sub_one_div_two (n : ℕ) :
    -(n : ℤ) * (-(n : ℤ) - 1) / 2 = n * n - ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have hk : (n : ℤ) * (n - 1) / 2 * 2 = n * (n - 1) :=
    Int.ediv_mul_cancel (Int.even_mul_pred_self n).two_dvd
  rw [natCast_mul_sub_one_div_two]
  refine Int.ediv_eq_of_eq_mul_left two_ne_zero ?_
  linear_combination hk

/-- The finite inversion formula `TauCeti.qPochhammer_inv` with its factor written as a unit:
`(x⁻¹; q⁻¹)_n = (-x⁻¹) ^ n q⁻¹ ^ (n (n - 1) / 2) (x; q)_n`. -/
private theorem qPochhammer_inv_eq_val_mul (x q : Rˣ) (n : ℕ) :
    qPochhammer (↑x⁻¹ : R) ↑q⁻¹ n =
      ↑((-x⁻¹) ^ n * q⁻¹ ^ (n * (n - 1) / 2)) * qPochhammer (x : R) q n := by
  rw [qPochhammer_inv, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.val_neg, neg_pow (↑x⁻¹ : R) n]

/-- The inverse-base identity for the finite denominator: for units `a`, `q` and an index `j ≤ 0`,
the finite product `(a q ^ j; q)_{-j}`, whose inverse is `(a; q)_j`, satisfies
`(a⁻¹ q⁻¹ ^ j; q⁻¹)_{-j} (-a⁻¹) ^ j q⁻¹ ^ (j (j - 1) / 2) = (a q ^ j; q)_{-j}`. -/
private theorem qPochhammer_inv_mul_zpow_inv (a q : Rˣ) {j : ℤ} (hj : j ≤ 0) :
    qPochhammer ((↑a⁻¹ : R) * ↑(q⁻¹ ^ j)) ↑q⁻¹ (-j).toNat *
        ↑((-a⁻¹) ^ j * q⁻¹ ^ (j * (j - 1) / 2)) =
      qPochhammer ((a : R) * ↑(q ^ j)) q (-j).toNat := by
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hj
  rw [neg_neg, Int.toNat_natCast]
  -- The shifted parameter `a⁻¹ q⁻¹ ^ (-n)` is the inverse of `a q ^ (-n)`.
  have hx : (↑a⁻¹ : R) * ↑(q⁻¹ ^ (-(n : ℤ))) = ↑(a * q ^ (-(n : ℤ)))⁻¹ := by
    rw [← Units.val_mul, mul_inv, inv_zpow', zpow_neg]
  have hx' : (a : R) * ↑(q ^ (-(n : ℤ))) = ↑(a * q ^ (-(n : ℤ))) := (Units.val_mul _ _).symm
  rw [hx, hx', qPochhammer_inv_eq_val_mul, mul_assoc, mul_comm, mul_assoc, ← Units.val_mul]
  -- The two unit factors cancel.
  convert mul_one _ using 2
  have hb : -(a * q ^ (-(n : ℤ)))⁻¹ = -a⁻¹ * q ^ (n : ℤ) := by
    rw [mul_inv, zpow_neg, inv_inv, neg_mul]
  rw [Units.val_eq_one, neg_mul_neg_sub_one_div_two, hb]
  -- In exponent form, the second unit factor is the inverse of the first.
  simp only [← zpow_natCast, mul_zpow, ← zpow_mul, zpow_sub, zpow_neg, inv_zpow', inv_inv]
  rw [mul_eq_one_iff_eq_inv]
  simp only [mul_inv, inv_inv]
  ac_rfl

/-- **Inverse-base identity for integer indices.** For units `a`, `q` and every integer `j` in the
domain, `(a⁻¹; q⁻¹)_j = (-a⁻¹) ^ j q⁻¹ ^ (j (j - 1) / 2) (a; q)_j`; equivalently
`(a; q)_j = (-a) ^ j q ^ (j (j - 1) / 2) (a⁻¹; q⁻¹)_j`. For `j = n ≥ 0` this is
`TauCeti.qPochhammer_inv`. -/
theorem qPochhammerInt_inv (a q : Rˣ) {j : ℤ} (hj : j ∈ qPochhammerIntDomain (a : R) q) :
    qPochhammerInt (↑a⁻¹ : R) q⁻¹ j (mem_qPochhammerIntDomain_inv_iff.mpr hj) =
      ↑((-a⁻¹) ^ j * q⁻¹ ^ (j * (j - 1) / 2)) * qPochhammerInt (a : R) q j hj := by
  rcases le_or_gt 0 j with hj₀ | hj₀
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj₀
    rw [qPochhammerInt_natCast, qPochhammerInt_natCast, qPochhammer_inv_eq_val_mul,
      ← natCast_mul_sub_one_div_two, zpow_natCast, zpow_natCast]
  · -- Both sides are left inverses of the unit `(a⁻¹ q⁻¹ ^ j; q⁻¹)_{-j}`.
    have hj' := mem_qPochhammerIntDomain_inv_iff.mpr hj
    refine (mem_qPochhammerIntDomain_iff_isUnit.mp hj').mul_left_inj.mp ?_
    linear_combination qPochhammerInt_mul_qPochhammer_of_nonpos hj₀.le hj' -
      qPochhammerInt (a : R) q j hj * qPochhammer_inv_mul_zpow_inv a q hj₀.le -
      qPochhammerInt_mul_qPochhammer_of_nonpos hj₀.le hj

end TauCeti

namespace List

open TauCeti

variable {R : Type*} [CommRing R]

/-- The unit by which inverting a single parameter `c` and the base `q` multiplies the product
`(c; q)_j`. -/
private def invFactor (q : Rˣ) (j : ℤ) (c : Rˣ) : Rˣ :=
  (-c⁻¹) ^ j * q⁻¹ ^ (j * (j - 1) / 2)

/-- At a natural index, inverting the parameters and the base multiplies a product of finite
q-Pochhammer products by the product of the single-parameter factors. -/
private theorem prod_map_qPochhammer_inv (C : List Rˣ) (q : Rˣ) (n : ℕ) :
    ((C.map fun c ↦ ((c⁻¹ : Rˣ) : R)).map fun c ↦ qPochhammer c q⁻¹.val n).prod =
      ↑(C.map (invFactor q n)).prod *
        ((C.map Units.val).map fun c ↦ qPochhammer c q.val n).prod := by
  have h (c : Rˣ) :
      qPochhammer ((c⁻¹ : Rˣ) : R) q⁻¹.val n = ↑(invFactor q n c) * qPochhammer ↑c q.val n := by
    simpa [invFactor] using qPochhammerInt_inv c q (natCast_mem_qPochhammerIntDomain (c : R) q n)
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [map_cons, prod_cons, ih, h, Units.val_mul]
    ring

/-- At a negative index `-n`, inverting the parameters and the base divides a product of the
shifted finite products `(c q⁻ⁿ; q)_n` by the product of the single-parameter factors. -/
private theorem prod_map_qPochhammer_inv_shift (C : List Rˣ) (q : Rˣ) (n : ℕ) :
    ((C.map fun c ↦ ((c⁻¹ : Rˣ) : R)).map
        fun c ↦ qPochhammer (c * (q⁻¹ ^ (-(n : ℤ))).val) q⁻¹.val n).prod =
      ((C.map Units.val).map fun c ↦ qPochhammer (c * (q ^ (-(n : ℤ))).val) q.val n).prod *
        ↑(C.map (invFactor q (-n))).prod⁻¹ := by
  have h (c : Rˣ) : qPochhammer (((c⁻¹ : Rˣ) : R) * (q⁻¹ ^ (-(n : ℤ))).val) q⁻¹.val n =
      qPochhammer (↑c * (q ^ (-(n : ℤ))).val) q.val n * ↑(invFactor q (-n) c)⁻¹ := by
    have := qPochhammer_inv_mul_zpow_inv c q (j := -n) (by omega)
    rw [neg_neg, Int.toNat_natCast] at this
    rw [← this, mul_assoc, invFactor, Units.mul_inv, mul_one]
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [map_cons, prod_cons, ih, h, mul_inv, Units.val_mul]
    ring

/-- The product of the single-parameter factors in closed form. -/
private theorem prod_map_invFactor (C : List Rˣ) (q : Rˣ) (j : ℤ) :
    (C.map (invFactor q j)).prod =
      ((C.map fun c ↦ -c).prod ^ j)⁻¹ * q ^ (-(C.length * (j * (j - 1) / 2))) := by
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [map_cons, prod_cons, length_cons, ih, invFactor, Nat.cast_succ, add_one_mul,
      neg_add, zpow_add, zpow_neg, mul_zpow, mul_inv, neg_inv, inv_zpow]
    ac_rfl

/-- The regular quotient for the inverted parameter lists and base is defined at exactly the
indices at which the original regular quotient is defined. -/
@[simp]
theorem mem_qPochhammerRatioDomain_map_inv_iff {A B : List Rˣ} {q : Rˣ} {j : ℤ} :
    j ∈ (A.map fun a ↦ ((a⁻¹ : Rˣ) : R)).qPochhammerRatioDomain
        (B.map fun b ↦ ((b⁻¹ : Rˣ) : R)) q⁻¹ ↔
      j ∈ (A.map Units.val).qPochhammerRatioDomain (B.map Units.val) q := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [natCast_mem_qPochhammerRatioDomain_iff, natCast_mem_qPochhammerRatioDomain_iff,
      prod_map_qPochhammer_inv, Units.isUnit_units_mul]
  · rw [neg_natCast_mem_qPochhammerRatioDomain_iff, neg_natCast_mem_qPochhammerRatioDomain_iff,
      prod_map_qPochhammer_inv_shift, Units.isUnit_mul_units]

/-- **Inverse-base identity for regular quotients.** For lists `A`, `B` of units, a unit `q` and an
admissible integer index `j`, inverting every parameter and the base multiplies the regular
quotient by `(∏_{b ∈ B} (-b) / ∏_{a ∈ A} (-a)) ^ j q ^ ((|B| - |A|) j (j - 1) / 2)`:
`Q_j(A⁻¹; B⁻¹; q⁻¹) = (∏ (-B) / ∏ (-A)) ^ j q ^ ((|B| - |A|) j (j - 1) / 2) Q_j(A; B; q)`.
Parameters are counted with multiplicity. -/
theorem qPochhammerRatio_map_inv {A B : List Rˣ} {q : Rˣ} {j : ℤ}
    (h : j ∈ (A.map Units.val).qPochhammerRatioDomain (B.map Units.val) q) :
    (A.map fun a ↦ ((a⁻¹ : Rˣ) : R)).qPochhammerRatio (B.map fun b ↦ ((b⁻¹ : Rˣ) : R)) q⁻¹ j
        (mem_qPochhammerRatioDomain_map_inv_iff.mpr h) =
      ↑(((B.map fun b ↦ -b).prod / (A.map fun a ↦ -a).prod) ^ j *
          q ^ (((B.length : ℤ) - A.length) * (j * (j - 1) / 2))) *
        (A.map Units.val).qPochhammerRatio (B.map Units.val) q j h := by
  -- The scalar factor is the quotient of the factors contributed by `A` and by `B`.
  have hfactor : ((B.map fun b ↦ -b).prod / (A.map fun a ↦ -a).prod) ^ j *
      q ^ (((B.length : ℤ) - A.length) * (j * (j - 1) / 2)) =
      (A.map (invFactor q j)).prod * (B.map (invFactor q j)).prod⁻¹ := by
    rw [prod_map_invFactor, prod_map_invFactor, mul_inv, inv_inv, mul_mul_mul_comm, div_zpow,
      div_eq_mul_inv, mul_comm (_ ^ j)⁻¹]
    congr 1
    rw [← zpow_neg, ← zpow_add]
    congr 1
    ring
  rw [hfactor]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · rw [qPochhammerRatio_natCast, qPochhammerRatio_natCast, prod_map_qPochhammer_inv,
      prod_map_qPochhammer_inv, Ring.mul_inverse_rev, Ring.inverse_unit, Units.val_mul]
    ring
  · rw [qPochhammerRatio_neg_natCast, qPochhammerRatio_neg_natCast,
      prod_map_qPochhammer_inv_shift, prod_map_qPochhammer_inv_shift, Ring.mul_inverse_rev,
      Ring.inverse_unit, inv_inv, Units.val_mul]
    ring

end List
