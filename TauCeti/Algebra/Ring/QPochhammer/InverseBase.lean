/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Inverting the base of regular quotients of q-Pochhammer products

For units `a` and `q` of a commutative ring, `TauCeti.qPochhammerInt_inv` is the inverse-base
identity `(a⁻¹; q⁻¹)_j = (-a⁻¹) ^ j q⁻¹ ^ (j (j - 1) / 2) (a; q)_j` for every integer `j` in the
domain of `(a; q)_j`. For parameter lists the same factors appear once per entry, with
multiplicity, so the regular quotient `Q_j(A; B; q)` of `List.qPochhammerRatio` satisfies
`Q_j(A⁻¹; B⁻¹; q⁻¹) = c ^ j q ^ ((|B| - |A|) j (j - 1) / 2) Q_j(A; B; q)` with
`c = ∏_{b ∈ B} (-b) / ∏_{a ∈ A} (-a)`, at every admissible integer index. Term by term, this
rewrites the coefficients of a basic hypergeometric series in the base `q⁻¹` as coefficients in
the base `q`.

Inverting the parameters and the base does not change the domain: an index is admissible for
the inverted parameters exactly when it is admissible for the original ones.

Over a field, the terms of the q-binomial series and of Euler's series are rewritten the same way,
with the argument rescaled so that the scalar factor disappears. For `‖q‖ > 1` this turns these
series into series in the small base `q⁻¹`, whose sums are known.

## Main results

* `List.mem_qPochhammerRatioDomain_map_inv_iff`, `List.qPochhammerRatio_map_inv`: the domain and
  the inverse-base identity for regular quotients of parameter lists.
* `TauCeti.qPochhammer_inv_mul_pow_div_qPochhammer_inv`: for `a ≠ 0` and `q ≠ 0` in a field,
  `(a⁻¹; q⁻¹)_n (a z / q) ^ n / (q⁻¹; q⁻¹)_n = (a; q)_n z ^ n / (q; q)_n`.
* `TauCeti.neg_one_pow_mul_inv_pow_choose_two_mul_div_pow_div_qPochhammer_inv`: for `q ≠ 0` in a
  field, `(-1) ^ n q⁻¹ ^ (n (n - 1) / 2) (z / q) ^ n / (q⁻¹; q⁻¹)_n = z ^ n / (q; q)_n`.

## References

* George Gasper, *Lecture notes for an introductory minicourse on q-series* (1995),
  equation (1.3.10), and equations (2.1.8) and (3.1.13) for the regular quotient.
* G. Gasper, M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and
  its Applications 96, Cambridge University Press, 2004, Appendix I.
-/

public section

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
    have := qPochhammer_inv_mul_inv_zpow_mul c q (j := -n) (by omega)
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

namespace TauCeti

variable {K : Type*} [Field K]

/-- **Inverse-base identity for the terms of the q-binomial series.** For `a ≠ 0` and `q ≠ 0` in
a field, the `n`-th term of the q-binomial series in the base `q⁻¹`, with parameter `a⁻¹` and
argument `a z / q`, is the `n`-th term in the base `q`, with parameter `a` and argument `z`:
`(a⁻¹; q⁻¹)_n (a z / q) ^ n / (q⁻¹; q⁻¹)_n = (a; q)_n z ^ n / (q; q)_n`. -/
theorem qPochhammer_inv_mul_pow_div_qPochhammer_inv {a q : K} (ha : a ≠ 0) (hq : q ≠ 0) (z : K)
    (n : ℕ) :
    qPochhammer a⁻¹ q⁻¹ n * (a * z / q) ^ n / qPochhammer q⁻¹ q⁻¹ n =
      qPochhammer a q n * z ^ n / qPochhammer q q n := by
  have h₁ := qPochhammer_inv (Units.mk0 a ha) (Units.mk0 q hq) n
  have h₂ := qPochhammer_inv_self (Units.mk0 q hq) n
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0] at h₁ h₂
  rcases eq_or_ne (qPochhammer q q n) 0 with h | h
  · simp [h₂, h]
  have hexp : n * (n + 1) / 2 = n + n * (n - 1) / 2 := by
    simpa [mul_comm, add_comm] using Nat.triangle_succ n
  rw [h₁, h₂, hexp, pow_add]
  simp only [inv_pow, div_pow, mul_pow]
  field_simp

/-- **Inverse-base identity for the terms of Euler's series.** For `q ≠ 0` in a field, the `n`-th
term `(-1) ^ n q⁻¹ ^ (n (n - 1) / 2) (z / q) ^ n / (q⁻¹; q⁻¹)_n` of Euler's expansion of
`(z / q; q⁻¹)_∞` in the base `q⁻¹` is `z ^ n / (q; q)_n`. -/
theorem neg_one_pow_mul_inv_pow_choose_two_mul_div_pow_div_qPochhammer_inv {q : K} (hq : q ≠ 0)
    (z : K) (n : ℕ) :
    (-1) ^ n * q⁻¹ ^ n.choose 2 * (z / q) ^ n / qPochhammer q⁻¹ q⁻¹ n =
      z ^ n / qPochhammer q q n := by
  have h₂ := qPochhammer_inv_self (Units.mk0 q hq) n
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0] at h₂
  rcases eq_or_ne (qPochhammer q q n) 0 with h | h
  · simp [h₂, h]
  have hexp : n * (n + 1) / 2 = n + n.choose 2 := by
    rw [Nat.choose_two_right]
    simpa [mul_comm, add_comm] using Nat.triangle_succ n
  rw [h₂, hexp, pow_add]
  simp only [inv_pow, div_pow]
  field_simp

end TauCeti
