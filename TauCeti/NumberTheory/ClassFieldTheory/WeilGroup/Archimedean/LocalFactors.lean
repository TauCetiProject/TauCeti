/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.RepresentationRing

/-!
# Dimension, determinant, Γ- and ε-factors on the real Weil representation ring

This file defines the invariants of the real Weil representation ring `K∞`
(`TauCeti.ClassFieldTheory.RealWeilRepRing`) that are attached to the archimedean Langlands
parameter of an algebraic automorphic representation, and from which the archimedean factors of
its `L`-functions are made:

* the dimension, with `dim 1 = dim e = 1` and `dim I_w = 2`, a ring homomorphism to `ℤ`;
* the determinant, with `det 1 = 1`, `det e = e` and `det I_w = e ^ (|w| + 1)`, sending sums to
  products; its values are the one-dimensional classes `1` and `e`;
* the Γ-factor `Γ(s, -)`, extended multiplicatively along sums from `Γ(s, 1) = Γ_ℝ(s)`,
  `Γ(s, e) = Γ_ℝ(s + 1)` and `Γ(s, I_w) = Γ_ℂ(s + |w| / 2)`, with `Γ_ℝ` and `Γ_ℂ` Mathlib's
  `Complex.Gammaℝ` and `Complex.Gammaℂ` (the latter including the factor `2`);
* the ε-factor, extended multiplicatively along sums from `ε(1) = 1`, `ε(e) = i` and
  `ε(I_w) = i ^ (|w| + 1)`.

The determinant and the ε-factor are additive characters of `K∞`. The Γ-factor of a virtual
representation is a product of integer powers of Gamma values; it sends sums to products away
from the poles `s ∈ -½ℕ` of the Gamma factors (`gammaFactor_add`), and everywhere on genuine
representations (`gammaFactor_add_of_mem_effectiveCone`). The values on `I₀ = 1 + e` are
consistent with the formulas for `I_w` at `w = 0`: `Γ(s, 1 + e) = Γ_ℝ(s) Γ_ℝ(s + 1) = Γ_ℂ(s)` is
the duplication formula `Complex.Gammaℝ_mul_Gammaℝ_add_one`, and `ε(1 + e) = i`.

## Main definitions

* `TauCeti.ClassFieldTheory.RealWeilRepRing.dim`: the dimension `K∞ →+* ℤ`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.det`: the determinant, an additive character of
  `K∞` with values in `K∞`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.gammaFactor`: the Γ-factor `Γ(s, x)`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.epsilonFactor`: the ε-factor, an additive character
  of `K∞` with values in `ℂ`.

## Main results

* `TauCeti.ClassFieldTheory.RealWeilRepRing.det_eq_one_or_eq_sign`: every determinant is `1` or
  `e`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.gammaFactor_ind`: `Γ(s, I_w) = Γ_ℂ(s + |w| / 2)` for
  every integer `w`, including `w = 0`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.gammaFactor_add`: `Γ(s, x + y) = Γ(s, x) Γ(s, y)`
  for `s` off the poles.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.epsilonFactor_sq_eq_one_iff`: `ε(x)` is `±1` exactly
  when `det x = 1`; otherwise it is `±i`.

## References

* G. Chenevier, O. Taïbi, *Discrete series multiplicities for classical groups over `ℤ` and
  level 1 algebraic cusp forms*, Publ. Math. IHÉS 131 (2020), §2.1.
-/

public noncomputable section

open LaurentPolynomial Complex Module

namespace TauCeti.ClassFieldTheory.RealWeilRepRing

/-! ### Dimension -/

/-- The dimension of a virtual representation, the value of its character at the identity:
`dim 1 = dim e = 1` and `dim I_w = 2`. It is additive on sums and multiplicative on products. -/
def dim : RealWeilRepRing →+* ℤ :=
  (eval₂ (RingHom.id ℤ) 1).comp ((RingHom.fst ℤ[T;T⁻¹] ℤ).comp character)

/-- The dimension is the value at `T = 1` of the restriction of the character to the circle. -/
theorem dim_apply (x : RealWeilRepRing) : dim x = eval₂ (RingHom.id ℤ) 1 (character x).1 :=
  (rfl)

/-- The sign character is one-dimensional. -/
@[simp]
theorem dim_sign : dim sign = 1 := by
  simp [dim_apply]

/-- `I_w` is two-dimensional, also for `w = 0`, where `I₀ = 1 + e`. -/
@[simp]
theorem dim_ind (w : ℤ) : dim (ind w) = 2 := by
  simp [dim_apply, one_add_one_eq_two]

/-! ### Determinant -/

/-- The exponent `k(x)` with `det x = e ^ k(x)` and `ε(x) = i ^ k(x)`: it is `0` on `1`, `1` on
`e` and `|w| + 1` on `I_w`. -/
private def exponent : RealWeilRepRing →ₗ[ℤ] ℤ :=
  basis.constr ℤ fun
    | .one => 0
    | .sign => 1
    | .ind w => (w : ℤ) + 1

private theorem exponent_one : exponent 1 = 0 := by
  rw [← basis_one, exponent, Basis.constr_basis]

private theorem exponent_sign : exponent sign = 1 := by
  rw [← basis_sign, exponent, Basis.constr_basis]

private theorem exponent_ind (w : ℤ) : exponent (ind w) = w.natAbs + 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [ind_zero, exponent_one, exponent_sign]
  · rw [← basis_ind_natAbs hw, exponent, Basis.constr_basis]
    simp [hw]

/-- `e` as a unit of `K∞`; it is its own inverse. -/
private def signUnit : RealWeilRepRingˣ :=
  ⟨sign, sign, sign_mul_self, sign_mul_self⟩

private theorem val_signUnit : (signUnit : RealWeilRepRing) = sign :=
  rfl

private theorem signUnit_inv : signUnit⁻¹ = signUnit :=
  inv_eq_of_mul_eq_one_right (Units.ext (by simp [val_signUnit]))

private theorem signUnit_zpow_two : signUnit ^ (2 : ℤ) = 1 :=
  Units.ext (by simp [val_signUnit])

private theorem signUnit_zpow_eq_one_iff (k : ℤ) : signUnit ^ k = 1 ↔ Even k := by
  obtain ⟨n, rfl | rfl⟩ := Int.even_or_odd' k
  · exact iff_of_true (by rw [zpow_mul, signUnit_zpow_two, one_zpow]) (even_two_mul n)
  · refine iff_of_false (fun h ↦ sign_ne_one ?_) (by simp)
    rw [zpow_add_one, zpow_mul, signUnit_zpow_two, one_zpow, one_mul] at h
    rw [← val_signUnit, h, Units.val_one]

/-- The determinant of a virtual representation: `det 1 = 1`, `det e = e` and
`det I_w = e ^ (|w| + 1)`, extended to `K∞` by sending sums to products. Its values are the
one-dimensional classes `1` and `e` (`det_eq_one_or_eq_sign`). -/
def det : AddChar RealWeilRepRing RealWeilRepRing where
  toFun x := ((signUnit ^ exponent x : RealWeilRepRingˣ) : RealWeilRepRing)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [zpow_add]

private theorem det_apply (x : RealWeilRepRing) :
    det x = ((signUnit ^ exponent x : RealWeilRepRingˣ) : RealWeilRepRing) :=
  rfl

/-- The trivial character has trivial determinant. -/
@[simp]
theorem det_one : det 1 = 1 := by
  simp [det_apply, exponent_one]

/-- The sign character is its own determinant. -/
@[simp]
theorem det_sign : det sign = sign := by
  simp [det_apply, exponent_sign, val_signUnit]

/-- `det (1 + e) = e`, the determinant of `I₀` in the simp normal form of `ind 0`. -/
@[simp]
theorem det_one_add_sign : det (1 + sign) = sign := by
  simp [AddChar.map_add_eq_mul]

/-- `det I_w = e ^ (|w| + 1)`; for `w = 0` this is `det (1 + e) = e`. -/
@[simp]
theorem det_ind (w : ℤ) : det (ind w) = sign ^ (w.natAbs + 1) := by
  rw [det_apply, exponent_ind, ← val_signUnit]
  norm_cast

/-- `det I_w = 1` for odd `w`. -/
theorem det_ind_of_odd {w : ℤ} (hw : Odd w) : det (ind w) = 1 := by
  obtain ⟨n, hn⟩ := Int.natAbs_odd.2 hw
  simp [hn, pow_succ, pow_mul]

/-- `det I_w = e` for even `w`. -/
theorem det_ind_of_even {w : ℤ} (hw : Even w) : det (ind w) = sign := by
  obtain ⟨n, hn⟩ := Int.natAbs_even.2 hw
  simp [hn, ← two_mul, pow_succ, pow_mul]

/-- A virtual representation and its negative have the same determinant. -/
@[simp]
theorem det_neg (x : RealWeilRepRing) : det (-x) = det x := by
  simp [det_apply, ← inv_zpow, signUnit_inv]

/-- Every determinant is one of the one-dimensional classes `1` and `e`. -/
theorem det_eq_one_or_eq_sign (x : RealWeilRepRing) : det x = 1 ∨ det x = sign := by
  rw [det_apply, zpow_eq_zpow_emod _ signUnit_zpow_two]
  rcases Int.emod_two_eq_zero_or_one (exponent x) with h | h <;> simp [h, val_signUnit]

/-! ### The Γ-factor -/

/-- The Γ-factors of the irreducible classes: `Γ_ℝ(s)` for `1`, `Γ_ℝ(s + 1)` for `e` and
`Γ_ℂ(s + w / 2)` for `I_w` with `w ≥ 1`. -/
private def irrGammaFactor (s : ℂ) : Irr → ℂ
  | .one => Gammaℝ s
  | .sign => Gammaℝ (s + 1)
  | .ind w => Gammaℂ (s + (w : ℕ) / 2)

/-- The archimedean Γ-factor `Γ(s, x)`, extended from `Γ(s, 1) = Γ_ℝ(s)`, `Γ(s, e) = Γ_ℝ(s + 1)`
and `Γ(s, I_w) = Γ_ℂ(s + |w| / 2)` by sending sums to products: the product of the Γ-factors of the
basis classes raised to the coefficients of `x`. It is multiplicative along sums wherever no
Gamma factor has a pole (`gammaFactor_add`), and for genuine representations everywhere
(`gammaFactor_add_of_mem_effectiveCone`). -/
def gammaFactor (x : RealWeilRepRing) (s : ℂ) : ℂ :=
  (basis.repr x).prod fun i n ↦ irrGammaFactor s i ^ n

private theorem gammaFactor_basis (i : Irr) (s : ℂ) :
    gammaFactor (basis i) s = irrGammaFactor s i := by
  simp [gammaFactor]

/-- The Γ-factor of `x` is the product of the Γ-factors of the basis classes raised to the
coefficients of `x`. -/
theorem gammaFactor_eq_prod (x : RealWeilRepRing) (s : ℂ) :
    gammaFactor x s = (basis.repr x).prod fun i n ↦ gammaFactor (basis i) s ^ n := by
  simp only [gammaFactor_basis]
  rw [gammaFactor]

/-- The Γ-factor of the zero class is `1`. -/
@[simp]
theorem gammaFactor_zero (s : ℂ) : gammaFactor 0 s = 1 := by
  simp [gammaFactor]

/-- `Γ(s, 1) = Γ_ℝ(s)`. -/
@[simp]
theorem gammaFactor_one (s : ℂ) : gammaFactor 1 s = Gammaℝ s := by
  rw [← basis_one, gammaFactor_basis]
  simp [irrGammaFactor]

/-- `Γ(s, e) = Γ_ℝ(s + 1)`. -/
@[simp]
theorem gammaFactor_sign (s : ℂ) : gammaFactor sign s = Gammaℝ (s + 1) := by
  rw [← basis_sign, gammaFactor_basis]
  simp [irrGammaFactor]

/-- The Γ-factor of a negative is the inverse. -/
@[simp]
theorem gammaFactor_neg (x : RealWeilRepRing) (s : ℂ) :
    gammaFactor (-x) s = (gammaFactor x s)⁻¹ := by
  simp only [gammaFactor, map_neg]
  rw [Finsupp.prod_neg_index fun _ ↦ zpow_zero _]
  simp only [zpow_neg, Finsupp.prod, Finset.prod_inv_distrib]

private theorem gammaFactor_add_of_forall {x y : RealWeilRepRing} {s : ℂ}
    (h : ∀ i, irrGammaFactor s i ≠ 0 ∨ 0 ≤ basis.repr x i ∧ 0 ≤ basis.repr y i) :
    gammaFactor (x + y) s = gammaFactor x s * gammaFactor y s := by
  classical
  simp only [gammaFactor, map_add]
  rw [Finsupp.prod_of_support_subset _ Finsupp.support_add _ fun _ _ ↦ zpow_zero _,
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ fun _ _ ↦ zpow_zero _,
    Finsupp.prod_of_support_subset _ Finset.subset_union_right _ fun _ _ ↦ zpow_zero _,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ zpow_add' ?_
  rcases h i with h | ⟨hx, hy⟩
  · exact .inl h
  · right
    omega

/-- On genuine representations the Γ-factor sends sums to products, for every `s`. -/
theorem gammaFactor_add_of_mem_effectiveCone {x y : RealWeilRepRing} (hx : x ∈ effectiveCone)
    (hy : y ∈ effectiveCone) (s : ℂ) :
    gammaFactor (x + y) s = gammaFactor x s * gammaFactor y s :=
  gammaFactor_add_of_forall fun i ↦
    .inr ⟨mem_effectiveCone_iff.1 hx i, mem_effectiveCone_iff.1 hy i⟩

/-- `Γ(s, 1 + e) = Γ_ℝ(s) Γ_ℝ(s + 1) = Γ_ℂ(s)`, by the duplication formula. This is the Γ-factor
of `I₀ = 1 + e`. -/
@[simp]
theorem gammaFactor_one_add_sign (s : ℂ) : gammaFactor (1 + sign) s = Gammaℂ s := by
  rw [gammaFactor_add_of_mem_effectiveCone one_mem_effectiveCone sign_mem_effectiveCone,
    gammaFactor_one, gammaFactor_sign, Gammaℝ_mul_Gammaℝ_add_one]

/-- `Γ(s, I_w) = Γ_ℂ(s + |w| / 2)` for every integer `w`. For `w = 0` this is the duplication
formula `Γ(s, 1 + e) = Γ_ℝ(s) Γ_ℝ(s + 1) = Γ_ℂ(s)` (`gammaFactor_one_add_sign`). -/
@[simp]
theorem gammaFactor_ind (w : ℤ) (s : ℂ) : gammaFactor (ind w) s = Gammaℂ (s + w.natAbs / 2) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [← basis_ind_natAbs hw, gammaFactor_basis]
    simp [irrGammaFactor, hw]

private theorem gammaℝ_add_half_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n / 2) (m : ℕ) :
    Gammaℝ (s + m / 2) ≠ 0 := by
  rw [Ne, Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩
  refine hs (4 * n + m) ?_
  push_cast
  linear_combination hn

private theorem irrGammaFactor_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n / 2) (i : Irr) :
    irrGammaFactor s i ≠ 0 := by
  rcases i with _ | _ | w
  · simpa [irrGammaFactor] using gammaℝ_add_half_ne_zero hs 0
  · rw [irrGammaFactor, show s + 1 = s + ((2 : ℕ) : ℂ) / 2 by push_cast; ring]
    exact gammaℝ_add_half_ne_zero hs 2
  · rw [irrGammaFactor, ← Gammaℝ_mul_Gammaℝ_add_one,
      show s + ((w : ℕ) : ℂ) / 2 + 1 = s + ((w + 2 : ℕ) : ℂ) / 2 by push_cast; ring]
    exact mul_ne_zero (gammaℝ_add_half_ne_zero hs w) (gammaℝ_add_half_ne_zero hs (w + 2))

/-- Away from the poles `s ∈ -½ℕ` of the Gamma factors, the Γ-factor does not vanish. -/
theorem gammaFactor_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n / 2) (x : RealWeilRepRing) :
    gammaFactor x s ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (irrGammaFactor_ne_zero hs i)

/-- Away from the poles `s ∈ -½ℕ` of the Gamma factors, the Γ-factor sends sums to products.
The hypothesis cannot be dropped: at `s = 0`, where `Γ_ℝ` has a pole and Mathlib's `Γ_ℝ(0)` is
`0`, the classes `1` and `-1` have Γ-factors `0` and `0⁻¹ = 0`, while their sum has `1`. -/
theorem gammaFactor_add {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n / 2) (x y : RealWeilRepRing) :
    gammaFactor (x + y) s = gammaFactor x s * gammaFactor y s :=
  gammaFactor_add_of_forall fun i ↦ .inl (irrGammaFactor_ne_zero hs i)

/-! ### The ε-factor -/

/-- The archimedean ε-factor: `ε(1) = 1`, `ε(e) = i` and `ε(I_w) = i ^ (|w| + 1)`, extended to
`K∞` by sending sums to products. -/
def epsilonFactor : AddChar RealWeilRepRing ℂ where
  toFun x := I ^ exponent x
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [zpow_add₀ I_ne_zero]

private theorem epsilonFactor_apply (x : RealWeilRepRing) : epsilonFactor x = I ^ exponent x :=
  rfl

/-- `ε(1) = 1`. -/
@[simp]
theorem epsilonFactor_one : epsilonFactor 1 = 1 := by
  simp [epsilonFactor_apply, exponent_one]

/-- `ε(e) = i`. -/
@[simp]
theorem epsilonFactor_sign : epsilonFactor sign = I := by
  simp [epsilonFactor_apply, exponent_sign]

/-- `ε(1 + e) = i`, the ε-factor of `I₀` in the simp normal form of `ind 0`. -/
@[simp]
theorem epsilonFactor_one_add_sign : epsilonFactor (1 + sign) = I := by
  simp [AddChar.map_add_eq_mul]

/-- `ε(I_w) = i ^ (|w| + 1)`; for `w = 0` this is `ε(1 + e) = i`. -/
@[simp]
theorem epsilonFactor_ind (w : ℤ) : epsilonFactor (ind w) = I ^ (w.natAbs + 1) := by
  rw [epsilonFactor_apply, exponent_ind, ← Nat.cast_succ, zpow_natCast]

private theorem epsilonFactor_pow (x : RealWeilRepRing) (n : ℕ) :
    epsilonFactor x ^ n = (I ^ n) ^ exponent x := by
  simp [epsilonFactor_apply, ← zpow_natCast, ← zpow_mul, mul_comm]

/-- Every ε-factor is a fourth root of unity. -/
theorem epsilonFactor_pow_four (x : RealWeilRepRing) : epsilonFactor x ^ 4 = 1 := by
  rw [epsilonFactor_pow, I_pow_four, one_zpow]

/-- `ε(x)` is `±1` exactly when `det x = 1`; otherwise `det x = e` and `ε(x)` is `±i`. -/
theorem epsilonFactor_sq_eq_one_iff (x : RealWeilRepRing) :
    epsilonFactor x ^ 2 = 1 ↔ det x = 1 := by
  simp [epsilonFactor_pow, det_apply, signUnit_zpow_eq_one_iff, neg_one_zpow_eq_ite,
    CharZero.neg_eq_self_iff]

/-! ### Examples -/

-- `I₁₁`, the parameter of the discriminant form `Δ`, has dimension `2`, determinant
-- `e ^ 12 = 1` and ε-factor `i ^ 12 = 1`.
example : dim (ind 11) = 2 ∧ det (ind 11) = 1 ∧ epsilonFactor (ind 11) = 1 := by
  refine ⟨dim_ind 11, ?_, ?_⟩
  · rw [det_ind, (by norm_num : (11 : ℤ).natAbs + 1 = 2 * 6), pow_mul, sq, sign_mul_self, one_pow]
  · norm_num [pow_mul, I_pow_four]

-- `I₀ = 1 + e`: its Γ-factor is `Γ_ℝ(s) Γ_ℝ(s + 1) = Γ_ℂ(s)`, and `ε(I₀) = i`.
example (s : ℂ) : gammaFactor (ind 0) s = Gammaℝ s * Gammaℝ (s + 1) ∧ epsilonFactor (ind 0) = I :=
  ⟨by rw [gammaFactor_ind, Gammaℝ_mul_Gammaℝ_add_one]; simp, by rw [epsilonFactor_ind]; simp⟩

end TauCeti.ClassFieldTheory.RealWeilRepRing
