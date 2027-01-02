/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.RepresentationRing
import TauCeti.Data.Int.Cast.Basic

/-!
# Dimension, weights, determinant, Γ- and ε-factors on the real Weil representation ring

This file defines the invariants of the real Weil representation ring `K∞`
(`TauCeti.ClassFieldTheory.RealWeilRepRing`) that are attached to the archimedean Langlands
parameter of an algebraic automorphic representation, and from which the archimedean factors of
its `L`-functions are made:

* the dimension, with `dim 1 = dim e = 1` and `dim I_w = 2`, a ring homomorphism to `ℤ`;
* the doubled weights, the multiset of twice the weights of a genuine representation: `0` for `1`
  and `e`, and `± w` for `I_w`; they are additive, and their number is the dimension;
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
* `TauCeti.ClassFieldTheory.RealWeilRepRing.doubledWeights`: the doubled weights.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.IsNegOneScalar`: all doubled weights have the same
  parity; for a genuine representation, this says that `-1 ∈ ℂˣ` acts by a scalar.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.det`: the determinant, an additive character of
  `K∞` with values in `K∞`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.gammaFactor`: the Γ-factor `Γ(s, x)`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.epsilonFactor`: the ε-factor, an additive character
  of `K∞` with values in `ℂ`.

## Main results

* `TauCeti.ClassFieldTheory.RealWeilRepRing.doubledWeights_add`: the doubled weights are additive
  on genuine representations.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.eval₂_character_fst_eq_sum`: on a genuine
  representation, the character at a unit `u` on the circle is the sum of the `u ^ k` over the
  doubled weights `k`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.isNegOneScalar_add_iff`: `-1` acts by a scalar on a
  sum of genuine representations exactly when it does so on both, with weights of one parity.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.det_eq_one_or_eq_sign`: every determinant is `1` or
  `e`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.det_eq_one_iff`: the determinant is trivial exactly
  when `8` divides `3 dim x - tr(-1) - 2 tr(j)`, in terms of the character.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.det_eq_det_iff`: two classes have the same
  determinant exactly when their values of `3 dim - tr(-1) - 2 tr(j)` agree mod `8`.
* `TauCeti.ClassFieldTheory.RealWeilRepRing.eq_of_doubledWeights_eq`: genuine representations
  with the same determinant and the same doubled weights are equal when `0` is a doubled weight at
  most once, or exactly twice with `-1` acting by a scalar in dimension divisible by four and
  determinant one.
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

/-! ### Weights -/

/-- The doubled weights of a genuine representation, with multiplicities: each exponent `k` of
`T` in the restriction of its character to the circle, counted as often as its coefficient. The
monomial `T ^ k` is the character `z ↦ (z / |z|) ^ k` of `ℂˣ`, of weight `k / 2`, so `1` and `e`
have the doubled weight `0` and `I_w` has the doubled weights `w` and `-w`. The doubled weights
are additive on genuine representations (`doubledWeights_add`); for a virtual class only the
positive coefficients are counted. -/
def doubledWeights (x : RealWeilRepRing) : Multiset ℤ :=
  Finsupp.toMultiset ((character x).1.coeff.mapRange Int.toNat Int.toNat_zero)

/-- The multiplicity of a doubled weight is the positive part of the corresponding coefficient of
the character. -/
theorem count_doubledWeights (x : RealWeilRepRing) (k : ℤ) :
    (doubledWeights x).count k = ((character x).1.coeff k).toNat := by
  simp [doubledWeights, Finsupp.count_toMultiset]

/-- `k` is a doubled weight exactly when the coefficient of `T ^ k` in the character is
positive. -/
theorem mem_doubledWeights {x : RealWeilRepRing} {k : ℤ} :
    k ∈ doubledWeights x ↔ 0 < (character x).1.coeff k := by
  rw [← Multiset.count_pos, count_doubledWeights]
  omega

/-- On a genuine representation, the multiplicity of a doubled weight is the corresponding
coefficient of the character. -/
theorem count_doubledWeights_of_mem_effectiveCone {x : RealWeilRepRing} (hx : x ∈ effectiveCone)
    (k : ℤ) : ((doubledWeights x).count k : ℤ) = (character x).1.coeff k := by
  rw [count_doubledWeights, Int.toNat_of_nonneg (coeff_character_fst_nonneg hx k)]

/-- Genuine representations with the same doubled weights have the same character on the
circle. -/
theorem character_fst_eq_of_doubledWeights_eq {x y : RealWeilRepRing} (hx : x ∈ effectiveCone)
    (hy : y ∈ effectiveCone) (h : doubledWeights x = doubledWeights y) :
    (character x).1 = (character y).1 :=
  LaurentPolynomial.ext fun k ↦ by
    rw [← count_doubledWeights_of_mem_effectiveCone hx,
      ← count_doubledWeights_of_mem_effectiveCone hy, h]

/-- The doubled weights are additive on genuine representations. -/
theorem doubledWeights_add {x y : RealWeilRepRing} (hx : x ∈ effectiveCone)
    (hy : y ∈ effectiveCone) : doubledWeights (x + y) = doubledWeights x + doubledWeights y := by
  ext k
  simp only [Multiset.count_add, count_doubledWeights, map_add, Prod.fst_add,
    AddMonoidAlgebra.coeff_add, add_apply]
  exact Int.toNat_add (coeff_character_fst_nonneg hx k) (coeff_character_fst_nonneg hy k)

/-- The doubled weights are symmetric under negation. -/
@[simp]
theorem map_neg_doubledWeights (x : RealWeilRepRing) :
    (doubledWeights x).map Neg.neg = doubledWeights x := by
  ext k
  rw [← neg_neg k, Multiset.count_map_eq_count' _ _ neg_injective, count_doubledWeights,
    count_doubledWeights, coeff_character_fst_neg, neg_neg]

/-- The zero class has no doubled weights. -/
@[simp]
theorem doubledWeights_zero : doubledWeights 0 = 0 := by
  ext k
  simp [count_doubledWeights]

/-- The doubled weights of a multiple are the corresponding multiple of the doubled weights. -/
theorem doubledWeights_nsmul (x : RealWeilRepRing) (n : ℕ) :
    doubledWeights (n • x) = n • doubledWeights x := by
  ext k
  rw [Multiset.count_nsmul, count_doubledWeights, count_doubledWeights, map_nsmul, Prod.smul_fst,
    AddMonoidAlgebra.coeff_smul, smul_apply, nsmul_eq_mul, Int.toNat_natCast_mul]

/-- The trivial character has the single doubled weight `0`. -/
@[simp]
theorem doubledWeights_one : doubledWeights 1 = {0} := by
  ext k
  simp only [count_doubledWeights, map_one, Prod.fst_one, ← T_zero, T_apply,
    Multiset.count_singleton]
  split_ifs <;> omega

/-- The sign character has the single doubled weight `0`. -/
@[simp]
theorem doubledWeights_sign : doubledWeights sign = {0} := by
  ext k
  simp only [count_doubledWeights, character_sign, ← T_zero, T_apply, Multiset.count_singleton]
  split_ifs <;> omega

/-- `I_w` has the doubled weights `w` and `-w`; for `w = 0` this is `0` twice. -/
@[simp]
theorem doubledWeights_ind (w : ℤ) : doubledWeights (ind w) = {w, -w} := by
  ext k
  simp only [count_doubledWeights, character_ind, AddMonoidAlgebra.coeff_add, add_apply,
    T_apply, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  split_ifs <;> omega

/-- On a genuine representation, the character at a unit `u` on the circle is the sum of the
`u ^ k` over the doubled weights `k`, counted with multiplicity: the line of doubled weight `k` is
the character `T ^ k`. At `u = 1` this counts the doubled weights (`card_doubledWeights`), and at
`u = -1` it is the trace of `-1 ∈ ℂˣ` (`eval₂_neg_one_eq_dim`). -/
theorem eval₂_character_fst_eq_sum {R : Type*} [CommRing R] {x : RealWeilRepRing}
    (hx : x ∈ effectiveCone) (u : Rˣ) :
    eval₂ (Int.castRingHom R) u (character x).1 =
      ((doubledWeights x).map fun k ↦ ((u ^ k : Rˣ) : R)).sum := by
  -- Every exponent of the character is a doubled weight, with multiplicity its coefficient.
  have hsupp : (character x).1.coeff.support ⊆ (doubledWeights x).toFinset := fun k hk ↦
    Multiset.mem_toFinset.2 <| mem_doubledWeights.2 <|
      (coeff_character_fst_nonneg hx k).lt_of_ne' (Finsupp.mem_support_iff.1 hk)
  rw [← algebraMap_int_eq, eval₂_eq_smeval, smeval_eq_sum, Finset.sum_multiset_map_count,
    Finsupp.sum_of_support_subset _ hsupp (fun k n ↦ n • ((u ^ k : Rˣ) : R))
      fun _ _ ↦ zero_smul _ _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← count_doubledWeights_of_mem_effectiveCone hx, natCast_zsmul]

/-- The number of doubled weights of a genuine representation, counted with multiplicity, is its
dimension: the case `u = 1` of `eval₂_character_fst_eq_sum`. -/
theorem card_doubledWeights {x : RealWeilRepRing} (hx : x ∈ effectiveCone) :
    ((doubledWeights x).card : ℤ) = dim x := by
  rw [dim_apply, ← RingHom.ext_int (Int.castRingHom ℤ) (RingHom.id ℤ),
    eval₂_character_fst_eq_sum hx]
  simp

/-- All doubled weights have the same parity: the weights lie all in `ℤ` or all in `½ + ℤ`. For a
genuine representation this says that `-1 ∈ ℂˣ ⊂ W_ℝ` acts by a scalar, since it acts by `(-1) ^ k`
on the line of doubled weight `k`. For a virtual class it only constrains the exponents `k` with
positive coefficient in the character, the ones counted by `doubledWeights`. -/
def IsNegOneScalar (x : RealWeilRepRing) : Prop :=
  ∀ k ∈ doubledWeights x, ∀ l ∈ doubledWeights x, k ≡ l [ZMOD 2]

/-- `IsNegOneScalar` unfolded: any two doubled weights are congruent modulo `2`. -/
theorem isNegOneScalar_iff {x : RealWeilRepRing} :
    x.IsNegOneScalar ↔ ∀ k ∈ doubledWeights x, ∀ l ∈ doubledWeights x, k ≡ l [ZMOD 2] :=
  Iff.rfl

/-- `-1` acts by a scalar on the zero class, which has no doubled weights. -/
@[simp]
theorem isNegOneScalar_zero : (0 : RealWeilRepRing).IsNegOneScalar := by
  simp [isNegOneScalar_iff]

/-- `-1` acts by a scalar on a sum of genuine representations exactly when it does so on both and
their doubled weights have the same parity. -/
theorem isNegOneScalar_add_iff {x y : RealWeilRepRing} (hx : x ∈ effectiveCone)
    (hy : y ∈ effectiveCone) :
    (x + y).IsNegOneScalar ↔ x.IsNegOneScalar ∧ y.IsNegOneScalar ∧
      ∀ k ∈ doubledWeights x, ∀ l ∈ doubledWeights y, k ≡ l [ZMOD 2] := by
  simp only [isNegOneScalar_iff, doubledWeights_add hx hy, Multiset.mem_add]
  refine ⟨fun h ↦ ⟨fun k hk l hl ↦ h k (.inl hk) l (.inl hl),
    fun k hk l hl ↦ h k (.inr hk) l (.inr hl), fun k hk l hl ↦ h k (.inl hk) l (.inr hl)⟩, ?_⟩
  rintro ⟨hxx, hyy, hxy⟩ k (hk | hk) l (hl | hl)
  exacts [hxx k hk l hl, hxy k hk l hl, (hxy l hl k hk).symm, hyy k hk l hl]

/-- `-1` acts by a scalar on the trivial character, whose only doubled weight is `0`. -/
@[simp]
theorem isNegOneScalar_one : (1 : RealWeilRepRing).IsNegOneScalar := by
  simp [isNegOneScalar_iff]

/-- `-1` acts by a scalar on the sign character, whose only doubled weight is `0`. -/
@[simp]
theorem isNegOneScalar_sign : sign.IsNegOneScalar := by
  simp [isNegOneScalar_iff]

/-- `-1` acts by a scalar on `I_w`: its doubled weights `w` and `-w` have the same parity. -/
@[simp]
theorem isNegOneScalar_ind (w : ℤ) : (ind w).IsNegOneScalar := by
  have h : w ≡ -w [ZMOD 2] := Int.modEq_iff_dvd.2 ⟨-w, by ring⟩
  simp only [isNegOneScalar_iff, doubledWeights_ind, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton]
  rintro k (rfl | rfl) l (rfl | rfl)
  exacts [rfl, h, h.symm, rfl]

/-- On a genuine representation whose doubled weights are all even, `-1 ∈ ℂˣ` acts trivially:
its trace is the dimension. This is the case `u = -1` of `eval₂_character_fst_eq_sum`. -/
theorem eval₂_neg_one_eq_dim {x : RealWeilRepRing} (hx : x ∈ effectiveCone)
    (h : ∀ k ∈ doubledWeights x, Even k) :
    eval₂ (RingHom.id ℤ) (-1) (character x).1 = dim x := by
  rw [← card_doubledWeights hx, ← RingHom.ext_int (Int.castRingHom ℤ) (RingHom.id ℤ),
    eval₂_character_fst_eq_sum hx,
    Multiset.map_congr rfl (g := fun _ ↦ 1) fun k hk ↦ by rw [(h k hk).neg_one_zpow, Units.val_one]]
  simp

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

/-- The congruence behind `det_eq_one_iff`: `4 k(x) ≡ 3 dim x - tr(-1) - 2 tr(j) mod 8`, checked on
the basis, where `tr(-1)` and `tr(j)` are the values of the character at `-1 ∈ ℂˣ` and at `j`. -/
private theorem eight_dvd_four_mul_exponent_sub (x : RealWeilRepRing) :
    (8 : ℤ) ∣ 4 * exponent x - (3 * dim x - eval₂ (RingHom.id ℤ) (-1) (character x).1 -
      2 * (character x).2) := by
  let L : RealWeilRepRing →+ ZMod 8 := AddMonoidHom.mk' (fun x ↦
    ((4 * exponent x - (3 * dim x - eval₂ (RingHom.id ℤ) (-1) (character x).1 -
      2 * (character x).2) : ℤ) : ZMod 8)) fun x y ↦ by
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  have hL : L.toIntLinearMap = 0 := basis.ext fun i ↦ by
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, LinearMap.zero_apply, L]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases i with _ | _ | w
    · simp [exponent_one]
    · simp [exponent_sign, dim_sign]
    · have h (n : ℤ) : (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = (-1) ^ n.natAbs := by
        obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simp
      simp only [basis_ind, exponent_ind, dim_ind, character_ind, map_add, eval₂_T, h,
        Int.natAbs_neg, Int.natAbs_natCast]
      rcases Nat.even_or_odd (w : ℕ) with hw | hw
      · rw [hw.neg_one_pow]
        obtain ⟨r, hr⟩ := hw
        omega
      · rw [hw.neg_one_pow]
        obtain ⟨r, hr⟩ := hw
        omega
  have := LinearMap.congr_fun hL x
  simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.mk'_apply, LinearMap.zero_apply,
    L] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 this

/-- `det x = 1` exactly when `8` divides `3 dim x - tr(-1) - 2 tr(j)`, where `tr(-1)` is the value
of the character at `-1 ∈ ℂˣ` (its value at `T = -1` on the circle) and `tr(j)` its value at `j`.
For a genuine representation on which `-1` acts trivially, `j` acts by an involution, and this
says that its `-1`-eigenspace has even dimension. -/
theorem det_eq_one_iff (x : RealWeilRepRing) :
    det x = 1 ↔
      (8 : ℤ) ∣ 3 * dim x - eval₂ (RingHom.id ℤ) (-1) (character x).1 - 2 * (character x).2 := by
  rw [det_apply, Units.val_eq_one, signUnit_zpow_eq_one_iff, Int.even_iff]
  have := eight_dvd_four_mul_exponent_sub x
  omega

/-- Two classes have the same determinant exactly when `8` divides the difference of their values
of `3 dim - tr(-1) - 2 tr(j)` (`det_eq_one_iff`). -/
theorem det_eq_det_iff (x y : RealWeilRepRing) :
    det x = det y ↔
      (8 : ℤ) ∣ (3 * dim x - eval₂ (RingHom.id ℤ) (-1) (character x).1 - 2 * (character x).2) -
        (3 * dim y - eval₂ (RingHom.id ℤ) (-1) (character y).1 - 2 * (character y).2) := by
  have := eight_dvd_four_mul_exponent_sub x
  have := eight_dvd_four_mul_exponent_sub y
  rw [det_apply, det_apply, Units.val_inj, ← div_eq_one, div_eq_mul_inv, ← zpow_sub,
    signUnit_zpow_eq_one_iff, Int.even_iff]
  omega

/-! ### Reconstruction from the weights and the determinant -/

/-- Effective parameters with the same determinant and the same doubled weights are equal,
provided `0` is a doubled weight at most once, or exactly twice with `-1` acting by a scalar, the
dimension divisible by four and determinant one. None of these provisos can be dropped: `1` and
`e` have different determinants; `3 · 1` and `1 + 2e` have three zero weights; `2 · 1` and `2e`
have two in dimension two; `2 · 1 + I₁` and `2e + I₁` have two in dimension four, with `-1` not
acting by a scalar; and `2 · 1 + I₂` and `2e + I₂` have two in dimension four, with determinant
`e`. -/
theorem eq_of_doubledWeights_eq {x y : RealWeilRepRing} (hx : x ∈ effectiveCone)
    (hy : y ∈ effectiveCone) (hd : det x = det y) (h : doubledWeights x = doubledWeights y)
    (h0 : (doubledWeights x).count 0 ≤ 1 ∨
      ((doubledWeights x).count 0 = 2 ∧ x.IsNegOneScalar ∧ 4 ∣ (doubledWeights x).card ∧
        det x = 1)) :
    x = y := by
  -- The weights determine the character on the circle, so only the traces of `j` can differ.
  have hf := character_fst_eq_of_doubledWeights_eq hx hy h
  refine character_injective (Prod.ext hf ?_)
  have hbx := abs_character_snd_le hx
  have hby := abs_character_snd_le hy
  have hx0 := count_doubledWeights_of_mem_effectiveCone hx 0
  have hdim : dim x = dim y := by rw [dim_apply, dim_apply, hf]
  rw [det_eq_det_iff, hf, hdim] at hd
  rw [hf] at hbx hx0
  rw [abs_le] at hbx hby
  rcases h0 with h0 | ⟨h0, hs, h4, hdx⟩
  · -- The traces of `j` are congruent mod `4` and differ by at most `2`.
    omega
  · -- All weights are even, so `-1` acts trivially and both traces of `j` vanish.
    have hev : ∀ k ∈ doubledWeights x, Even k := fun k hk ↦
      even_iff_two_dvd.2 <| Int.modEq_zero_iff_dvd.1 <|
        isNegOneScalar_iff.1 hs k hk 0 (Multiset.count_pos.1 (by omega))
    have htr := eval₂_neg_one_eq_dim hx hev
    have hm := card_doubledWeights hx
    rw [det_eq_one_iff, hf, hdim] at hdx
    rw [hf, hdim] at htr
    rw [hdim] at hm
    omega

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

-- Without regularity the weights do not determine the parameter: `3 · 1` and `1 + 2e` have
-- determinant one and the three doubled weights `0, 0, 0`.
example : det (3 • 1) = 1 ∧ det (1 + 2 • sign) = 1 ∧
    doubledWeights (3 • 1) = doubledWeights (1 + 2 • sign) ∧
    (3 • 1 : RealWeilRepRing) ≠ 1 + 2 • sign := by
  refine ⟨?_, ?_, ?_, fun h ↦ ?_⟩
  · rw [AddChar.map_nsmul_eq_pow, det_one, one_pow]
  · rw [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, det_one, det_sign, sign_sq, one_mul]
  · rw [doubledWeights_nsmul 1, doubledWeights_add one_mem_effectiveCone
      (nsmul_mem sign_mem_effectiveCone 2), doubledWeights_nsmul sign]
    simp only [doubledWeights_one, doubledWeights_sign]
    decide
  · have := congrArg (fun x ↦ (character x).2) h
    simp only [map_add, map_nsmul, map_one, character_sign, Prod.snd_add, Prod.smul_snd,
      Prod.snd_one] at this
    norm_num at this

-- Without `-1` acting by a scalar, two zero weights in dimension four do not determine the
-- parameter: `2 · 1 + I₁` and `2e + I₁` have determinant one and the doubled weights
-- `1, 0, 0, -1`.
example : det (2 • 1 + ind 1) = 1 ∧ det (2 • sign + ind 1) = 1 ∧
    doubledWeights (2 • 1 + ind 1) = doubledWeights (2 • sign + ind 1) ∧
    ¬ (2 • 1 + ind 1 : RealWeilRepRing).IsNegOneScalar ∧
    (2 • 1 + ind 1 : RealWeilRepRing) ≠ 2 • sign + ind 1 := by
  have h1 : doubledWeights (2 • 1 + ind 1) = {0, 0, 1, -1} := by
    rw [doubledWeights_add (nsmul_mem one_mem_effectiveCone 2) (ind_mem_effectiveCone 1),
      doubledWeights_nsmul 1, doubledWeights_one, doubledWeights_ind]
    decide
  refine ⟨?_, ?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, det_one, det_ind_of_odd odd_one,
      one_pow, one_mul]
  · rw [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, det_sign, det_ind_of_odd odd_one,
      sign_sq, one_mul]
  · rw [h1, doubledWeights_add (nsmul_mem sign_mem_effectiveCone 2) (ind_mem_effectiveCone 1),
      doubledWeights_nsmul sign, doubledWeights_sign, doubledWeights_ind]
    decide
  · rw [isNegOneScalar_iff, h1] at h
    exact absurd (h 0 (by decide) 1 (by decide)) (by decide)
  · have := congrArg (fun x ↦ (character x).2) h
    simp only [map_add, map_nsmul, map_one, character_sign, character_ind, Prod.snd_add,
      Prod.smul_snd, Prod.snd_one] at this
    norm_num at this

-- With determinant `e`, two zero weights do not determine the parameter even when the weight
-- vector `(1, 0, 0, -1)` is regular: `2 · 1 + I₂` and `2e + I₂` have determinant `e` and the
-- doubled weights `0, 0, 2, -2`.
example : det (2 • 1 + ind 2) = sign ∧ det (2 • sign + ind 2) = sign ∧
    doubledWeights (2 • 1 + ind 2) = doubledWeights (2 • sign + ind 2) ∧
    (2 • 1 + ind 2 : RealWeilRepRing) ≠ 2 • sign + ind 2 := by
  refine ⟨?_, ?_, ?_, fun h ↦ ?_⟩
  · rw [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, det_one, det_ind_of_even even_two,
      one_pow, one_mul]
  · rw [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, det_sign, det_ind_of_even even_two,
      sign_sq, one_mul]
  · rw [doubledWeights_add (nsmul_mem one_mem_effectiveCone 2) (ind_mem_effectiveCone 2),
      doubledWeights_add (nsmul_mem sign_mem_effectiveCone 2) (ind_mem_effectiveCone 2),
      doubledWeights_nsmul, doubledWeights_nsmul, doubledWeights_one, doubledWeights_sign]
  · have := congrArg (fun x ↦ (character x).2) h
    simp only [map_add, map_nsmul, map_one, character_sign, character_ind, Prod.snd_add,
      Prod.smul_snd, Prod.snd_one] at this
    norm_num at this

end TauCeti.ClassFieldTheory.RealWeilRepRing
