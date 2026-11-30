/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.IntegralDomain

/-!
# Root-indexed multiplicative characters for Green's cuspidal functions

Given a multiplicative character `T : MulChar K ℂ` and a positive root order `n : ℕ`, every `n`-th
root of unity `x ∈ K` maps under `T` to an `n`-th root of unity in `ℂ`, hence to a power
`exp (2πi / n) ^ e`. Defining `T.thetaChar n x := T ^ e` produces a symmetric pairing on `n`-th
roots of unity used to parameterize Green's cuspidal functions `τ_P` on `GL_n(k)` by irreducible
polynomials `P` (with `n = Q - 1`).

* `MulChar.thetaExponent`: the unique natural number `j < n` with
  `T x = exp (2πi / n) ^ j` (when `x ^ n = 1`).
* `MulChar.thetaExponent_lt`: `T.thetaExponent n x < n` for `n ≠ 0` and `x ^ n = 1`.
* `MulChar.apply_eq_exp_pow_thetaExponent`: `T x = exp (2πi / n) ^ T.thetaExponent n x`
  for `n ≠ 0` and `x ^ n = 1`.
* `MulChar.thetaExponent_eq_iff`: uniqueness characterization `T.thetaExponent n x = j ↔
  T x = exp (2πi / n) ^ j` for `x ^ n = 1` and `j < n`.
* `MulChar.thetaExponent_one`, `MulChar.thetaChar_one`: values at the identity root `x = 1`.
* `MulChar.thetaChar`: the multiplicative character `T ^ T.thetaExponent n x`.
* `MulChar.thetaChar_def`: defining equation `T.thetaChar n x = T ^ T.thetaExponent n x`.
* `MulChar.thetaChar_apply_pow`: symmetry `T.thetaChar n x (z ^ m) = (T ^ a) x`.
* `MulChar.thetaChar_comm`: root-pairing symmetry `T.thetaChar n x z = T.thetaChar n z x`.
* `MulChar.thetaChar_mul`: multiplicativity in the indexing root `x`.
* `MulChar.thetaChar_eq_apply_norm_pow`: base-change formula relating `Q - 1` and `Q ^ r - 1`
  via the norm exponent `∑ i ∈ Finset.range r, Q ^ i`.
* `MulChar.thetaChar_pow_left`: `T.thetaChar n (x ^ a) z = T.thetaChar n x z ^ a`.
* `MulChar.thetaCharRestrict`, `MulChar.thetaCharEquiv`: for a finite field `F` with `q` elements
  and a ring homomorphism `φ : F →+* K`, the homomorphism `a ↦ θ_{φ a} ∘ φ` from `Fˣ` to the
  characters of `F` (with `n = q - 1`), and, for injective `T`, the isomorphism it then is.
* `MulChar.expect_conj_mul_thetaCharRestrict`: for injective `T`, the characters `θ_{φ a} ∘ φ`,
  `a ∈ Fˣ`, are orthonormal on `Fˣ`.
* `FiniteField.map_pow_card_sub_one_eq_one`: the image `φ a` of a unit `a` of `F` is a
  `(q - 1)`-th root of unity.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), file `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.thetaExponent`,
  `New.apply_eq_exp_pow_thetaExponent`, `New.thetaChar`, `New.thetaChar_apply_pow`,
  `New.thetaChar_mul`, `New.thetaChar_eq_apply_norm_pow`,
  `New.eq_one_of_thetaChar_algebraMap_eq_one`, `New.charName`, `New.thetaChar_charName`,
  `New.finMean_conj_mul_eq_ite`).
-/

public section

open Complex Finset ComplexConjugate
open scoped BigOperators

namespace MulChar

section CommMonoid

variable {K : Type*} [CommMonoid K] (T : MulChar K ℂ) {n m Q : ℕ} {x y z : K}

/-- The canonical natural number `j < n` with `T x = exp (2πi / n) ^ j`
(arbitrary if none exists). -/
noncomputable def thetaExponent (n : ℕ) (x : K) : ℕ :=
  Classical.epsilon fun j : ℕ ↦ j < n ∧ T x = exp (2 * Real.pi * I / (n : ℕ)) ^ j

private lemma thetaExponent_spec (hn : n ≠ 0) (hx : x ^ n = 1) :
    T.thetaExponent n x < n ∧
      T x = exp (2 * Real.pi * I / (n : ℕ)) ^ T.thetaExponent n x := by
  have : NeZero n := ⟨hn⟩
  have h_root : T x ^ n = 1 := by rw [← map_pow, hx, map_one]
  obtain ⟨j, hj_lt, hj⟩ :=
    (Complex.isPrimitiveRoot_exp n hn).eq_pow_of_pow_eq_one h_root
  exact Classical.epsilon_spec (p := fun j : ℕ ↦ j < n ∧ T x = _ ^ j) ⟨j, hj_lt, hj.symm⟩

/-- If `n ≠ 0` and `x ^ n = 1`, then `T.thetaExponent n x < n`. -/
theorem thetaExponent_lt (hn : n ≠ 0) (hx : x ^ n = 1) :
    T.thetaExponent n x < n :=
  (T.thetaExponent_spec hn hx).1

/-- If `n ≠ 0` and `x ^ n = 1`, then `T x = exp (2πi / n) ^ T.thetaExponent n x`. -/
theorem apply_eq_exp_pow_thetaExponent (hn : n ≠ 0) (hx : x ^ n = 1) :
    T x = exp (2 * Real.pi * I / (n : ℕ)) ^ T.thetaExponent n x :=
  (T.thetaExponent_spec hn hx).2

/-- Uniqueness characterization of `MulChar.thetaExponent`: for `x ^ n = 1` and
`j < n`, `T.thetaExponent n x = j` iff `T x = exp (2πi / n) ^ j`. -/
theorem thetaExponent_eq_iff (hx : x ^ n = 1) {j : ℕ} (hj : j < n) :
    T.thetaExponent n x = j ↔ T x = exp (2 * Real.pi * I / (n : ℕ)) ^ j := by
  have hn : n ≠ 0 := by omega
  refine ⟨by rintro rfl; exact T.apply_eq_exp_pow_thetaExponent hn hx, fun h ↦ ?_⟩
  exact (Complex.isPrimitiveRoot_exp n hn).injOn_pow
    (mem_coe.mpr (mem_range.mpr (T.thetaExponent_lt hn hx)))
    (mem_coe.mpr (mem_range.mpr hj))
    ((T.apply_eq_exp_pow_thetaExponent hn hx).symm.trans h)

/-- At the identity `1`, the canonical exponent is `0`. -/
@[simp]
theorem thetaExponent_one (hn : n ≠ 0) : T.thetaExponent n 1 = 0 :=
  (T.thetaExponent_eq_iff (one_pow _) (Nat.pos_of_ne_zero hn)).mpr (by simp)

/-- The multiplicative character `θ_x = T ^ (T.thetaExponent n x)`. -/
noncomputable def thetaChar (n : ℕ) (x : K) : MulChar K ℂ :=
  T ^ T.thetaExponent n x

/-- Defining equation for `MulChar.thetaChar`. -/
theorem thetaChar_def (n : ℕ) (x : K) :
    T.thetaChar n x = T ^ T.thetaExponent n x := (rfl)

/-- At the identity root `1`, `T.thetaChar n 1` is the trivial multiplicative character `1`. -/
@[simp]
theorem thetaChar_one (hn : n ≠ 0) : T.thetaChar n 1 = 1 := by
  rw [thetaChar_def, T.thetaExponent_one hn, pow_zero]

/-- Core symmetry for `MulChar.thetaChar`: if `x ^ n = 1`, `N = n * m ≠ 0`, and
`T z = exp (2πi / N) ^ a`, then `T.thetaChar n x (z ^ m) = (T ^ a) x`. -/
theorem thetaChar_apply_pow (hx : x ^ n = 1) {a N : ℕ} (hN : N ≠ 0)
    (hN_eq : N = n * m) (hTz : T z = exp (2 * Real.pi * I / N) ^ a) :
    T.thetaChar n x (z ^ m) = (T ^ a) x := by
  have hn : n ≠ 0 := left_ne_zero_of_mul (hN_eq.symm.trans_ne hN)
  obtain ⟨x, rfl⟩ : IsUnit x := IsUnit.of_pow_eq_one hx hn
  obtain ⟨z, rfl⟩ : IsUnit z :=
    T.apply_ne_zero_iff.mp (hTz.trans_ne (pow_ne_zero a (exp_ne_zero _)))
  have hTx := T.apply_eq_exp_pow_thetaExponent hn hx
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hN_eq.symm.trans_ne hN))
  rw [thetaChar_def, map_pow, MulChar.pow_apply_coe, MulChar.pow_apply_coe, hTz, hTx, hN_eq]
  have h_exp :
      (m : ℂ) * ((T.thetaExponent n (x : K) : ℂ) *
          (a * (2 * Real.pi * I / ((n : ℕ) * m)))) =
        a * ((T.thetaExponent n (x : K) : ℂ) * (2 * Real.pi * I / (n : ℕ))) := by
    field_simp
  simp only [← exp_nsmul, nsmul_eq_mul, Nat.cast_mul, h_exp]

/-- Symmetry of the root pairing `MulChar.thetaChar`: for `n ≠ 0` and `n`-th roots of unity
`x, z ∈ K`, `T.thetaChar n x z = T.thetaChar n z x`. -/
theorem thetaChar_comm (hn : n ≠ 0) (hx : x ^ n = 1) (hz : z ^ n = 1) :
    T.thetaChar n x z = T.thetaChar n z x := by
  have hTz := T.apply_eq_exp_pow_thetaExponent hn hz
  simpa [thetaChar_def] using
    T.thetaChar_apply_pow hx hn (mul_one _).symm hTz

/-- Multiplicativity of `MulChar.thetaChar` in the indexing root: for `n ≠ 0` and `n`-th
roots of unity `x, y, z ∈ K`,
`T.thetaChar n (x * y) z = T.thetaChar n x z * T.thetaChar n y z`. -/
@[simp]
theorem thetaChar_mul (hn : n ≠ 0) (hx : x ^ n = 1) (hy : y ^ n = 1)
    (hz : z ^ n = 1) :
    T.thetaChar n (x * y) z = T.thetaChar n x z * T.thetaChar n y z := by
  rw [T.thetaChar_comm hn hx hz, T.thetaChar_comm hn hy hz,
    T.thetaChar_comm hn (by rw [mul_pow, hx, hy, one_mul]) hz, map_mul]

/-- Base-change formula for `MulChar.thetaChar`: if `2 ≤ Q`, `r ≠ 0`, `x ^ (Q - 1) = 1`, and
`z ^ (Q ^ r - 1) = 1`, then
`T.thetaChar (Q ^ r - 1) (x ^ a) z =
  T.thetaChar (Q - 1) x (z ^ ∑ i ∈ Finset.range r, Q ^ i) ^ a`. -/
theorem thetaChar_eq_apply_norm_pow (hQ : 2 ≤ Q) {r : ℕ} (hr : r ≠ 0) (a : ℕ)
    (hx : x ^ (Q - 1) = 1) (hz : z ^ (Q ^ r - 1) = 1) :
    T.thetaChar (Q ^ r - 1) (x ^ a) z =
      T.thetaChar (Q - 1) x (z ^ ∑ i ∈ Finset.range r, Q ^ i) ^ a := by
  have hQr : 2 ≤ Q ^ r := by
    calc 2 ≤ Q := hQ
      _ = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ r := Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.mpr hr)
  have hQr_sub : Q ^ r - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hQr
  have hTz := T.apply_eq_exp_pow_thetaExponent hQr_sub hz
  have h_geom : Q ^ r - 1 = (Q - 1) * ∑ i ∈ Finset.range r, Q ^ i := by
    rw [mul_comm, geom_sum_mul_of_one_le (by omega)]
  have hxa : (x ^ a) ^ (Q ^ r - 1) = 1 := by
    simp [pow_right_comm x a, h_geom, pow_mul, hx]
  rw [T.thetaChar_comm hQr_sub hxa hz, thetaChar_def,
    T.thetaChar_apply_pow hx hQr_sub h_geom hTz, map_pow]

/-- Raising the indexing root to a power raises the character to that power: for `n`-th roots of
unity `x` and `z`, `T.thetaChar n (x ^ a) z = T.thetaChar n x z ^ a`. -/
theorem thetaChar_pow_left (hn : n ≠ 0) (hx : x ^ n = 1) (hz : z ^ n = 1) (a : ℕ) :
    T.thetaChar n (x ^ a) z = T.thetaChar n x z ^ a := by
  rw [T.thetaChar_comm hn (by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]) hz, map_pow,
    T.thetaChar_comm hn hz hx]

end CommMonoid

/-! ### Restriction to a finite field

Let `F` be a finite field with `q` elements and `φ : F →+* K`. The units of `F` are `(q - 1)`-th
roots of unity, so every `a ∈ Fˣ` gives the character `θ_{φ a} ∘ φ` of `F`, with `n = q - 1`.
By `thetaChar_mul` this is a homomorphism from `Fˣ` to the characters of `F`, and for injective `T`
it is an isomorphism: this is the parametrisation `χ ↦ x_χ` of the characters of `F` by `Fˣ` that
Green's theory uses. -/

section FiniteField

variable {F K : Type*} [Field F] [Fintype F] [Field K] (T : MulChar K ℂ) (φ : F →+* K)

omit [Field K] in
/-- The image under a ring homomorphism of a unit `a` of a finite field `F` with `q` elements is a
`(q - 1)`-th root of unity. -/
theorem _root_.FiniteField.map_pow_card_sub_one_eq_one {K : Type*} [Semiring K] (φ : F →+* K)
    (a : Fˣ) : φ a ^ (Fintype.card F - 1) = 1 := by
  rw [← map_pow, _root_.FiniteField.pow_card_sub_one_eq_one _ a.ne_zero, map_one]

variable (F) in
/-- A finite field `F` has `Fintype.card F - 1 ≠ 0`. -/
theorem _root_.FiniteField.card_sub_one_ne_zero : Fintype.card F - 1 ≠ 0 :=
  Nat.sub_ne_zero_of_lt Fintype.one_lt_card

open _root_.FiniteField (map_pow_card_sub_one_eq_one card_sub_one_ne_zero)

/-- The homomorphism `a ↦ θ_{φ a} ∘ φ` from the units of a finite field `F` with `q` elements to the
characters of `F`, the characters `θ` taken with `n = q - 1`. -/
noncomputable def thetaCharRestrict : Fˣ →* MulChar F ℂ where
  toFun a := ofUnitHom ((T.thetaChar (Fintype.card F - 1) (φ a)).toUnitHom.comp (Units.map φ))
  map_one' := by
    refine MulChar.ext fun y ↦ ?_
    simp only [ofUnitHom_coe, MonoidHom.coe_comp, Function.comp_apply, coe_toUnitHom,
      Units.coe_map, Units.val_one, map_one, T.thetaChar_one (card_sub_one_ne_zero F)]
    exact (one_apply ((y.map (φ : F →* K)).isUnit)).trans (one_apply_coe y).symm
  map_mul' a b := by
    refine MulChar.ext fun y ↦ ?_
    simp only [ofUnitHom_coe, MonoidHom.coe_comp, Function.comp_apply, coe_toUnitHom,
      Units.coe_map, Units.val_mul, map_mul, mul_apply]
    exact T.thetaChar_mul (card_sub_one_ne_zero F) (map_pow_card_sub_one_eq_one φ a)
      (map_pow_card_sub_one_eq_one φ b) (map_pow_card_sub_one_eq_one φ y)

/-- The value of `T.thetaCharRestrict φ a` at `y` is `θ_{φ a} (φ y)`. -/
@[simp]
theorem thetaCharRestrict_apply (a : Fˣ) (y : F) :
    T.thetaCharRestrict φ a y = T.thetaChar (Fintype.card F - 1) (φ a) (φ y) := by
  by_cases hy : y = 0
  · simp [hy]
  · lift y to Fˣ using Ne.isUnit hy
    simp [thetaCharRestrict]

/-- For injective `T`, `a ↦ θ_{φ a} ∘ φ` is injective. -/
theorem thetaCharRestrict_injective (hT : Function.Injective T) :
    Function.Injective (T.thetaCharRestrict φ) := by
  classical
  -- If `θ_{φ a} = T ^ e` is trivial on `φ(Fˣ)`, then every `y ∈ Fˣ` has `y ^ e = 1`, so `q - 1`
  -- divides `e` and `T (φ a) = 1`.
  refine (injective_iff_map_eq_one _).2 fun a ha ↦ ?_
  have hT_one {w : K} (hw : T w = 1) : w = 1 := hT (hw.trans (map_one T).symm)
  -- Every unit `y` of `F` has `y ^ e = 1`, for `e` the exponent of `θ_{φ a}`.
  have h_pow (y : Fˣ) : y ^ T.thetaExponent (Fintype.card F - 1) (φ a) = 1 := by
    have hy : T.thetaCharRestrict φ a y = 1 := by rw [ha, one_apply_coe]
    have h_unit : φ y = ((y.map (φ : F →* K) : Kˣ) : K) := by
      rw [Units.coe_map, MonoidHom.coe_ofClass]
    rw [thetaCharRestrict_apply, thetaChar_def, h_unit, pow_apply_coe, ← map_pow] at hy
    exact Units.ext (φ.injective (by simpa using hT_one hy))
  have h_dvd : Fintype.card F - 1 ∣ T.thetaExponent (Fintype.card F - 1) (φ a) := by
    have h_exp := Monoid.exponent_dvd_of_forall_pow_eq_one h_pow
    rwa [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, Fintype.card_units] at h_exp
  have h_one : T (φ a) = 1 := by
    rw [T.apply_eq_exp_pow_thetaExponent (card_sub_one_ne_zero F) (map_pow_card_sub_one_eq_one φ a),
      ((Complex.isPrimitiveRoot_exp _ (card_sub_one_ne_zero F)).pow_eq_one_iff_dvd _).2 h_dvd]
  exact Units.val_eq_one.1 (φ.injective (by simpa using hT_one h_one))

/-- For injective `T`, the isomorphism `a ↦ θ_{φ a} ∘ φ` from the units of a finite field `F` onto
its characters; its inverse sends a character `χ` to the unit `x_χ` with `θ_{φ x_χ} ∘ φ = χ`. -/
noncomputable def thetaCharEquiv (hT : Function.Injective T) : Fˣ ≃* MulChar F ℂ :=
  have : NeZero (Monoid.exponent Fˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  -- `ℂ` has a primitive root of unity of every positive order, so `Fˣ` and its characters have
  -- the same number of elements.
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩, inferInstance⟩
  MulEquiv.ofBijective (T.thetaCharRestrict φ)
    ((T.thetaCharRestrict_injective φ hT).bijective_of_nat_card_le
      (card_eq_card_units_of_hasEnoughRootsOfUnity F ℂ).le)

/-- The isomorphism `T.thetaCharEquiv φ hT` is `T.thetaCharRestrict φ`. -/
@[simp]
theorem coe_thetaCharEquiv (hT : Function.Injective T) :
    ⇑(T.thetaCharEquiv φ hT) = T.thetaCharRestrict φ := by
  funext a
  rw [thetaCharEquiv, MulEquiv.ofBijective_apply]

/-- The unit `x_χ = (T.thetaCharEquiv φ hT).symm χ` names `χ`: `θ_{φ x_χ} (φ y) = χ y`. -/
@[simp]
theorem thetaChar_thetaCharEquiv_symm (hT : Function.Injective T) (χ : MulChar F ℂ) (y : F) :
    T.thetaChar (Fintype.card F - 1) (φ ((T.thetaCharEquiv φ hT).symm χ)) (φ y) = χ y := by
  rw [← thetaCharRestrict_apply, ← coe_thetaCharEquiv _ _ hT, MulEquiv.apply_symm_apply]

/-- **Orthogonality of the characters `θ_{φ a} ∘ φ`.** For injective `T` and `a, c ∈ Fˣ`, the
mean of `conj (θ_{φ a} (φ z)) θ_{φ c} (φ z)` over `z ∈ Fˣ` is `1` if `a = c` and `0` otherwise. -/
theorem expect_conj_mul_thetaCharRestrict [Fintype Fˣ] [DecidableEq Fˣ]
    (hT : Function.Injective T) (a c : Fˣ) :
    𝔼 z : Fˣ, conj (T.thetaCharRestrict φ a z) * T.thetaCharRestrict φ c z =
      if a = c then 1 else 0 := by
  set ψ := T.thetaCharRestrict φ
  have h_term (z : Fˣ) : conj (ψ a z) * ψ c z = ψ (a⁻¹ * c) z := by
    rw [map_mul, map_inv, mul_apply, ← star_apply', starRingEnd_apply]
  simp_rw [h_term]
  split_ifs with hac
  · simp [hac]
  -- `ψ (a⁻¹ * c)` is a nontrivial character of `F`, as `ψ` is injective, so it sums to `0` on `Fˣ`.
  have h_ne : (ψ (a⁻¹ * c)).toMonoidHom.comp (Units.coeHom F) ≠ 1 := by
    refine fun h ↦ hac (inv_mul_eq_one.1 ((T.thetaCharRestrict_injective φ hT).eq_iff.1 ?_))
    rw [map_one, eq_one_iff]
    exact fun z ↦ by
      simpa only [MonoidHom.comp_apply, Units.coeHom_apply, coe_toMonoidHom,
        MonoidHom.one_apply] using DFunLike.congr_fun h z
  have h_sum := sum_hom_units_eq_zero _ h_ne
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, coe_toMonoidHom] at h_sum
  rw [Finset.expect_eq_sum_div_card, h_sum, zero_div]

end FiniteField

end MulChar
