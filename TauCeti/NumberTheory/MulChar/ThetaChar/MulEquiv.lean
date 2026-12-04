/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.ThetaChar.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Parameterising multiplicative characters of a finite field by its units

Let `k` be a finite field, `K` a nontrivial commutative `k`-algebra, and `T : MulChar K ℂ` a
multiplicative character whose restriction to `kˣ` has trivial kernel
(`∀ a : kˣ, T (algebraMap k K a) = 1 → a = 1`). Sending a unit `a ∈ kˣ` to the restriction of
`T.thetaChar (|k| - 1) (algebraMap k K a)` to `k` defines a group homomorphism
`MulChar.thetaCharHom T : kˣ →* MulChar k ℂ`. When `T` has trivial kernel on `kˣ`, this
homomorphism is injective (`MulChar.thetaCharHom_injective`) and hence bijective
(`MulChar.thetaCharHom_bijective`) between finite groups of the same cardinality. Its inverse is
`MulChar.thetaCharMulEquiv T hT : MulChar k ℂ ≃* kˣ`, attaching to each multiplicative character `χ`
of `k` the unique unit `x_χ ∈ kˣ` whose `thetaChar` restricts to `χ` on `k`.

## Main definitions

* `MulChar.thetaCharHom`: the group homomorphism `kˣ →* MulChar k ℂ` sending `a` to
  `(T.thetaChar (|k| - 1) (algebraMap k K a)) ∘ algebraMap k K`.
* `MulChar.thetaCharMulEquiv`: the group isomorphism `MulChar k ℂ ≃* kˣ` inverse to
  `MulChar.thetaCharHom T`.

## Main results

* `MulChar.injOn_pow_natCard_units_eq_one`: a multiplicative character with trivial kernel on `kˣ`
  on a commutative `k`-domain `K` is injective on `{x : K | x ^ #kˣ = 1}`.
* `MulChar.eq_one_of_thetaChar_algebraMap_eq_one`: if `T.thetaChar (|k| - 1) (algebraMap k K a)`
  is trivial on `kˣ`, then `a = 1`.
* `MulChar.thetaCharHom_apply`:
  `T.thetaCharHom a y = T.thetaChar (|k| - 1) (algebraMap k K a) (algebraMap k K y)`.
* `MulChar.thetaCharHom_injective`, `MulChar.thetaCharHom_bijective`: injectivity and bijectivity
  of `MulChar.thetaCharHom T` when `T` has trivial kernel on `kˣ`.
* `MulChar.coe_thetaCharMulEquiv_symm`: `⇑(T.thetaCharMulEquiv hT).symm = ⇑T.thetaCharHom`.
* `MulChar.thetaCharHom_thetaCharMulEquiv`, `MulChar.thetaCharMulEquiv_thetaCharHom`: round-trip
  cancellation between `T.thetaCharHom` and `T.thetaCharMulEquiv hT`.
* `MulChar.thetaCharMulEquiv_symm_apply`: `(T.thetaCharMulEquiv hT).symm a y =
  T.thetaChar (|k| - 1) (algebraMap k K a) (algebraMap k K y)`.
* `MulChar.thetaChar_thetaCharMulEquiv`:
  `T.thetaChar (|k| - 1) (algebraMap k K (T.thetaCharMulEquiv hT χ)) (algebraMap k K y) = χ y`
  for every `y ∈ k`.
* `MulChar.thetaCharMulEquiv_pow_eq_one`: if `χ ^ m = 1`, then
  `(T.thetaCharMulEquiv hT χ : k) ^ m = 1`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), file `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.eq_one_of_thetaChar_algebraMap_eq_one`,
  `New.charName`, `New.thetaChar_charName`, `New.charName_pow_eq_one`), generalised from a globally
  faithful character `IsFaithfulMulChar K T` on an algebraically closed field to a character
  injective on `kˣ` on a nontrivial commutative `k`-algebra.
-/

public section

namespace MulChar

open TauCeti.FiniteField

/-- If a multiplicative character `T : MulChar K R` on a domain `K` over a finite field `k` has
trivial kernel on `kˣ`, then `T` is injective on `{x : K | x ^ #kˣ = 1}`. -/
theorem injOn_pow_natCard_units_eq_one {k K R : Type*} [Field k] [Finite k]
    [CommRing K] [IsDomain K] [Algebra k K] [CommMonoidWithZero R] (T : MulChar K R)
    (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) :
    Set.InjOn T {x : K | x ^ Nat.card kˣ = 1} := by
  intro x hx y hy hxy
  obtain ⟨u, rfl⟩ := pow_natCard_units_eq_one_iff_exists_unit.mp hx
  obtain ⟨v, rfl⟩ := pow_natCard_units_eq_one_iff_exists_unit.mp hy
  have huv : T (algebraMap k K (u * v⁻¹ : kˣ)) = 1 := by
    calc T (algebraMap k K (u * v⁻¹ : kˣ))
        = T (algebraMap k K u) * T (algebraMap k K (v⁻¹ : kˣ)) := by simp
      _ = T (algebraMap k K v) * T (algebraMap k K (v⁻¹ : kˣ)) := by rw [hxy]
      _ = T (algebraMap k K (v * v⁻¹ : k)) := by simp [← map_mul]
      _ = 1 := by simp
  exact congrArg (fun w : kˣ ↦ algebraMap k K w) (mul_inv_eq_one.mp (hT _ huv))

/-- If `T : MulChar K ℂ` has trivial kernel on `kˣ` and `a ∈ kˣ` satisfies
`T.thetaChar (|k| - 1) (algebraMap k K a) (algebraMap k K y) = 1` for all `y ∈ kˣ`, then `a = 1`. -/
theorem eq_one_of_thetaChar_algebraMap_eq_one {k K : Type*} [Field k] [Finite k]
    [CommRing K] [Algebra k K] (T : MulChar K ℂ)
    (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) {a : kˣ}
    (ha : ∀ y : kˣ,
      T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K y) = 1) :
    a = 1 := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact hT a (by rw [Subsingleton.elim (algebraMap k K a) 1, map_one])
  let S : MulChar k ℂ := T.compLocalHom (algebraMap k K)
  have hS : ∀ x : kˣ, S (algebraMap k k x) = 1 → x = 1 := fun x hx ↦ hT x (by simpa [S] using hx)
  have ha_pow : (a : k) ^ Nat.card kˣ = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
  have hKa_pow : (algebraMap k K a) ^ Nat.card kˣ = 1 := by
    rw [← map_pow, ha_pow, map_one]
  have h_exp :
      S.thetaExponent (Nat.card kˣ) a = T.thetaExponent (Nat.card kˣ) (algebraMap k K a) :=
    (S.thetaExponent_eq_iff ha_pow (T.thetaExponent_lt Nat.card_pos.ne' hKa_pow)).mpr
      (T.apply_eq_exp_pow_thetaExponent Nat.card_pos.ne' hKa_pow)
  have h := S.eq_of_forall_thetaChar_apply_eq
    (Units.coeHom k) Units.val_injective (S.injOn_pow_natCard_units_eq_one hS)
    ha_pow (one_pow _)
    (fun y ↦ by
      have hy : (Units.map (algebraMap k K : k →* K) y : K) = algebraMap k K y := rfl
      rw [Units.coeHom_apply, thetaChar_def, pow_apply_coe, h_exp,
        MulChar.compLocalHom_apply, ← hy, ← pow_apply_coe, ← thetaChar_def, hy,
        Nat.card_units, ha y, S.thetaChar_one (Nat.sub_ne_zero_of_lt Finite.one_lt_card),
        MulChar.one_apply y.isUnit])
  exact Units.val_injective h

section Nontrivial

variable {k K : Type*} [Field k] [Finite k] [CommRing K] [Nontrivial K] [Algebra k K]
  (T : MulChar K ℂ)

/-- For a character `T : MulChar K ℂ`, the group homomorphism `kˣ →* MulChar k ℂ` sending a unit
`a ∈ kˣ` to the restriction of `T.thetaChar (|k| - 1) (algebraMap k K a)` to `k`. -/
noncomputable def thetaCharHom : kˣ →* MulChar k ℂ :=
  MonoidHom.mk'
    (fun a ↦
      (T.thetaChar (Nat.card k - 1) (algebraMap k K a)).compLocalHom (algebraMap k K))
    (fun a b ↦ MulChar.ext fun y ↦ by
      simpa [MulChar.mul_apply, map_mul] using
        T.thetaChar_mul (Nat.sub_ne_zero_of_lt Finite.one_lt_card)
          (map_pow_card_sub_one_eq_one (algebraMap k K) a.ne_zero)
          (map_pow_card_sub_one_eq_one (algebraMap k K) b.ne_zero)
          (map_pow_card_sub_one_eq_one (algebraMap k K) y.ne_zero))

/-- Evaluating `T.thetaCharHom a` at `y ∈ k` gives
`T.thetaChar (|k| - 1) (algebraMap k K a) (algebraMap k K y)`. -/
@[simp]
theorem thetaCharHom_apply (a : kˣ) (y : k) :
    T.thetaCharHom a y =
      T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K y) := by
  simp [thetaCharHom]

/-- When `T : MulChar K ℂ` has trivial kernel on `kˣ`, `T.thetaCharHom` is injective. -/
theorem thetaCharHom_injective (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) :
    Function.Injective (T.thetaCharHom (k := k)) :=
  (injective_iff_map_eq_one _).mpr fun _ ha ↦
    T.eq_one_of_thetaChar_algebraMap_eq_one hT fun y ↦ by
      simpa [thetaCharHom_apply] using DFunLike.congr_fun ha (y : k)

/-- When `T : MulChar K ℂ` has trivial kernel on `kˣ`, `T.thetaCharHom` is bijective. -/
theorem thetaCharHom_bijective (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) :
    Function.Bijective (T.thetaCharHom (k := k)) := by
  have : NeZero (Monoid.exponent kˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact (T.thetaCharHom_injective hT).bijective_of_nat_card_le
    (MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity k ℂ).le

/-- For a character `T : MulChar K ℂ` with trivial kernel on `kˣ`, the group isomorphism
`MulChar k ℂ ≃* kˣ` inverse to `MulChar.thetaCharHom T`. -/
noncomputable def thetaCharMulEquiv (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) :
    MulChar k ℂ ≃* kˣ :=
  (MulEquiv.ofBijective (T.thetaCharHom (k := k)) (T.thetaCharHom_bijective hT)).symm

/-- The inverse of `T.thetaCharMulEquiv hT` coerces to `T.thetaCharHom`. -/
@[simp]
theorem coe_thetaCharMulEquiv_symm (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) :
    ⇑(T.thetaCharMulEquiv hT).symm = ⇑(T.thetaCharHom (k := k)) := by
  ext a
  rw [thetaCharMulEquiv, MulEquiv.symm_symm, MulEquiv.ofBijective_apply]

/-- Applying `T.thetaCharHom` after `T.thetaCharMulEquiv hT` recovers the character. -/
@[simp]
theorem thetaCharHom_thetaCharMulEquiv (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1)
    (χ : MulChar k ℂ) :
    T.thetaCharHom (T.thetaCharMulEquiv hT χ) = χ := by
  simpa only [coe_thetaCharMulEquiv_symm] using (T.thetaCharMulEquiv hT).symm_apply_apply χ

/-- Applying `T.thetaCharMulEquiv hT` after `T.thetaCharHom` recovers the unit. -/
@[simp]
theorem thetaCharMulEquiv_thetaCharHom (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1)
    (a : kˣ) :
    T.thetaCharMulEquiv hT (T.thetaCharHom a) = a := by
  simpa only [coe_thetaCharMulEquiv_symm] using (T.thetaCharMulEquiv hT).apply_symm_apply a

/-- Evaluating `(T.thetaCharMulEquiv hT).symm a` at `y ∈ k` gives
`T.thetaChar (|k| - 1) (algebraMap k K a) (algebraMap k K y)`. -/
theorem thetaCharMulEquiv_symm_apply (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1)
    (a : kˣ) (y : k) :
    (T.thetaCharMulEquiv hT).symm a y =
      T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K y) := by
  simp

/-- Every multiplicative character `χ` of `k` is the restriction of
`T.thetaChar (|k| - 1) (algebraMap k K (T.thetaCharMulEquiv hT χ))` to `k`. -/
@[simp]
theorem thetaChar_thetaCharMulEquiv (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1)
    (χ : MulChar k ℂ) (y : k) :
    T.thetaChar (Nat.card k - 1) (algebraMap k K (T.thetaCharMulEquiv hT χ)) (algebraMap k K y) =
      χ y := by
  rw [← T.thetaCharMulEquiv_symm_apply hT]
  exact DFunLike.congr_fun ((T.thetaCharMulEquiv hT).symm_apply_apply χ) y

/-- If `χ ^ m = 1`, then `(T.thetaCharMulEquiv hT χ : k) ^ m = 1`. -/
theorem thetaCharMulEquiv_pow_eq_one {T : MulChar K ℂ}
    (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1) {χ : MulChar k ℂ} {m : ℕ}
    (hχ : χ ^ m = 1) :
    ((T.thetaCharMulEquiv hT χ : kˣ) : k) ^ m = 1 := by
  simp [← Units.val_pow_eq_pow_val, ← map_pow, hχ]

end Nontrivial

end MulChar
