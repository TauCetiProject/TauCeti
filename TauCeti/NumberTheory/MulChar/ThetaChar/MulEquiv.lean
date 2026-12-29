/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.LiftNorm
public import TauCeti.NumberTheory.MulChar.ThetaChar.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.GroupWithZero.Units.MapPowCard
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.NumberTheory.MulChar.Basic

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
of `k` the unique unit `x_χ ∈ kˣ` whose `thetaChar` restricts to `χ` on `k`. Along a finite-field
extension `k ⊆ k'`, base change of `thetaCharHom` corresponds to lifting characters through the
field norm (`MulChar.thetaCharHom_algebraMap_eq_liftNorm`).

## Main definitions

* `MulChar.thetaCharHom`: the group homomorphism `kˣ →* MulChar k ℂ` sending `a` to
  `(T.thetaChar (|k| - 1) (algebraMap k K a)) ∘ algebraMap k K`.
* `MulChar.thetaCharMulEquiv`: the group isomorphism `MulChar k ℂ ≃* kˣ` inverse to
  `MulChar.thetaCharHom T`.

## Main results

* `MulChar.eq_one_of_thetaChar_algebraMap_eq_one`: if `T.thetaChar (|k| - 1) (algebraMap k K a)`
  is trivial on `kˣ`, then `a = 1`.
* `MulChar.eq_one_of_injOn_rootsOfUnity`: a character `T` injective on the `(|k| - 1)`-th roots of
  unity has trivial kernel on `kˣ`.
* `MulChar.thetaCharHom_apply`:
  `T.thetaCharHom a y = T.thetaChar (|k| - 1) (algebraMap k K a) (algebraMap k K y)`.
* `MulChar.thetaCharHom_comm`: `T.thetaCharHom a b = T.thetaCharHom b a` for `a, b ∈ kˣ`.
* `MulChar.expect_conj_thetaCharHom_mul_thetaCharHom`: the characters `T.thetaCharHom a` of `kˣ` are
  orthonormal if `T` is injective on the `(|k| - 1)`-th roots of unity.
* `MulChar.thetaCharHom_injective`, `MulChar.thetaCharHom_bijective`: injectivity and bijectivity
  of `MulChar.thetaCharHom T` when `T` has trivial kernel on `kˣ`.
* `MulChar.coe_thetaCharMulEquiv_symm`: `⇑(T.thetaCharMulEquiv hT).symm = ⇑T.thetaCharHom`.
* `MulChar.thetaCharHom_thetaCharMulEquiv`: `T.thetaCharHom (T.thetaCharMulEquiv hT χ) = χ`.
* `MulChar.thetaChar_thetaCharMulEquiv`:
  `T.thetaChar (|k| - 1) (algebraMap k K (T.thetaCharMulEquiv hT χ)) (algebraMap k K y) = χ y`
  for every `y ∈ k`.
* `MulChar.thetaCharHom_smul_apply`, `MulChar.thetaCharHom_prod_smul_apply`: for a finite
  extension `L / k` and `σ ∈ Gal(L/k)`, `T.thetaCharHom (σ • u) z = T.thetaCharHom u (σ z)`, and
  the same for products of conjugates.
* `MulChar.thetaCharHom_algebraMap_eq_liftNorm`: along a finite-field extension `k ⊆ k'`,
  `T.thetaCharHom (Units.map (algebraMap k k').toMonoidHom a)` equals
  `(T.thetaCharHom a).liftNorm k'`.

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
  have hS_inj : Function.Injective S :=
    MulChar.injective_iff_injective_toUnitHom.mpr <|
      (injective_iff_map_eq_one S.toUnitHom).mpr fun x hx ↦
        hT x (by simpa [S, MulChar.coe_toUnitHom] using congrArg Units.val hx)
  have ha_pow : (a : k) ^ Nat.card kˣ = 1 :=
    (Units.coeHom k).apply_pow_eq_one_of_card_eq rfl a
  have h := S.eq_of_forall_thetaChar_apply_eq
    (Units.coeHom k) Units.val_injective hS_inj.injOn
    ha_pow (one_pow _)
    (fun y ↦ by
      simp [S, Nat.card_units, ha y, Nat.sub_ne_zero_of_lt Finite.one_lt_card])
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
          (Units.map_val_pow_natCard_sub_one (algebraMap k K) a)
          (Units.map_val_pow_natCard_sub_one (algebraMap k K) b)
          (Units.map_val_pow_natCard_sub_one (algebraMap k K) y))

/-- Evaluating `T.thetaCharHom a` at `y ∈ k` gives
`T.thetaChar (|k| - 1) (algebraMap k K a) (algebraMap k K y)`. -/
@[simp]
theorem thetaCharHom_apply (a : kˣ) (y : k) :
    T.thetaCharHom a y =
      T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K y) := by
  simp [thetaCharHom]

/-- The characters `θ_a = T.thetaCharHom a` of `kˣ` satisfy `θ_a(b) = θ_b(a)`. -/
theorem thetaCharHom_comm (a b : kˣ) : T.thetaCharHom a (b : k) = T.thetaCharHom b (a : k) := by
  simpa only [thetaCharHom_apply] using
    T.thetaChar_comm (Nat.sub_ne_zero_of_lt Finite.one_lt_card)
      (Units.map_val_pow_natCard_sub_one (algebraMap k K) a)
      (Units.map_val_pow_natCard_sub_one (algebraMap k K) b)

omit [Finite k] in
variable {T} in
/-- A character `T : MulChar K ℂ` injective on the `(|k| - 1)`-th roots of unity has trivial
kernel on `kˣ`. -/
theorem eq_one_of_injOn_rootsOfUnity (hT : Set.InjOn T {x | x ^ (Nat.card k - 1) = 1}) (x : kˣ)
    (hx : T (algebraMap k K x) = 1) : x = 1 := by
  let f : kˣ →* K := (algebraMap k K : k →* K).comp (Units.coeHom k)
  have hf_sub : Set.range f ⊆ {x : K | x ^ (Nat.card k - 1) = 1} :=
    Set.range_subset_iff.mpr (Units.map_val_pow_natCard_sub_one (algebraMap k K))
  exact (injective_iff_map_eq_one (T.toMonoidHom.comp f)).mp
    ((Set.InjOn.injective_iff _ hT hf_sub).mpr
      ((algebraMap k K).injective.comp Units.val_injective)) x hx

open scoped BigOperators ComplexConjugate in
/-- The characters `θ_a = T.thetaCharHom a` of `kˣ` are orthonormal, if `T` is injective on the
`(|k| - 1)`-th roots of unity. -/
theorem expect_conj_thetaCharHom_mul_thetaCharHom [Fintype kˣ]
    (hT : Set.InjOn T {x | x ^ (Nat.card k - 1) = 1}) (a b : kˣ) [Decidable (a = b)] :
    𝔼 y : kˣ, conj (T.thetaCharHom a (y : k)) * T.thetaCharHom b (y : k) =
      if a = b then 1 else 0 := by
  classical
  have := T.expect_units_conj_thetaChar_mul_thetaChar (algebraMap k K : k →* K)
    (algebraMap k K).injective hT (Units.map_val_pow_natCard_sub_one (algebraMap k K) a)
    (Units.map_val_pow_natCard_sub_one (algebraMap k K) b)
  simpa [Units.ext_iff] using this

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

/-- Applying `T.thetaCharHom` to `T.thetaCharMulEquiv hT χ` recovers `χ`. -/
@[simp]
theorem thetaCharHom_thetaCharMulEquiv (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1)
    (χ : MulChar k ℂ) :
    T.thetaCharHom (T.thetaCharMulEquiv hT χ) = χ := by
  rw [← T.coe_thetaCharMulEquiv_symm hT]
  exact (T.thetaCharMulEquiv hT).symm_apply_apply χ

/-- Every multiplicative character `χ` of `k` is the restriction of
`T.thetaChar (|k| - 1) (algebraMap k K (T.thetaCharMulEquiv hT χ))` to `k`. -/
@[simp]
theorem thetaChar_thetaCharMulEquiv (hT : ∀ x : kˣ, T (algebraMap k K x) = 1 → x = 1)
    (χ : MulChar k ℂ) (y : k) :
    T.thetaChar (Nat.card k - 1) (algebraMap k K (T.thetaCharMulEquiv hT χ)) (algebraMap k K y) =
      χ y := by
  rw [← T.thetaCharHom_apply]
  exact DFunLike.congr_fun
    (by simpa only [coe_thetaCharMulEquiv_symm] using (T.thetaCharMulEquiv hT).symm_apply_apply χ)
    y

/-- Base change of `MulChar.thetaCharHom` along an extension `k ⊆ k'` of finite fields equals
lifting the character through the field norm (`MulChar.liftNorm`). -/
theorem thetaCharHom_algebraMap_eq_liftNorm {k' : Type*} [Field k'] [Finite k']
    [Algebra k k'] [Algebra k' K] [IsScalarTower k k' K] (a : kˣ) :
    T.thetaCharHom (k := k') (Units.map (algebraMap k k').toMonoidHom a) =
      (T.thetaCharHom (k := k) a).liftNorm k' := by
  classical
  let _ := Fintype.ofFinite k; let _ := Fintype.ofFinite k'
  have : Module.Finite k k' := Module.Finite.of_finite
  ext y
  rw [MulChar.liftNorm_apply_coe, thetaCharHom_apply, thetaCharHom_apply]
  have hq : 2 ≤ Nat.card k := Finite.one_lt_card
  have hr : Module.finrank k k' ≠ 0 := Module.finrank_pos.ne'
  have hcard : Nat.card k' = Nat.card k ^ Module.finrank k k' := by
    simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := k) (V := k')
  have ha : (algebraMap k K (a : k)) ^ (Nat.card k - 1) = 1 :=
    Units.map_val_pow_natCard_sub_one _ a
  have hy_pow : (algebraMap k' K (y : k')) ^ (Nat.card k ^ Module.finrank k k' - 1) = 1 := by
    rw [← hcard, Units.map_val_pow_natCard_sub_one]
  have hstep := T.thetaChar_eq_apply_norm_pow hq hr 1 ha hy_pow
  rw [pow_one, pow_one] at hstep
  have hnorm_K :
      algebraMap k K (Algebra.norm k (y : k')) =
        algebraMap k' K (y : k') ^ ∑ i ∈ Finset.range (Module.finrank k k'), Nat.card k ^ i := by
    rw [IsScalarTower.algebraMap_apply k k' K, FiniteField.algebraMap_norm_eq_pow_sum k k' (y : k'),
      map_pow]
  have ha_K : algebraMap k' K (algebraMap k k' (a : k)) = algebraMap k K (a : k) :=
    (IsScalarTower.algebraMap_apply k k' K a).symm
  have hstep' :
      T.thetaChar (Nat.card k' - 1) (algebraMap k K a) (algebraMap k' K (y : k')) =
        T.thetaChar (Nat.card k - 1) (algebraMap k K a)
          (algebraMap k K (Algebra.norm k (y : k'))) := by
    rw [hcard, hstep, ← hnorm_K]
  simpa [ha_K] using hstep'

end Nontrivial

section Galois

variable {k L K : Type*} [Field k] [Finite k] [Field L] [Finite L] [Algebra k L] [CommRing K]
  [Nontrivial K] [Algebra L K] (T : MulChar K ℂ)

/-- The characters `θ_u = T.thetaCharHom u` of `Lˣ` satisfy `θ_{σ u}(z) = θ_u(σ z)` for `σ` in
the Galois group of `L / k`, since `σ` is a power map. -/
theorem thetaCharHom_smul_apply (σ : Gal(L/k)) (u : Lˣ) (z : L) :
    T.thetaCharHom (σ • u) z = T.thetaCharHom u (σ z) := by
  let _ := Fintype.ofFinite k
  obtain ⟨i, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L).surjective σ
  have h (x : L) : (FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ (i : ℕ)) x =
      x ^ Fintype.card k ^ (i : ℕ) := by
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  have hu : FiniteField.frobeniusAlgEquivOfAlgebraic k L ^ (i : ℕ) • u =
      u ^ Fintype.card k ^ (i : ℕ) := by
    rw [Units.ext_iff, AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass, h,
      Units.val_pow_eq_pow_val]
  rw [hu, h, map_pow, map_pow, MulChar.pow_apply' _ (pow_ne_zero _ Fintype.card_ne_zero)]

/-- For a product `v = ∏ σ ∈ S, σ u` of Galois conjugates of `u` and a unit `z`,
`θ_v(z) = θ_u(∏ σ ∈ S, σ z)`. (For `z = 0` and `S = ∅` the two sides are `0` and `1`.) -/
theorem thetaCharHom_prod_smul_apply (S : Finset Gal(L/k)) (u z : Lˣ) :
    T.thetaCharHom (∏ σ ∈ S, σ • u) (z : L) = T.thetaCharHom u (∏ σ ∈ S, σ (z : L)) := by
  classical
  rw [map_prod, map_prod]
  induction S using Finset.induction_on with
  | empty => simp
  | insert σ S hσ ih =>
    rw [Finset.prod_insert hσ, Finset.prod_insert hσ, MulChar.mul_apply, ih,
      thetaCharHom_smul_apply]

end Galois

end MulChar
