module

public import TauCeti.NumberTheory.MulChar.ThetaChar

import TauCeti.NumberTheory.MulChar.Cyclic

/-!
# Naming multiplicative characters via root-indexed theta characters

Let `k` be a finite commutative group with zero (for example, any finite field), `K` a nontrivial
commutative monoid with zero, `f : k →*₀ K` a monoid-with-zero homomorphism, and
`T : MulChar K ℂ` a complex multiplicative character whose pullback `x ↦ T (f x)` has trivial
kernel on `kˣ` (which automatically forces `kˣ` to be cyclic, as a finite subgroup of `ℂˣ`).

Sending `a : kˣ` to the restriction of `T.thetaChar (Nat.card kˣ) (f a)` along `f` gives a group
isomorphism `kˣ ≃* MulChar k ℂ`. Its inverse `MulChar.charName` attaches to each multiplicative
character `χ : MulChar k ℂ` the unique unit `x_χ : kˣ` such that
`T.thetaChar (Nat.card kˣ) (f x_χ) (f y) = χ y` for all `y : k`.

## Main definitions

* `MulChar.charName`: the group isomorphism `MulChar k ℂ ≃* kˣ` inverse to
  `a ↦ (y ↦ T.thetaChar (Nat.card kˣ) (f a) (f y))`.

## Main results

* `MulChar.eq_one_of_thetaChar_comp_eq_one`: if `T.thetaChar (Nat.card kˣ) (f a)` is trivial on
  `f '' kˣ`, then `a = 1`.
* `MulChar.charName_symm_apply`: evaluation of `(T.charName f hT).symm a` at `y : k`.
* `MulChar.thetaChar_charName`: `T.thetaChar (Nat.card kˣ) (f (T.charName f hT χ)) (f y) = χ y`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/LocalGL/Green/TauFunctions.lean`
(`eq_one_of_thetaChar_algebraMap_eq_one`, `charName`, `thetaChar_charName`).
-/

public section

namespace MulChar

open Complex

variable {k K : Type*} [CommGroupWithZero k] [Finite k] [CommMonoidWithZero K]

/-- If `T ∘ f` has trivial kernel on `kˣ` and `T.thetaChar (Nat.card kˣ) (f a)` is trivial on
`f '' kˣ`, then `a = 1`. -/
theorem eq_one_of_thetaChar_comp_eq_one (T : MulChar K ℂ) (f : k →*₀ K)
    (hT : ∀ x : kˣ, T (f x) = 1 → x = 1) {a : kˣ}
    (h_triv : ∀ y : kˣ, T.thetaChar (Nat.card kˣ) (f a) (f y) = 1) : a = 1 := by
  let φ : kˣ →* ℂ := T.toMonoidHom.comp (f.toMonoidHom.comp (Units.coeHom k))
  have : IsCyclic kˣ :=
    isCyclic_of_injective_ringHom φ ((injective_iff_map_eq_one φ).mpr fun x hx ↦ hT x hx)
  have hcard : Nat.card kˣ ≠ 0 := Nat.card_pos.ne'
  have ha_pow : (f a) ^ Nat.card kˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
  set e : ℕ := T.thetaExponent (Nat.card kˣ) (f a)
  have h_pow (y : kˣ) : y ^ e = 1 := by
    apply hT
    rw [Units.val_pow_eq_pow_val, map_pow, map_pow]
    have hy := h_triv y
    rw [thetaChar_def] at hy
    simpa [Units.map] using (MulChar.pow_apply_coe T e (Units.map f.toMonoidHom y)).symm.trans hy
  have h_dvd : Nat.card kˣ ∣ e := by
    rw [← IsCyclic.exponent_eq_card]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one h_pow
  have h_prim : IsPrimitiveRoot (exp (2 * Real.pi * I / (Nat.card kˣ : ℕ))) (Nat.card kˣ) :=
    Complex.isPrimitiveRoot_exp _ hcard
  have hTa : T (f a) = 1 := by
    rw [T.apply_eq_exp_pow_thetaExponent hcard ha_pow]
    exact (h_prim.pow_eq_one_iff_dvd e).mpr h_dvd
  exact hT a hTa

/-- The group isomorphism `MulChar k ℂ ≃* kˣ` inverse to sending `a : kˣ` to the restriction of
`T.thetaChar (Nat.card kˣ) (f a)` along `f`. -/
noncomputable def charName [Nontrivial K] (T : MulChar K ℂ) (f : k →*₀ K)
    (hT : ∀ x : kˣ, T (f x) = 1 → x = 1) : MulChar k ℂ ≃* kˣ :=
  let R : kˣ →* MulChar k ℂ :=
    MonoidHom.mk'
      (fun a ↦
        { toFun := fun y ↦ T.thetaChar (Nat.card kˣ) (f a) (f y)
          map_one' := by simp
          map_mul' := fun x y ↦ by simp
          map_nonunit' := fun y hy ↦ by
            have hy0 : y = 0 := not_ne_iff.mp fun h ↦ hy (Ne.isUnit h)
            simp [hy0] })
      (fun a b ↦ MulChar.ext fun y ↦ by
        have hcard : Nat.card kˣ ≠ 0 := Nat.card_pos.ne'
        have hpow : ∀ u : kˣ, (f u) ^ Nat.card kˣ = 1 := fun u ↦ by
          rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]
        simpa [Units.val_mul, map_mul] using
          T.thetaChar_mul hcard (hpow a) (hpow b) (hpow y))
  MulEquiv.symm <| MulEquiv.ofBijective R <| by
    let φ : kˣ →* ℂ := T.toMonoidHom.comp (f.toMonoidHom.comp (Units.coeHom k))
    have : IsCyclic kˣ :=
      isCyclic_of_injective_ringHom φ ((injective_iff_map_eq_one φ).mpr fun x hx ↦ hT x hx)
    have h_inj : Function.Injective R :=
      (injective_iff_map_eq_one R).mpr fun a ha ↦
        T.eq_one_of_thetaChar_comp_eq_one f hT fun y ↦
          (DFunLike.congr_fun ha (y : k)).trans (MulChar.one_apply_coe y)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
    have e := MulChar.mulEquivRootsOfUnityOfGenerator (M := k) (R := ℂ) hg
    have : NeZero (Nat.card kˣ) := ⟨Nat.card_pos.ne'⟩
    have : Finite (MulChar k ℂ) := Finite.of_equiv _ e.symm.toEquiv
    have h_card : Nat.card (MulChar k ℂ) ≤ Nat.card kˣ := by
      rw [Nat.card_congr e.toEquiv, Complex.card_rootsOfUnity]
    exact h_inj.bijective_of_nat_card_le h_card

/-- Evaluation of the inverse of `MulChar.charName` on a unit `a : kˣ` and `y : k`. -/
@[simp]
theorem charName_symm_apply [Nontrivial K] (T : MulChar K ℂ) (f : k →*₀ K)
    (hT : ∀ x : kˣ, T (f x) = 1 → x = 1) (a : kˣ) (y : k) :
    (T.charName f hT).symm a y = T.thetaChar (Nat.card kˣ) (f a) (f y) := by
  rfl

/-- Characteristic property of `MulChar.charName`: restricting
`T.thetaChar (Nat.card kˣ) (f (T.charName f hT χ))` along `f` recovers `χ`. -/
@[simp]
theorem thetaChar_charName [Nontrivial K] (T : MulChar K ℂ) (f : k →*₀ K)
    (hT : ∀ x : kˣ, T (f x) = 1 → x = 1) (χ : MulChar k ℂ) (y : k) :
    T.thetaChar (Nat.card kˣ) (f (T.charName f hT χ)) (f y) = χ y := by
  rw [← charName_symm_apply T f hT, MulEquiv.symm_apply_apply]

end MulChar

end
