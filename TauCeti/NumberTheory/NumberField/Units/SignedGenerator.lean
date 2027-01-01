/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.NumberTheory.NumberField.Units.Basic
import TauCeti.Algebra.BigOperators.Group.SignedProd

/-!
# Generators of units up to sign

A signed generator of the integral units of a field represents every unit uniquely, up to sign,
as an integral power. Every totally real quadratic field has such a generator. The exponent is
additive, and its parity detects whether a unit is a square up to sign.

## Main results

* `TauCeti.exists_unit_forall_eq_zpow_or_neg_zpow`: existence in a real quadratic field.
* `TauCeti.SignedGen.exp`: the exponent relative to a signed generator.
* `TauCeti.SignedGen.parity_eq_zero_iff`: even exponents characterize squares up to sign.
-/

public section

open NumberField

namespace TauCeti

/-- A generator of the integral units of a field up to sign. -/
structure SignedGen (F : Type*) [Field F] where
  /-- The generating unit. -/
  ε : (𝓞 F)ˣ
  /-- Every unit is uniquely represented, up to sign, by an integral power of the generator. -/
  rep : ∀ η : (𝓞 F)ˣ, ∃! m : ℤ, η = ε ^ m ∨ η = -(ε ^ m)

/-- A real quadratic field has a generator of its integral units up to sign. -/
theorem nonempty_signedGen (F : Type*) [Field F] [NumberField F] [IsTotallyReal F]
    (hF : Module.finrank ℚ F = 2) : Nonempty (SignedGen F) := by
  classical
  have hr : NumberField.Units.rank F = 1 := by
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, ← IsTotallyReal.finrank, hF]
  let i0 : Fin (NumberField.Units.rank F) := ⟨0, by omega⟩
  have hall : ∀ j : Fin (NumberField.Units.rank F), j = i0 := by
    intro j
    apply Fin.ext
    have := j.isLt
    dsimp [i0]
    omega
  let ε := NumberField.Units.fundSystem F i0
  have hprod (e : Fin (NumberField.Units.rank F) → ℤ) :
      ∏ j, NumberField.Units.fundSystem F j ^ e j = ε ^ e i0 :=
    Fintype.prod_eq_single i0 fun j hj ↦ (hj (hall j)).elim
  have hneg : (-1 : (𝓞 F)ˣ) ∈ NumberField.Units.torsion F := by
    -- The torsion subgroup consists of the elements of finite order.
    change IsOfFinOrder (-1 : (𝓞 F)ˣ)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by ext; simp⟩
  refine ⟨⟨ε, fun η ↦ ?_⟩⟩
  obtain ⟨⟨ζ, e⟩, hx, hu⟩ := NumberField.Units.exist_unique_eq_mul_prod F η
  have : IsSemireal F := TauCeti.NumberField.Units.isSemireal_of_isTotallyReal F
  dsimp only at hx
  rw [hprod] at hx
  refine ⟨e i0, ?_, ?_⟩
  · rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isSemireal ζ with h | h
    · left; simpa [h] using hx
    · right; simpa [h] using hx
  · rintro n (hn | hn)
    · have := hu (1, fun _ ↦ n) (by simp [hprod, hn])
      exact congrArg (fun p ↦ p.2 i0) this
    · have := hu (⟨-1, hneg⟩, fun _ ↦ n) (by simp [hprod, hn])
      exact congrArg (fun p ↦ p.2 i0) this

/-- The unique exponent expressing a unit as a power of the given generator, up to sign. -/
noncomputable def SignedGen.exp {F : Type*} [Field F] (S : SignedGen F)
    (η : (𝓞 F)ˣ) : ℤ := (S.rep η).exists.choose

/-- Every unit is the chosen power of the generator, up to sign. -/
theorem SignedGen.exp_spec {F : Type*} [Field F] (S : SignedGen F) (η : (𝓞 F)ˣ) :
    η = S.ε ^ S.exp η ∨ η = -(S.ε ^ S.exp η) := (S.rep η).exists.choose_spec

/-- Any signed representation of a unit gives its exponent. -/
theorem SignedGen.exp_eq {F : Type*} [Field F] (S : SignedGen F) {η : (𝓞 F)ˣ} {m : ℤ}
    (h : η = S.ε ^ m ∨ η = -(S.ε ^ m)) : S.exp η = m :=
  (S.rep η).unique (S.exp_spec η) h

/-- The exponent of a product is the sum of the exponents. -/
theorem SignedGen.exp_mul {F : Type*} [Field F] (S : SignedGen F) (a b : (𝓞 F)ˣ) :
    S.exp (a * b) = S.exp a + S.exp b := by
  apply S.exp_eq
  rw [zpow_add]
  exact TauCeti.mul_eq_mul_or_eq_neg_mul (S.exp_spec a) (S.exp_spec b)

/-- Negating a unit does not change its exponent. -/
theorem SignedGen.exp_neg {F : Type*} [Field F] (S : SignedGen F) (a : (𝓞 F)ˣ) :
    S.exp (-a) = S.exp a := by
  apply S.exp_eq
  have key (x a : (𝓞 F)ˣ) (ha : a = x ∨ a = -x) : -a = x ∨ -a = -x := by
    rcases ha with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  exact key _ _ (S.exp_spec a)

/-- The exponent of a power of the generator is that power. -/
theorem SignedGen.exp_zpow_gen {F : Type*} [Field F] (S : SignedGen F) (m : ℤ) :
    S.exp (S.ε ^ m) = m := S.exp_eq (Or.inl rfl)

/-- The exponent is even exactly when the unit is a square up to sign. -/
theorem SignedGen.parity_eq_zero_iff {F : Type*} [Field F] (S : SignedGen F)
    (η : (𝓞 F)ˣ) :
    (S.exp η : ZMod 2) = 0 ↔ ∃ v : (𝓞 F)ˣ, η = v ^ 2 ∨ η = -v ^ 2 := by
  constructor
  · intro h
    have hd : (2 : ℤ) ∣ S.exp η := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simpa using h)
    obtain ⟨t, ht⟩ := hd
    refine ⟨S.ε ^ t, ?_⟩
    have hp : S.ε ^ S.exp η = (S.ε ^ t) ^ 2 := by
      rw [ht, ← zpow_natCast, ← zpow_mul, mul_comm]
      norm_num
    simpa [hp] using S.exp_spec η
  · rintro ⟨v, hv | hv⟩
    · rw [hv, sq, S.exp_mul]
      simp only [Int.cast_add]
      exact CharTwo.add_self_eq_zero _
    · rw [hv, S.exp_neg, sq, S.exp_mul]
      simp only [Int.cast_add]
      exact CharTwo.add_self_eq_zero _

/-- Taking an integral power up to sign multiplies the exponent. -/
theorem SignedGen.exp_signed_zpow {F : Type*} [Field F] (S : SignedGen F)
    {a b : (𝓞 F)ˣ} {m : ℤ} (h : a = b ^ m ∨ a = -(b ^ m)) :
    S.exp a = m * S.exp b := by
  let q : (𝓞 F)ˣ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (S.exp x))
    (fun x y ↦ congrArg Multiplicative.ofAdd (S.exp_mul x y))
  have hq : S.exp (b ^ m) = m * S.exp b := by
    have := congrArg Multiplicative.toAdd (map_zpow q b m)
    simpa [q] using this
  rcases h with rfl | rfl
  · exact hq
  · rw [S.exp_neg, hq]

/-- Another generator up to sign has odd exponent. -/
theorem SignedGen.parity_generator_eq_one {F : Type*} [Field F] (S : SignedGen F)
    (ε : (𝓞 F)ˣ) (hε : ∃ m : ℤ, S.ε = ε ^ m ∨ S.ε = -(ε ^ m)) :
    (S.exp ε : ZMod 2) = 1 := by
  obtain ⟨d, hd⟩ := hε
  have h := S.exp_signed_zpow hd
  have h1 : S.exp S.ε = 1 := by simpa using S.exp_zpow_gen 1
  rw [h1] at h
  have hc := congrArg (fun z : ℤ ↦ (z : ZMod 2)) h
  simp only [Int.cast_one, Int.cast_mul] at hc
  exact (show ∀ x y : ZMod 2, (1 : ZMod 2) = x * y → y = 1 by decide) _ _ hc

/-- A totally real quadratic field has a unit such that every integral unit is a unique integral
power of it, up to sign. -/
theorem exists_unit_forall_eq_zpow_or_neg_zpow (F : Type*) [Field F] [NumberField F]
    [IsTotallyReal F] (hF : Module.finrank ℚ F = 2) :
    ∃ ε : (𝓞 F)ˣ, ∀ η : (𝓞 F)ˣ, ∃! m : ℤ, η = ε ^ m ∨ η = -(ε ^ m) := by
  obtain ⟨S⟩ := nonempty_signedGen F hF
  exact ⟨S.ε, S.rep⟩

end TauCeti
