/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Basic
import TauCeti.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Semireal.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Fundamental units of number fields

For number fields whose only roots of unity are `1` and `-1`, a fundamental unit represents
every integral unit uniquely, up to sign, as an integral power. Every such field of unit rank
one, in particular every totally real quadratic field, has a fundamental unit. The exponent is
additive, and its parity detects whether a unit is a square up to sign.

## Main results

* `TauCeti.nonempty_fundamentalUnit_of_rank_eq_one`
  establishes existence in a number field of unit rank one with exactly two torsion units.
* `TauCeti.nonempty_fundamentalUnit`: existence in a real quadratic field.
* `TauCeti.FundamentalUnit.log`: the logarithm to the base of a fundamental unit, that is, the
  exponent of a unit relative to it.
* `TauCeti.FundamentalUnit.intCast_log_eq_zero_iff`: even exponents characterize squares up to sign.
-/

public section

open NumberField

namespace TauCeti

/-- A generator of the integral units of a field up to sign.

This models a fundamental unit of a number field whose only roots of unity are `1` and `-1`. -/
structure FundamentalUnit (F : Type*) [Field F] where
  /-- The generating unit. -/
  ε : (𝓞 F)ˣ
  /-- Every unit is uniquely represented, up to sign, by an integral power of the generator. -/
  rep : ∀ η : (𝓞 F)ˣ, ∃! m : ℤ, η = ε ^ m ∨ η = -(ε ^ m)

/-- A number field of unit rank one with exactly two torsion units has a fundamental unit. -/
theorem nonempty_fundamentalUnit_of_rank_eq_one (F : Type*) [Field F] [NumberField F]
    (hr : NumberField.Units.rank F = 1) (ht : NumberField.Units.torsionOrder F = 2) :
    Nonempty (FundamentalUnit F) := by
  classical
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
  refine ⟨⟨ε, fun η ↦ ?_⟩⟩
  obtain ⟨⟨ζ, e⟩, hx, hu⟩ := NumberField.Units.exist_unique_eq_mul_prod F η
  dsimp only at hx
  rw [hprod] at hx
  refine ⟨e i0, ?_, ?_⟩
  · rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two
      ht ζ with h | h
    · left; simpa [h] using hx
    · right; simpa [h] using hx
  · rintro n (hn | hn)
    · have := hu (1, fun _ ↦ n) (by simp [hprod, hn])
      exact congrArg (fun p ↦ p.2 i0) this
    · have := hu (⟨-1, neg_one_mem_torsion⟩, fun _ ↦ n) (by simp [hprod, hn])
      exact congrArg (fun p ↦ p.2 i0) this

/-- A real quadratic field has a fundamental unit. -/
theorem nonempty_fundamentalUnit (F : Type*) [Field F] [NumberField F] [IsTotallyReal F]
    (hF : Module.finrank ℚ F = 2) : Nonempty (FundamentalUnit F) :=
  nonempty_fundamentalUnit_of_rank_eq_one F
    (NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hF
      (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace F))))
    TauCeti.NumberField.Units.torsionOrder_eq_two_of_isSemireal

/-- The logarithm of a unit to the base of the given generator: the unique exponent expressing
the unit as a power of the generator, up to sign. -/
noncomputable def FundamentalUnit.log {F : Type*} [Field F] (S : FundamentalUnit F)
    (η : (𝓞 F)ˣ) : ℤ := (S.rep η).exists.choose

/-- Every unit is the chosen power of the generator, up to sign. -/
theorem FundamentalUnit.log_spec {F : Type*} [Field F] (S : FundamentalUnit F) (η : (𝓞 F)ˣ) :
    η = S.ε ^ S.log η ∨ η = -(S.ε ^ S.log η) := (S.rep η).exists.choose_spec

/-- Any signed representation of a unit gives its exponent. -/
theorem FundamentalUnit.log_eq {F : Type*} [Field F] (S : FundamentalUnit F) {η : (𝓞 F)ˣ} {m : ℤ}
    (h : η = S.ε ^ m ∨ η = -(S.ε ^ m)) : S.log η = m :=
  (S.rep η).unique (S.log_spec η) h

/-- The exponent of a product is the sum of the exponents. -/
@[simp]
theorem FundamentalUnit.log_mul {F : Type*} [Field F] (S : FundamentalUnit F) (a b : (𝓞 F)ˣ) :
    S.log (a * b) = S.log a + S.log b := by
  apply S.log_eq
  rw [zpow_add]
  exact TauCeti.mul_eq_mul_or_eq_neg_mul (S.log_spec a) (S.log_spec b)

/-- Negating a unit does not change its exponent. -/
@[simp]
theorem FundamentalUnit.log_neg {F : Type*} [Field F] (S : FundamentalUnit F) (a : (𝓞 F)ˣ) :
    S.log (-a) = S.log a := by
  apply S.log_eq
  rcases S.log_spec a with h | h
  · exact Or.inr (congrArg Neg.neg h)
  · exact Or.inl ((congrArg Neg.neg h).trans (neg_neg _))

/-- The exponent of the unit `1` is zero. -/
@[simp]
theorem FundamentalUnit.log_one {F : Type*} [Field F] (S : FundamentalUnit F) : S.log 1 = 0 :=
  S.log_eq (Or.inl (zpow_zero _).symm)

/-- The exponent of the fundamental unit itself is one. -/
@[simp]
theorem FundamentalUnit.log_ε {F : Type*} [Field F] (S : FundamentalUnit F) : S.log S.ε = 1 :=
  S.log_eq (Or.inl (zpow_one _).symm)

/-- The exponent of an integral power is the power times the exponent. -/
@[simp]
theorem FundamentalUnit.log_zpow {F : Type*} [Field F] (S : FundamentalUnit F)
    (b : (𝓞 F)ˣ) (m : ℤ) :
    S.log (b ^ m) = m * S.log b := by
  let q : (𝓞 F)ˣ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (S.log x))
      (fun x y ↦ congrArg Multiplicative.ofAdd (S.log_mul x y))
  have := congrArg Multiplicative.toAdd (map_zpow q b m)
  simpa [q] using this

/-- The exponent of a natural power is the power times the exponent. -/
@[simp]
theorem FundamentalUnit.log_pow {F : Type*} [Field F] (S : FundamentalUnit F)
    (b : (𝓞 F)ˣ) (n : ℕ) :
    S.log (b ^ n) = n * S.log b := by
  simpa only [zpow_natCast] using S.log_zpow b (n : ℤ)

/-- The exponent of an inverse is the negative of the exponent. -/
@[simp]
theorem FundamentalUnit.log_inv {F : Type*} [Field F] (S : FundamentalUnit F) (b : (𝓞 F)ˣ) :
    S.log b⁻¹ = -S.log b := by
  rw [← zpow_neg_one, S.log_zpow, neg_one_mul]

/-- The exponent of a quotient is the difference of the exponents. -/
@[simp]
theorem FundamentalUnit.log_div {F : Type*} [Field F] (S : FundamentalUnit F) (a b : (𝓞 F)ˣ) :
    S.log (a / b) = S.log a - S.log b := by
  simp only [div_eq_mul_inv, S.log_mul, S.log_inv, sub_eq_add_neg]

/-- The exponent is even exactly when the unit is a square up to sign. -/
theorem FundamentalUnit.intCast_log_eq_zero_iff {F : Type*} [Field F] (S : FundamentalUnit F)
    (η : (𝓞 F)ˣ) :
    (S.log η : ZMod 2) = 0 ↔ ∃ v : (𝓞 F)ˣ, η = v ^ 2 ∨ η = -v ^ 2 := by
  constructor
  · intro h
    have hd : (2 : ℤ) ∣ S.log η := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simpa using h)
    obtain ⟨t, ht⟩ := hd
    refine ⟨S.ε ^ t, ?_⟩
    have hp : S.ε ^ S.log η = (S.ε ^ t) ^ 2 := by
      rw [ht, ← zpow_natCast, ← zpow_mul, mul_comm]
      norm_num
    simpa [hp] using S.log_spec η
  · have htwo : (((2 : ℕ) : ℤ) : ZMod 2) = 0 := by decide
    rintro ⟨v, hv | hv⟩ <;>
      simp only [hv, S.log_neg, S.log_pow, Int.cast_mul, htwo, zero_mul]

/-- Taking an integral power up to sign multiplies the exponent. -/
theorem FundamentalUnit.log_eq_mul_of_eq_zpow_or_eq_neg_zpow {F : Type*} [Field F]
    (S : FundamentalUnit F) {a b : (𝓞 F)ˣ} {m : ℤ} (h : a = b ^ m ∨ a = -(b ^ m)) :
    S.log a = m * S.log b := by
  rcases h with rfl | rfl
  · exact S.log_zpow b m
  · rw [S.log_neg, S.log_zpow]

/-- A unit has odd exponent if the fundamental unit is an integral power of it up to sign. -/
theorem FundamentalUnit.intCast_log_eq_one {F : Type*} [Field F] (S : FundamentalUnit F)
    (ε : (𝓞 F)ˣ) (hε : ∃ m : ℤ, S.ε = ε ^ m ∨ S.ε = -(ε ^ m)) :
    (S.log ε : ZMod 2) = 1 := by
  obtain ⟨d, hd⟩ := hε
  have h := S.log_eq_mul_of_eq_zpow_or_eq_neg_zpow hd
  rw [S.log_ε] at h
  have hc := congrArg (fun z : ℤ ↦ (z : ZMod 2)) h
  simp only [Int.cast_one, Int.cast_mul] at hc
  exact (show ∀ x y : ZMod 2, (1 : ZMod 2) = x * y → y = 1 by decide) _ _ hc

end TauCeti
