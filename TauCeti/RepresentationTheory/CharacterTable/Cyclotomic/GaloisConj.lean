/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.PowerTwist
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.Cyclotomic.Aut

/-!
# Galois conjugate irreducible characters

Two irreducible characters `χ` and `ψ` of a finite group `G` are **Galois conjugate** when
`ψ(g) = χ(g ^ n)` for all `g`, with `n` prime to the exponent `e` of `G`. The definition only uses
the power maps of `G`, but over an algebraically closed field of characteristic zero its classes
are the orbits of the cyclotomic Galois group `Gal(ℚ(ζ_e)/ℚ)` on the irreducible characters, for
the action `IsPrimitiveRoot.cyclotomicIrreducibleCharacterAction`.

## Main definitions

* `TauCeti.galoisConjSetoid k G`: Galois conjugacy of irreducible characters of `G` over `k`.

## Main results

* `TauCeti.galoisConjSetoid_iff_exists_cyclotomicIrreducibleCharacterAction`: two irreducible
  characters are Galois conjugate exactly when the Galois group of a normal extension of `ℚ`
  containing the requisite roots of unity carries one to the other.

## References

* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Chapters 6 and 9.
-/

public section

namespace TauCeti

section Setoid

variable (k G : Type*) [Field k] [Group G]

/-- **Galois conjugacy of irreducible characters**: `χ` is related to `ψ` when `ψ(g) = χ(g ^ n)`
for all `g`, for some `n` prime to the exponent of the group. -/
def galoisConjSetoid : Setoid (irreducibleCharacters k G) where
  r χ ψ := ∃ n : ℕ, n.Coprime (Monoid.exponent G) ∧ ∀ g, (ψ : G → k) g = (χ : G → k) (g ^ n)
  iseqv := by
    refine ⟨fun χ ↦ ⟨1, Nat.coprime_one_left _, fun g ↦ by rw [pow_one]⟩, ?_, ?_⟩
    · rintro χ ψ ⟨n, hn, h⟩
      -- The inverse of `n` modulo the exponent undoes the power.
      have hm := ZMod.mul_val_inv_modEq_one hn
      rw [mul_comm] at hm
      refine ⟨((n : ZMod (Monoid.exponent G))⁻¹).val, Nat.coprime_of_mul_modEq_one n hm,
        fun g ↦ ?_⟩
      rw [h, ← pow_mul, pow_eq_pow_of_modEq hm (Monoid.pow_exponent_eq_one g), pow_one]
    · rintro χ ψ θ ⟨n, hn, h⟩ ⟨m, hm, h'⟩
      exact ⟨m * n, hm.mul_left hn, fun g ↦ by rw [h', h, pow_mul]⟩

variable {k G}

/-- Unfolds `TauCeti.galoisConjSetoid`. -/
theorem galoisConjSetoid_iff {χ ψ : irreducibleCharacters k G} :
    galoisConjSetoid k G χ ψ ↔
      ∃ n : ℕ, n.Coprime (Monoid.exponent G) ∧ ∀ g, (ψ : G → k) g = (χ : G → k) (g ^ n) :=
  Iff.rfl

end Setoid

section PowEquiv

variable {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] {n : ℕ}

/-- An irreducible character is Galois conjugate to its twists by power maps. -/
theorem galoisConjSetoid_powEquivIrreducibleCharacters (hn : n.Coprime (Monoid.exponent G))
    (χ : irreducibleCharacters k G) :
    galoisConjSetoid k G χ (powEquivIrreducibleCharacters hn χ) :=
  ⟨n, hn, powEquivIrreducibleCharacters_apply hn χ⟩

end PowEquiv

/-- **Galois conjugacy is the orbit relation of the cyclotomic Galois group.** Let `K` be a
normal extension of `ℚ` containing a primitive `n`-th root of unity, such as the `n`-th cyclotomic
field, with `n` a multiple of the exponent of the finite group `G`. Two irreducible characters of
`G` over an algebraically closed extension `L` of `K` are Galois conjugate exactly when some
automorphism of `K` carries the first to the second. -/
theorem galoisConjSetoid_iff_exists_cyclotomicIrreducibleCharacterAction
    {K L G : Type*} [Field K] [Field L] [Algebra K L] [CharZero K] [Normal ℚ K]
    [Group G] [Finite G] [IsAlgClosed L] {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) {χ ψ : irreducibleCharacters L G} :
    galoisConjSetoid L G χ ψ ↔
      ∃ σ : Gal(K/ℚ), hζ.cyclotomicIrreducibleCharacterAction hG σ χ = ψ := by
  constructor
  · rintro ⟨m, hm, h⟩
    -- Lift the exponent to a unit modulo `n`, and the unit to an automorphism.
    obtain ⟨a, ha, ham⟩ := hm.exists_coprime_modEq (NeZero.ne n)
    obtain ⟨σ, hσ⟩ := hζ.autToPow_surjective
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)) (ZMod.unitOfCoprime a ha)
    refine ⟨σ, Subtype.ext <| funext fun g ↦ ?_⟩
    rw [IsPrimitiveRoot.cyclotomicIrreducibleCharacterAction_apply, h, hσ,
      ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact congrArg _ (pow_eq_pow_of_modEq (((Nat.mod_modEq a n).of_dvd hG).trans ham)
      (Monoid.pow_exponent_eq_one g))
  · rintro ⟨σ, rfl⟩
    exact ⟨_, (ZMod.val_coe_unit_coprime _).coprime_dvd_right hG,
      IsPrimitiveRoot.cyclotomicIrreducibleCharacterAction_apply hζ hG σ χ⟩

end TauCeti
