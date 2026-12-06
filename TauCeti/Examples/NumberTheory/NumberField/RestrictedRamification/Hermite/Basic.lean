/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Examples.NumberTheory.NumberField.RestrictedRamification.Roots
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank

/-!
# Checks: Hermite's finiteness needs the degree bound

Hermite's theorem in the form
`TauCeti.RestrictedRamification.finite_unramifiedOutside_of_finrank_le` bounds the degree. The
bound is needed: for `S` the places of `ℚ` above `2` and `Ω` a separably closed field of
characteristic zero, the cyclotomic fields `ℚ(ζ_{2^(k+1)}) ⊆ Ω`, `k ∈ ℕ`, are pairwise distinct,
of degree `2^k`, and all unramified outside `S`. So infinitely many finite subextensions of `Ω`
are unramified outside `S`.
-/

public section

open IntermediateField IsDedekindDomain Module

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- **The degree bound in Hermite's theorem is needed.** Over a separably closed field of
characteristic zero, infinitely many finite subextensions of `Ω/ℚ`, the fields `ℚ(ζ_{2^(k+1)})`,
are unramified outside the places above `2`. -/
theorem infinite_setOf_unramifiedOutside_two [IsSepClosed Ω] :
    {L : IntermediateField ℚ Ω | FiniteDimensional ℚ L ∧
      ∀ v ∉ {v : HeightOneSpectrum (𝓞 ℚ) | (2 : 𝓞 ℚ) ∈ v.asIdeal},
        Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal}.Infinite := by
  choose ζ hζ using fun k : ℕ ↦ HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (2 ^ (k + 1))
  have hfin (k : ℕ) : FiniteDimensional ℚ ℚ⟮ζ k⟯ :=
    adjoin.finiteDimensional ((hζ k).isIntegral (by positivity)).tower_top
  refine Set.infinite_of_injective_forall_mem (f := fun k ↦ ℚ⟮ζ k⟯) (fun k l hkl ↦ ?_)
    fun k ↦ have := hfin k; ⟨this, le_maxUnramifiedOutside_iff.1
      (adjoin_simple_le_iff.2 (mem_maxUnramifiedOutside_two_of_pow_two_pow_eq_one _
        (hζ k).pow_eq_one))⟩
  have h := congrArg (fun L : IntermediateField ℚ Ω ↦ finrank ℚ L) hkl
  simp only [(hζ _).finrank_adjoin_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two,
    Nat.add_one_sub_one, mul_one] at h
  exact Nat.pow_right_injective le_rfl h

end TauCeti.Examples.RestrictedRamification
