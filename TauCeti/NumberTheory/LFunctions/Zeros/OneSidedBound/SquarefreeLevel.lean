/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SplitPrimes
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.NumberField.Unramified.PrincipalIdeal

/-!
# Squarefree level ideals in the cyclotomic host

The rational primes chosen for the level split completely in the host. In particular, the
principal ideal of a product of distinct such primes is squarefree. This is the arithmetic
input for separating the residue places of a level factor from their conjugates when the
factor times its conjugate is the rational level. The level and splitting convention is
that of `New.Data.levelPlaces` in `New/UpperBound/Objects/Rows.lean` and
`New.Parameters.q_eq_of_modEq_one` in `New/Derivatives/Field/WeilData.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`).
-/

public section

open Complex Ideal IntermediateField NumberField

namespace TauCeti.OneSidedBound.Parameters

/-- A squarefree rational level whose prime factors are `1` modulo `q₂(s)` generates a
squarefree ideal in the actual cyclotomic host. Congruence modulo `q₂(s)²` is not needed. -/
theorem squarefree_span_natCast_of_level_modEq_one (P : Parameters) (s : ℕ) {M : ℕ}
    (hM : Squarefree M) (hlevel : ∀ p ∈ M.primeFactors, p ≡ 1 [MOD P.q₂ s]) :
    Squarefree (span {(M : 𝓞 (P.hostField s))}) := by
  let n := P.q₁ s * P.d
  have hn : n ≠ 0 := (Nat.mul_pos (P.q₁_pos s) P.prime_d.pos).ne'
  let ξ := exp (2 * Real.pi * I / (n : ℂ))
  have hξ : IsPrimitiveRoot ξ n := isPrimitiveRoot_exp n hn
  let : NeZero n := ⟨hn⟩
  let : IsCyclotomicExtension {n} ℚ ℚ⟮ξ⟯ := hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  apply squarefree_span_natCast_of_unramified _ hM
  intro p hp Q _ _
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hsplit := P.ncard_primesOver_eq_finrank_of_level_modEq_one s
    (inclusion (P.hostField_le_cyclotomic s hξ)) (hlevel p hp)
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [Ideal.ramificationIdx_ringOfIntegers_rat_eq_int]
  exact (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
    (span {(p : ℤ)}) Q (by rwa [NumberField.RingOfIntegers.rank])).1

/-- In particular, the two distinct auxiliary primes of a principal level give a squarefree
level ideal in the actual host. -/
theorem squarefree_span_principalLevel (P : Parameters) (s : ℕ) {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (h₀ : p₀ ≡ 1 [MOD P.q₂ s]) (h₁ : p₁ ≡ 1 [MOD P.q₂ s]) :
    Squarefree (span {((p₀ * p₁ : ℕ) : 𝓞 (P.hostField s))}) := by
  have hcop := (Nat.coprime_primes hp₀ hp₁).mpr hne
  refine P.squarefree_span_natCast_of_level_modEq_one s
    ((Nat.squarefree_mul hcop).mpr ⟨hp₀.squarefree, hp₁.squarefree⟩) ?_
  rw [Nat.primeFactors_mul hp₀.ne_zero hp₁.ne_zero, hp₀.primeFactors, hp₁.primeFactors]
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · exact Finset.mem_singleton.mp h ▸ h₀
  · exact Finset.mem_singleton.mp h ▸ h₁

end TauCeti.OneSidedBound.Parameters
