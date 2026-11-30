/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.Analysis.Meromorphic.Counting.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Family
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# From primitive zero counts to a single modulus

Off the imaginary axis, raising the level of a character does not change the zero count,
including multiplicities. A density bound for all primitive characters up to a conductor cutoff
therefore bounds the total zero count at each modulus below the cutoff. On bounded regions
these are finite counts; on general regions they use `TauCeti.zeroCount`'s finite-support
convention.

This is the change-of-level step in the use of log-free density estimates in Linnik's theorem;
see Iwaniec and Kowalski, *Analytic Number Theory*, Chapter 18.
-/

public section

open Set
open scoped BigOperators

namespace DirichletCharacter

open TauCeti

/-- A change of level preserves the zero count on every region disjoint from the imaginary axis.
In particular this does not count the principal pole as a zero, even in a region containing `1`. -/
theorem zeroCount_LFunction_changeLevel {m q : ℕ} [NeZero m] [NeZero q]
    (χ : DirichletCharacter ℂ m) (hmq : m ∣ q) {S : Set ℂ}
    (hS : ∀ z ∈ S, z.re ≠ 0) :
    zeroCount (χ.changeLevel hmq).LFunction univ S = zeroCount χ.LFunction univ S := by
  rw [zeroCount_def, zeroCount_def]
  refine finsum_mem_congr rfl fun z hz ↦ ?_
  rw [(χ.changeLevel hmq).meromorphic_LFunction.meromorphicOn.divisor_apply (mem_univ z),
    χ.meromorphic_LFunction.meromorphicOn.divisor_apply (mem_univ z),
    χ.meromorphicOrderAt_LFunction_changeLevel hmq (hS z hz)]

end DirichletCharacter

namespace TauCeti

/-- The total zero count at one modulus is bounded by the count for all primitive characters of
conductor at most `Q`. This applies in particular to the rectangles used in zero-density estimates
with a positive lower bound on the real part. -/
theorem sum_zeroCount_le_of_level_le {q Q : ℕ} [NeZero q] (hq : q ≤ Q) {S : Set ℂ}
    (hS : ∀ z ∈ S, z.re ≠ 0) :
    ∑ χ : DirichletCharacter ℂ q, zeroCount χ.LFunction univ S ≤
      ∑ᶠ ψ ∈ {ψ : PrimitiveDirichletCharacter | (ψ.level : ℕ) ≤ Q},
        zeroCount ψ.character.LFunction univ S := by
  classical
  let w (ψ : PrimitiveDirichletCharacter) := zeroCount ψ.character.LFunction univ S
  let D := {ψ : PrimitiveDirichletCharacter | (ψ.level : ℕ) ∣ q}
  let B := {ψ : PrimitiveDirichletCharacter | (ψ.level : ℕ) ≤ Q}
  have hDB : D ⊆ B := fun _ h ↦ (Nat.le_of_dvd (NeZero.pos q) h).trans hq
  have hB : B.Finite := PrimitiveDirichletCharacter.finite_setOf_level_le Q
  have hD := hB.subset hDB
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, w (PrimitiveDirichletCharacter.of χ) := by
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      unfold w
      conv_lhs => rw [← PrimitiveDirichletCharacter.changeLevel_character_of χ]
      exact DirichletCharacter.zeroCount_LFunction_changeLevel _ _ hS
    _ = ∑ᶠ ψ ∈ D, w ψ := PrimitiveDirichletCharacter.sum_comp_of_eq_finsum_setOf_level_dvd w
    _ ≤ ∑ᶠ ψ ∈ B, w ψ := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hD, finsum_mem_eq_finite_toFinset_sum _ hB]
      exact Finset.sum_le_sum_of_subset (Set.Finite.toFinset_mono hDB)

end TauCeti
