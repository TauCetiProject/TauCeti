/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Small nonsplit primes for theta-chain normalization

The support set consists of primes strictly below the cutoff whose Legendre symbol is not one.
-/

public section

namespace TauCeti.OneSidedBound

/-- The primes below `X` that are inert or ramified for the Legendre symbol modulo `d`. -/
def smallNonsplitPrimes (d : ℕ) [Fact d.Prime] (X : ℕ) : Finset Nat.Primes :=
  ((Nat.primesBelow X).filter fun p : ℕ ↦ legendreSym d p ≠ 1).subtype Nat.Prime

/-- A prime is in the normalization's small-prime set exactly when it is below the
cutoff and its Legendre symbol is not one. -/
@[simp] theorem mem_smallNonsplitPrimes {d : ℕ} [Fact d.Prime] {X : ℕ} {p : Nat.Primes} :
    p ∈ smallNonsplitPrimes d X ↔ p.val < X ∧ legendreSym d p.val ≠ 1 := by
  exact (Finset.mem_subtype (a := p)).trans (by simp [Nat.mem_primesBelow, p.property])

/-- When `A` covers the primes below `X`, a sum over the normalization primes can be
computed by filtering the natural-number primes up to `A`. -/
theorem sum_smallNonsplitPrimes_eq_sum_filter_primesLE {M : Type*} [AddCommMonoid M]
    (d : ℕ) [Fact d.Prime] {X A : ℕ} (hXA : X ≤ A + 1) (f : ℕ → M) :
    (∑ p ∈ smallNonsplitPrimes d X, f p.val) =
      ∑ p ∈ (Nat.primesLE A).filter (fun p : ℕ ↦ p < X ∧ legendreSym d p ≠ 1), f p := by
  refine Finset.sum_nbij (fun p : Nat.Primes ↦ p.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    obtain ⟨hlt, hs⟩ := mem_smallNonsplitPrimes.mp hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, p.property⟩, hlt, hs⟩
  · exact fun _ _ _ _ h ↦ Subtype.ext h
  · intro p hp
    obtain ⟨hp', hlt, hs⟩ := Finset.mem_filter.mp hp
    exact ⟨⟨p, (Nat.mem_primesLE.mp hp').2⟩, mem_smallNonsplitPrimes.mpr ⟨hlt, hs⟩, rfl⟩

end TauCeti.OneSidedBound
