/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

import TauCeti.Data.ZMod.Nilpotent
import TauCeti.RingTheory.DividedPowers.Compatibility
import TauCeti.RingTheory.DividedPowers.Extension
import TauCeti.RingTheory.DividedPowers.Padic.Canonical.Comparison

/-!
# Compatibility over a base in which odd natural numbers are units

Let `A` be a commutative semiring in which every odd natural number is a unit. For a map
`A →+* ℤ/4ℤ`, the two familiar divided power structures on `(2)` have different compatibility
behavior. The canonical structure has `γ₂(2) = 2`, whereas
the square-zero structure has `γ₂(2) = 0`. The zero ideal, on the other hand, is compatible
even though it does not contain the image of the base ideal.
-/

open DividedPowers

variable {A : Type*} [CommSemiring A] (hA : ∀ m : ℕ, Nat.Coprime 2 m → IsUnit (m : A))
  (f : A →+* ZMod (2 ^ 2))

/-- On the same ideal `(2)`, only the canonical operations are compatible. -/
example [DecidablePred fun x : ZMod (2 ^ 2) ↦ x ∈ Ideal.span {((2 : ℕ) : ZMod (2 ^ 2))}] :
    (ZMod.dividedPowers 2 2).IsCompatibleWith (TauCeti.DividedPowers.spanNatCast 2 hA) f ∧
    ¬ IsCompatibleWith (OfSquareZero.dividedPowers (I := Ideal.span {((2 : ℕ) : ZMod (2 ^ 2))})
      (ZMod.span_natCast_pow_eq_zero (p := 2) (n := 2)))
        (TauCeti.DividedPowers.spanNatCast 2 hA) f := by
  have hf : IsDPMorphism (TauCeti.DividedPowers.spanNatCast 2 hA) (ZMod.dividedPowers 2 2) f := by
    rw [TauCeti.ZMod.dividedPowers_eq_spanNatCast]
    exact TauCeti.DividedPowers.isDPMorphism_spanNatCast 2 hA _ f
  have he : (Ideal.span {((2 : ℕ) : A)}).map f = Ideal.span {((2 : ℕ) : ZMod (2 ^ 2))} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [isCompatibleWith_iff_eq_of_map_eq hf he, isCompatibleWith_iff_eq_of_map_eq hf he]
  exact ⟨rfl, Ne.symm ZMod.dividedPowers_two_two_ne_ofSquareZero⟩

/-- The zero ideal is compatible, although `2` does not map to zero. -/
example : (dividedPowersBot _).IsCompatibleWith (TauCeti.DividedPowers.spanNatCast 2 hA) f ∧
    ¬ IsDPMorphism (TauCeti.DividedPowers.spanNatCast 2 hA) (dividedPowersBot _) f := by
  constructor
  · rw [bot_isCompatibleWith_iff]
    exact ⟨_, isDPMorphism_mapOfSpanSingleton _ _ rfl⟩
  · intro hf
    have h := hf.ideal_comp (Ideal.mem_map_of_mem f (Ideal.mem_span_singleton_self _))
    rw [map_natCast, Ideal.mem_bot] at h
    exact absurd h (by decide)
