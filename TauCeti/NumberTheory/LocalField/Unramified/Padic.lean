/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Frobenius.IntegerRing
public import TauCeti.RingTheory.DeltaRing.Basic
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Integer Frobenius over the p-adic field

For an unramified extension of nonarchimedean local fields `E/ℚ_[p]`, the arithmetic
Frobenius on `𝒪[E]` is a Frobenius lift in the sense of `TauCeti.DeltaRing.IsFrobeniusLift`.
The prime `p` generates the maximal ideal of `𝒪[E]`, so reduction modulo `p` sends
the image of each element under Frobenius to the `p`-th power of its residue.
-/

public section

open ValuativeRel
namespace TauCeti.IsUnramified
variable (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra ℚ_[p] E] [ValuativeExtension ℚ_[p] E]
  [IsUnramified ℚ_[p] E]

/-- The residue prime remains prime in an unramified extension of the p-adic field. -/
theorem prime_natCast : Prime (p : 𝒪[E]) := by
  simpa only [map_natCast] using (IsUnramified.irreducible_algebraMap (L := E)
    (Padic.irreducible_natCast_self p)).prime

/-- Arithmetic Frobenius on the integer ring lifts the p-th power map modulo p. -/
theorem isFrobeniusLift_integerFrobenius :
    DeltaRing.IsFrobeniusLift p (integerFrobenius ℚ_[p] E).toRingEquiv.toRingHom := by
  refine (DeltaRing.isFrobeniusLift_iff _).mpr fun x ↦ ?_
  rw [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, ← Ideal.mem_span_singleton,
    ← (prime_natCast p E).irreducible.maximalIdeal_eq]
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero, map_pow,
    residue_integerFrobenius, _root_.Padic.natCard_residueField]

end TauCeti.IsUnramified
