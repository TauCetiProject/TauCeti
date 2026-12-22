/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Frobenius.IntegerRing
public import TauCeti.RingTheory.DeltaRing.Basic

/-!
# Integer Frobenius over the p-adic field

In an unramified local extension of the p-adic field, p is still a uniformizer.
Arithmetic Frobenius restricts to the integer ring, where it lifts the p-th power
map on the residue field and sends Teichmüller lifts to their p-th powers.
-/

public section

open ValuativeRel
namespace TauCeti.IsUnramified
variable (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra ℚ_[p] E] [ValuativeExtension ℚ_[p] E]
  [IsUnramified ℚ_[p] E]

attribute [local instance] finite_of_valuativeExtension IsUnramified.isGalois

/-- The residue prime remains prime in an unramified extension of the p-adic field. -/
theorem prime_natCast : Prime (p : 𝒪[E]) := by
  simpa using (IsUnramified.irreducible_algebraMap (L := E)
    (TauCeti.Padic.irreducible_natCast_self p)).prime

/-- Arithmetic Frobenius on the integer ring lifts the p-th power map modulo p. -/
theorem isFrobeniusLift_integerFrobenius :
    DeltaRing.IsFrobeniusLift p (integerFrobenius ℚ_[p] E).toRingEquiv.toRingHom := by
  refine ⟨fun x ↦ ?_⟩
  rw [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, ← Ideal.mem_span_singleton,
    ← (prime_natCast p E).irreducible.maximalIdeal_eq]
  apply (Valuation.mem_maximalIdeal_iff (v := valuation E)).mpr
  rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, coe_integerFrobenius]
  simpa only [_root_.Padic.natCard_residueField] using
    valuation_frobeniusAlgEquiv_sub_pow (K := ℚ_[p]) x

end TauCeti.IsUnramified
