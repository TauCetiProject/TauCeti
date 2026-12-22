/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Factorization

/-!
# Arithmetic Frobenius on the integers of an unramified extension

`TauCeti.IsUnramified.integerFrobenius` acts on Teichmüller lifts by raising them
to the cardinality of the base residue field.
-/

public section

open ValuativeRel
namespace TauCeti.IsUnramified
variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

attribute [local instance] finite_of_valuativeExtension IsUnramified.isGalois

/-- The arithmetic Frobenius of the integer ring of an unramified extension. -/
noncomputable def integerFrobenius : 𝒪[L] ≃ₐ[𝒪[K]] 𝒪[L] :=
  (frobeniusAlgEquiv (K := K) (L := L)).integerRingEquiv

@[simp] theorem coe_integerFrobenius (x : 𝒪[L]) :
    (integerFrobenius K L x : L) = frobeniusAlgEquiv (K := K) (L := L) x := by
  simp [integerFrobenius, AlgEquiv.integerRingEquiv_apply]

@[simp] theorem coe_integerFrobenius_symm (x : 𝒪[L]) :
    ((integerFrobenius K L).symm x : L) = (frobeniusAlgEquiv (K := K) (L := L)).symm x := by
  rw [AlgEquiv.eq_symm_apply, ← coe_integerFrobenius, AlgEquiv.apply_symm_apply]

/-- On Teichmüller lifts, the Frobenius congruence is an equality. -/
@[simp] theorem integerFrobenius_teichmullerLift (a : 𝓀[L]) :
    integerFrobenius K L (teichmullerLift L a) = teichmullerLift L a ^ Nat.card 𝓀[K] := by
  simp [integerFrobenius, AlgEquiv.integerRingEquiv_apply]

/-- Inverse arithmetic Frobenius recovers a Teichmüller lift from its `q`-th power. -/
@[simp↓] theorem integerFrobenius_symm_teichmullerLift_pow (a : 𝓀[L]) :
    (integerFrobenius K L).symm (teichmullerLift L a ^ Nat.card 𝓀[K]) = teichmullerLift L a :=
  (integerFrobenius K L).symm_apply_eq.mpr (integerFrobenius_teichmullerLift K L a).symm

end TauCeti.IsUnramified
