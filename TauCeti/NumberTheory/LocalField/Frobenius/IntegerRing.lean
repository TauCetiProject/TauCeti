/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Factorization

/-!
# Arithmetic Frobenius on the integers of an unramified extension

`TauCeti.IsUnramified.integerFrobenius` restricts arithmetic Frobenius of an unramified
extension `L/K` of nonarchimedean local fields to an `𝒪[K]`-algebra automorphism of `𝒪[L]`.
On the residue field of `L` and on Teichmüller lifts it acts by the `q`-th power map,
where `q` is the cardinality of the residue field of `K`. Its inverse sends the `q`-th
powers of Teichmüller lifts back to the original lifts.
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

/-- On integers, arithmetic Frobenius agrees with the field automorphism. -/
@[simp] theorem coe_integerFrobenius_apply (x : 𝒪[L]) :
    (integerFrobenius K L x : L) = frobeniusAlgEquiv (K := K) (L := L) x := by
  rw [integerFrobenius, AlgEquiv.coe_integerRingEquiv_apply]

/-- The inverse agrees with inverse arithmetic Frobenius on the field. -/
@[simp] theorem coe_integerFrobenius_symm_apply (x : 𝒪[L]) :
    ((integerFrobenius K L).symm x : L) = (frobeniusAlgEquiv (K := K) (L := L)).symm x := by
  rw [AlgEquiv.eq_symm_apply, ← coe_integerFrobenius_apply, AlgEquiv.apply_symm_apply]

/-- Arithmetic Frobenius raises residues to the size of the base residue field. -/
@[simp] theorem residue_integerFrobenius (x : 𝒪[L]) :
    IsLocalRing.residue 𝒪[L] (integerFrobenius K L x) =
      IsLocalRing.residue 𝒪[L] x ^ Nat.card 𝓀[K] := by
  rw [integerFrobenius, AlgEquiv.integerRingEquiv_apply, IsLocalRing.ResidueField.residue_smul,
    frobeniusAlgEquiv_smul_residueField]

/-- On Teichmüller lifts, the Frobenius congruence is an equality. -/
@[simp] theorem integerFrobenius_teichmullerLift (a : 𝓀[L]) :
    integerFrobenius K L (teichmullerLift L a) = teichmullerLift L a ^ Nat.card 𝓀[K] := by
  rw [integerFrobenius, AlgEquiv.integerRingEquiv_apply, AlgEquiv.smul_teichmullerLift,
    frobeniusAlgEquiv_smul_residueField, map_pow]

/-- Inverse arithmetic Frobenius recovers a Teichmüller lift from its `q`-th power. -/
@[simp↓] theorem integerFrobenius_symm_teichmullerLift_pow (a : 𝓀[L]) :
    (integerFrobenius K L).symm (teichmullerLift L a ^ Nat.card 𝓀[K]) = teichmullerLift L a :=
  (integerFrobenius K L).symm_apply_eq.mpr (integerFrobenius_teichmullerLift K L a).symm

end TauCeti.IsUnramified
