/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Factorization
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

/-- The arithmetic Frobenius of the coefficient ring. -/
noncomputable def integerFrobenius : 𝒪[E] ≃+* 𝒪[E] :=
  (frobeniusAlgEquiv (K := ℚ_[p]) (L := E)).integerRingEquiv.toRingEquiv

@[simp]
theorem coe_integerFrobenius (x : 𝒪[E]) :
    (integerFrobenius p E x : E) = frobeniusAlgEquiv (K := ℚ_[p]) (L := E) x := by
  simp [integerFrobenius, AlgEquiv.integerRingEquiv_apply]

@[simp]
theorem coe_integerFrobenius_symm (x : 𝒪[E]) :
    ((integerFrobenius p E).symm x : E) = (frobeniusAlgEquiv (K := ℚ_[p]) (L := E)).symm x := by
  rw [AlgEquiv.eq_symm_apply, ← coe_integerFrobenius, RingEquiv.apply_symm_apply]

/-- Arithmetic Frobenius acts by the p-th power modulo p. -/
theorem natCast_dvd_integerFrobenius_sub_pow (x : 𝒪[E]) :
    (p : 𝒪[E]) ∣ integerFrobenius p E x - x ^ p := by
  rw [← Ideal.mem_span_singleton, ← (prime_natCast p E).irreducible.maximalIdeal_eq]
  apply (Valuation.mem_maximalIdeal_iff (v := valuation E)).mpr
  rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, coe_integerFrobenius]
  simpa only [_root_.Padic.natCard_residueField] using
    valuation_frobeniusAlgEquiv_sub_pow (K := ℚ_[p]) x

/-- Arithmetic Frobenius on the integer ring lifts the p-th power map modulo p. -/
theorem isFrobeniusLift_integerFrobenius :
    DeltaRing.IsFrobeniusLift p (integerFrobenius p E).toRingHom :=
  ⟨natCast_dvd_integerFrobenius_sub_pow p E⟩

/-- On Teichmüller lifts, the Frobenius congruence is an equality. -/
@[simp]
theorem integerFrobenius_teichmullerLift (a : 𝓀[E]) :
    integerFrobenius p E (teichmullerLift E a) = teichmullerLift E a ^ p := by
  simp [integerFrobenius, AlgEquiv.integerRingEquiv_apply, _root_.Padic.natCard_residueField]

/-- Inverse arithmetic Frobenius recovers a Teichmüller lift from its p-th power. -/
@[simp↓]
theorem integerFrobenius_symm_teichmullerLift_pow (a : 𝓀[E]) :
    (integerFrobenius p E).symm (teichmullerLift E a ^ p) = teichmullerLift E a :=
  (integerFrobenius p E).symm_apply_eq.mpr (integerFrobenius_teichmullerLift p E a).symm

end TauCeti.IsUnramified
