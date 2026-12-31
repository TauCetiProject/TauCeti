/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.LocalField.Different.CompositumBound
public import TauCeti.RingTheory.Valuation.Discrete.Trace
public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.Padics.PrincipalUnits

import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Ramification

/-!
# Uniform relative differents in the p-adic cyclotomic tower

Fix a finite Galois auxiliary extension whose upper group is trivial at n.
For its compositum with a finite cyclotomic subextension, the normalized relative
different is bounded by the same uniform constant divided by the absolute
ramification degree of the cyclotomic subextension. The fractional trace formula
then gives an actual trace-one element with the corresponding valuation bound.
The uniform upper ramification index and inverse Herbrand bounds come from
`ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Ramification`.

These are the finite-level local field estimates in the algebraic trace-descent
argument of Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*,
§13.1 and §14.1.
-/

public section

open ValuativeRel IsLocalRing TauCeti.LocalFieldsRamification IntermediateField

namespace TauCeti

section Cyclotomic

open ClassFieldTheory

variable (p : ℕ) [Fact p.Prime]
variable (L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
  [Module.Finite ℚ_[p] L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension ℚ_[p] L]

variable (M N : Type*) [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Field N] [ValuativeRel N] [TopologicalSpace N]
  [IsNonarchimedeanLocalField N] [Algebra L M] [ValuativeExtension L M]
  [Algebra ℚ_[p] M] [IsScalarTower ℚ_[p] L M] [Algebra ℚ_[p] N]
  [ValuativeExtension ℚ_[p] N] [Module.Finite ℚ_[p] N] [Algebra N M]
  [IsScalarTower ℚ_[p] N M] [IsGalois ℚ_[p] N]

/-- The relative different of the compositum over the cyclotomic subextension, normalized
by the absolute ramification degree of the compositum, is bounded
by a constant depending only on the fixed upper cutoff divided by the absolute
ramification degree of the cyclotomic subextension. -/
theorem differentExponent_div_absoluteRamificationIndex_le_of_le_cyclotomicTower
    (hL : L ≤ cyclotomicTower p ℚ_[p] (AlgebraicClosure ℚ_[p]))
    (hsup : (IsScalarTower.toAlgHom ℚ_[p] L M).fieldRange ⊔
      (IsScalarTower.toAlgHom ℚ_[p] N M).fieldRange = ⊤)
    (n : ℕ)
    (hN : upperRamificationGroup ℚ_[p] N ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥) :
    haveI : Module.Finite L M := finite_of_valuativeExtension L M
    haveI : Module.Finite ℚ_[p] M := Module.Finite.trans L M
    haveI : ValuativeExtension ℚ_[p] M := ValuativeExtension.trans ℚ_[p] L M
    (differentExponent L M : ℝ) / (absoluteRamificationIndex M p : ℝ) ≤
      ((n : ℝ) * ((unitsPrincipal p n).index : ℝ) + 1) /
        (absoluteRamificationIndex L p : ℝ) := by
  have : IsAbelianGalois ℚ_[p] L := IsAbelianGalois.of_algHom (IntermediateField.inclusion hL)
  have : Module.Finite L M := finite_of_valuativeExtension L M
  have : Module.Finite ℚ_[p] M := Module.Finite.trans L M
  have : ValuativeExtension ℚ_[p] M := ValuativeExtension.trans ℚ_[p] L M
  refine (differentExponent_div_absoluteRamificationIndex_le_of_upperRamificationGroup_eq_bot
    ℚ_[p] L M N p hsup n hN).trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hψ := psiNat_le_mul_index_unitsPrincipal_of_le_cyclotomicTower p L hL n
  exact_mod_cast Nat.add_le_add_right hψ 1

/-- The same uniform upper cutoff supplies a trace-one element in the finite
compositum with an explicit lower bound on its additive valuation normalized at p. -/
theorem exists_trace_eq_one_and_neg_le_div_absoluteRamificationIndex_of_le_cyclotomicTower
    (hL : L ≤ cyclotomicTower p ℚ_[p] (AlgebraicClosure ℚ_[p]))
    (hsup : (IsScalarTower.toAlgHom ℚ_[p] L M).fieldRange ⊔
      (IsScalarTower.toAlgHom ℚ_[p] N M).fieldRange = ⊤)
    (n : ℕ)
    (hN : upperRamificationGroup ℚ_[p] N ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥) :
    haveI : Module.Finite L M := finite_of_valuativeExtension L M
    haveI : Module.Finite ℚ_[p] M := Module.Finite.trans L M
    haveI : ValuativeExtension ℚ_[p] M := ValuativeExtension.trans ℚ_[p] L M
    ∃ (x : M) (r : ℤ), Algebra.trace L M x = 1 ∧
      (valuation M).normalizedRealAddVal x = ((r : ℝ) : WithTop ℝ) ∧
      -(((n : ℝ) * ((unitsPrincipal p n).index : ℝ) + 1) /
        (absoluteRamificationIndex L p : ℝ)) ≤
          (r : ℝ) / (absoluteRamificationIndex M p : ℝ) := by
  have : IsAbelianGalois ℚ_[p] L := IsAbelianGalois.of_algHom (IntermediateField.inclusion hL)
  have : Module.Finite L M := finite_of_valuativeExtension L M
  have : Module.Finite ℚ_[p] M := Module.Finite.trans L M
  have : ValuativeExtension ℚ_[p] M := ValuativeExtension.trans ℚ_[p] L M
  have : IsGalois ℚ_[p] M :=
    IsGalois.of_fieldRange_sup_fieldRange_eq_top (IsScalarTower.toAlgHom ℚ_[p] L M)
      (IsScalarTower.toAlgHom ℚ_[p] N M) hsup
  have := IsGalois.tower_top_of_isGalois ℚ_[p] L M
  -- The valuation subrings and integer subrings have the same underlying subtypes.
  let : Module.Finite (valuation L).valuationSubring (valuation M).valuationSubring :=
    inferInstanceAs (Module.Finite 𝒪[L] 𝒪[M])
  obtain ⟨x, r, htrace, hr, hrd⟩ :=
    (valuation L).exists_trace_eq_one_le_normalizedRealAddVal (valuation M)
  rw [← differentExponent_eq_multiplicity_valuationSubring L M] at hrd
  have hrdReal : -(differentExponent L M : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrd
  have hd := differentExponent_div_absoluteRamificationIndex_le_of_le_cyclotomicTower
    p L M N hL hsup n hN
  refine ⟨x, r, htrace, hr, ?_⟩
  calc
    _ ≤ -((differentExponent L M : ℝ) / (absoluteRamificationIndex M p : ℝ)) := neg_le_neg hd
    _ ≤ _ := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hrdReal (Nat.cast_nonneg _)

end Cyclotomic

end TauCeti
