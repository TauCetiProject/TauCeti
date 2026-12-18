/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.LocalField.Different.CompositumBound
public import TauCeti.NumberTheory.LocalField.Different.FractionalTrace
public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.Padics.PrincipalUnits

import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.Ramification
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity

/-!
# Uniform relative differents in the p-adic cyclotomic tower

At integral upper depth n, the absolute cyclotomic character has image the
principal units of level n. Restriction to every finite cyclotomic subextension
factors through this character, so the upper ramification index in that
subextension has a uniform bound. The inverse Herbrand depth has a uniform
bound as well.

Fix a finite Galois auxiliary extension whose upper group is trivial at n.
For its compositum with a finite cyclotomic subextension, the normalized relative
different is bounded by the same uniform constant divided by the absolute
ramification degree of the cyclotomic subextension. The fractional trace formula
then gives an actual trace-one element with the corresponding valuation bound.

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
  [Module.Finite ℚ_[p] L] [IsGalois ℚ_[p] L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension ℚ_[p] L]

/-- Every finite subextension of the full cyclotomic tower has upper ramification
index bounded by the principal-unit index, uniformly in the chosen subextension. -/
theorem index_upperRamificationGroup_le_index_unitsPrincipal_of_le_cyclotomicTower
    (hL : L ≤ cyclotomicTower p ℚ_[p] (AlgebraicClosure ℚ_[p])) (n : ℕ) :
    (upperRamificationGroup ℚ_[p] L ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).index ≤
      (unitsPrincipal p n).index := by
  let G := Field.absoluteGaloisGroup ℚ_[p]
  let H := localAbsoluteUpperRamificationGroup ℚ_[p] ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩
  let χ := localCyclotomicCharacter p ℚ_[p]
  let ρ : G →* (L ≃ₐ[ℚ_[p]] L) := AlgEquiv.restrictNormalHom L
  have hχ : Function.Surjective χ := surjective_localCyclotomicCharacter_ratPadic p
  have hρ : Function.Surjective ρ :=
    AlgEquiv.restrictNormalHom_surjective (F := ℚ_[p]) (K₁ := L) (AlgebraicClosure ℚ_[p])
  have hker : χ.ker ≤ ρ.ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    let σ₀ : Gal(AlgebraicClosure ℚ_[p]/ℚ_[p]) := σ
    -- The absolute Galois group is the automorphism group of the chosen algebraic closure,
    -- and `ρ` is restriction to the intermediate field.
    change (AlgEquiv.restrictNormalHom L σ₀ x : AlgebraicClosure ℚ_[p]) = x
    refine (AlgEquiv.restrictNormalHom_apply L σ₀ x).trans ?_
    apply apply_eq_of_cyclotomicCharacter_eq_one (p := p)
      (K := ℚ_[p]) (L := AlgebraicClosure ℚ_[p])
    · exact (localCyclotomicCharacter_apply p ℚ_[p] σ).symm.trans hσ
    · exact hL x.property
  have hdiv : (H.map ρ).index ∣ (H.map χ).index := by
    rw [H.index_map ρ, H.index_map χ, ρ.range_eq_top_of_surjective hρ,
      χ.range_eq_top_of_surjective hχ]
    simp only [Subgroup.index_top, mul_one]
    exact Subgroup.index_dvd_of_le (sup_le_sup_left hker H)
  -- Expose the group and the two maps together so the absolute-filtration rewrites
  -- match their types, including the underlying absolute Galois group of `ρ`.
  change ((localAbsoluteUpperRamificationGroup ℚ_[p]
    ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).map (AlgEquiv.restrictNormalHom L)).index ∣
      ((localAbsoluteUpperRamificationGroup ℚ_[p] ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩).map
        (localCyclotomicCharacter p ℚ_[p])).index at hdiv
  rw [map_restrictNormalHom_localAbsoluteUpperRamificationGroup,
    map_localCyclotomicCharacter_localAbsoluteUpperRamificationGroup] at hdiv
  exact Nat.le_of_dvd (unitsPrincipal p n).index_pos hdiv

/-- At each fixed integral upper depth, the integral inverse Herbrand value of
every finite cyclotomic subextension is bounded independently of the level. -/
theorem psiNat_le_mul_index_unitsPrincipal_of_le_cyclotomicTower
    (hL : L ≤ cyclotomicTower p ℚ_[p] (AlgebraicClosure ℚ_[p])) (n : ℕ) :
    psiNat ℚ_[p] L n ≤ n * (unitsPrincipal p n).index :=
  (psiNat_le_mul_index_upperRamificationGroup ℚ_[p] L n).trans
    (Nat.mul_le_mul_left n
      (index_upperRamificationGroup_le_index_unitsPrincipal_of_le_cyclotomicTower p L hL n))

variable (M N : Type*) [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Field N] [ValuativeRel N] [TopologicalSpace N]
  [IsNonarchimedeanLocalField N] [Algebra L M] [ValuativeExtension L M] [Module.Finite L M]
  [Algebra ℚ_[p] M] [IsScalarTower ℚ_[p] L M] [Algebra ℚ_[p] N]
  [ValuativeExtension ℚ_[p] N] [Module.Finite ℚ_[p] N] [Algebra N M]
  [IsScalarTower ℚ_[p] N M] [IsGalois ℚ_[p] N] [IsGalois ℚ_[p] M]

/-- The different of the compositum of a fixed Galois extension and any finite
cyclotomic subextension, normalized by the absolute ramification degree, is bounded
by a constant depending only on the fixed upper cutoff divided by the absolute
ramification degree of the cyclotomic subextension. -/
theorem differentExponent_div_absoluteRamificationIndex_le_cyclotomic
    (hL : L ≤ cyclotomicTower p ℚ_[p] (AlgebraicClosure ℚ_[p]))
    (hsup : (IsScalarTower.toAlgHom ℚ_[p] L M).fieldRange ⊔
      (IsScalarTower.toAlgHom ℚ_[p] N M).fieldRange = ⊤)
    (n : ℕ) (hN : upperRamificationGroup ℚ_[p] N ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥) :
    haveI : Module.Finite ℚ_[p] M := Module.Finite.trans L M
    haveI : ValuativeExtension ℚ_[p] M := ValuativeExtension.trans ℚ_[p] L M
    (differentExponent L M : ℝ) / (absoluteRamificationIndex M p : ℝ) ≤
      ((n : ℝ) * ((unitsPrincipal p n).index : ℝ) + 1) /
        (absoluteRamificationIndex L p : ℝ) := by
  have : Module.Finite ℚ_[p] M := Module.Finite.trans L M
  have : ValuativeExtension ℚ_[p] M := ValuativeExtension.trans ℚ_[p] L M
  refine (differentExponent_div_absoluteRamificationIndex_le_of_upper_eq_bot
    ℚ_[p] L M N p hsup n hN).trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hψ := psiNat_le_mul_index_unitsPrincipal_of_le_cyclotomicTower p L hL n
  exact_mod_cast Nat.add_le_add_right hψ 1

/-- The same uniform upper cutoff supplies a trace-one element in the finite
compositum with an explicit lower bound on its additive valuation normalized at p. -/
theorem exists_trace_one_cyclotomic_compositum
    (hL : L ≤ cyclotomicTower p ℚ_[p] (AlgebraicClosure ℚ_[p]))
    (hsup : (IsScalarTower.toAlgHom ℚ_[p] L M).fieldRange ⊔
      (IsScalarTower.toAlgHom ℚ_[p] N M).fieldRange = ⊤)
    (n : ℕ) (hN : upperRamificationGroup ℚ_[p] N ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥) :
    haveI : Module.Finite ℚ_[p] M := Module.Finite.trans L M
    haveI : ValuativeExtension ℚ_[p] M := ValuativeExtension.trans ℚ_[p] L M
    ∃ (x : M) (r : ℤ), Algebra.trace L M x = 1 ∧
      (valuation M).normalizedRealAddVal x = ((r : ℝ) : WithTop ℝ) ∧
      -(((n : ℝ) * ((unitsPrincipal p n).index : ℝ) + 1) /
        (absoluteRamificationIndex L p : ℝ)) ≤
          (r : ℝ) / (absoluteRamificationIndex M p : ℝ) := by
  have : Module.Finite ℚ_[p] M := Module.Finite.trans L M
  have : ValuativeExtension ℚ_[p] M := ValuativeExtension.trans ℚ_[p] L M
  have := IsGalois.tower_top_of_isGalois ℚ_[p] L M
  let d := differentExponent L M
  obtain ⟨x, hx, htrace⟩ :=
    (exists_trace_eq_iff_le_normalizedRealAddVal_valuation (K := L) (L := M) (-(d : ℤ)) 1).mpr
      (by simp [d])
  have hxne : x ≠ 0 := by
    intro he
    rw [he, map_zero] at htrace
    exact zero_ne_one htrace
  obtain ⟨r, hr⟩ := (valuation M).exists_int_normalizedRealAddVal
    ((valuation M).ne_zero_iff.mpr hxne)
  rw [hr, WithTop.coe_le_coe] at hx
  have hrd : -(d : ℝ) ≤ (r : ℝ) := by exact_mod_cast hx
  have hd := differentExponent_div_absoluteRamificationIndex_le_cyclotomic p L M N hL hsup n hN
  refine ⟨x, r, htrace, hr, ?_⟩
  calc
    _ ≤ -((d : ℝ) / (absoluteRamificationIndex M p : ℝ)) := neg_le_neg hd
    _ ≤ _ := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hrd (Nat.cast_nonneg _)

end Cyclotomic

end TauCeti
