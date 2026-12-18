/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Basic
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex

import TauCeti.NumberTheory.Cyclotomic.IntegralClosure
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Ramification degree of the p-adic cyclotomic levels

Each finite level of the cyclotomic tower over the p-adic rationals is totally ramified.
The primitive root minus one has Eisenstein minimal polynomial over the ring of integers,
and generates the level. Accordingly the absolute ramification degree is
`p ^ k * (p - 1)` at the level of roots of order `p ^ (k + 1)`.

The formula gives the growth of the absolute ramification degree used in normalized
different estimates along the tower, including the dyadic case.
-/

public section

open ValuativeRel IsLocalRing Polynomial
open scoped IntermediateField

namespace TauCeti.padicCyclotomicField

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω]
variable (k : ℕ)

variable [ValuativeRel (padicCyclotomicField p Ω k)]
  [TopologicalSpace (padicCyclotomicField p Ω k)]
  [IsNonarchimedeanLocalField (padicCyclotomicField p Ω k)]
  [ValuativeExtension ℚ_[p] (padicCyclotomicField p Ω k)]

local notation "L" => padicCyclotomicField p Ω k

/-- The levels of the cyclotomic tower are totally ramified, since the shifted
cyclotomic polynomial is Eisenstein at the uniformizer of the p-adic rationals. -/
theorem isTotallyRamified : IsTotallyRamified ℚ_[p] L := by
  let ζ := root p Ω k
  have hζ : IsPrimitiveRoot ζ (p ^ (k + 1)) := isPrimitiveRoot_root p Ω k
  let π : 𝒪[L] := ⟨ζ - 1, by
    rw [integerRing_eq_integralClosure ℚ_[p] L]
    exact hζ.isIntegral_sub_one 𝒪[ℚ_[p]] (NeZero.pos _)⟩
  have hgen : ℚ_[p]⟮(π : L)⟯ = ⊤ := by
    -- The underlying field element of the integral generator `π` is `ζ - 1`.
    change ℚ_[p]⟮ζ - 1⟯ = ⊤
    rw [show ζ - 1 = ζ + algebraMap ℚ_[p] L (-1) by simp [sub_eq_add_neg],
      IntermediateField.adjoin_simple_add_algebraMap]
    apply (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      ((IsIntegral.of_finite ℚ_[p] ζ).isAlgebraic)).mpr
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hprime : Prime (p : 𝒪[ℚ_[p]]) := (TauCeti.Padic.irreducible_natCast_self p).prime
  have hEis : (minpoly 𝒪[ℚ_[p]] π).IsEisensteinAt 𝓂[ℚ_[p]] := by
    rw [(TauCeti.Padic.irreducible_natCast_self p).maximalIdeal_eq]
    have hinj : Function.Injective (IsScalarTower.toAlgHom 𝒪[ℚ_[p]] 𝒪[L] L) :=
      Subtype.val_injective
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom 𝒪[ℚ_[p]] 𝒪[L] L) hinj π]
    have : FaithfulSMul 𝒪[ℚ_[p]] L :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
        rw [IsScalarTower.algebraMap_eq 𝒪[ℚ_[p]] ℚ_[p] L]
        exact (algebraMap ℚ_[p] L).injective.comp Subtype.val_injective)
    exact hζ.isEisensteinAt_minpoly_sub_one 𝒪[ℚ_[p]] hprime
  exact isTotallyRamified_of_eisenstein_adjoin_eq_top hEis
    (by rw [IsRoot, eval_map, ← aeval_def, minpoly.aeval]) hgen

/-- The absolute ramification degree of the level is its cyclotomic degree. -/
theorem absoluteRamificationIndex_eq :
    absoluteRamificationIndex L p = p ^ k * (p - 1) := by
  rw [absoluteRamificationIndex_tower ℚ_[p] p L, absoluteRamificationIndex_padic, mul_one,
    (isTotallyRamified_iff_ramificationIndex_eq_finrank ℚ_[p] L).mp
    (isTotallyRamified p Ω k), finrank]

end TauCeti.padicCyclotomicField
