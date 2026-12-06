/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
public import TauCeti.LinearAlgebra.Matrix.PrimitiveRepsCard
import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index

/-!
# Degree of the modular invariant on the compactified Gamma-zero curve

The index of Γ₀(N) and the number of primitive determinant-N representatives have the
same prime power factors. This counts the degree of the modular invariant on X₀(N).

## Provenance

The representative count uses Xiangmiao Yin’s formalization of Cox’s primitive
[determinant-N matrices](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CoxMatrices/Cardinality.lean).
-/

public noncomputable section

open FixedDetMatrices ArithmeticFunction TauCeti.RiemannSurface
open scoped MatrixGroups

namespace CongruenceSubgroup

/-- The index of Γ₀(N) counts the primitive determinant-N representatives. -/
theorem Gamma0_index_eq_card_primitiveReps (n : ℕ) [NeZero n] :
    (Gamma0 n).index = (primitiveReps (n : ℤ)).card := by
  apply Nat.cast_injective (R := ℤ)
  rw [card_primitiveReps, Int.natAbs_natCast, Gamma0_index_eq_prod_factorization (NeZero.ne n),
    isMultiplicative_dedekindPsi.multiplicative_factorization _ (NeZero.ne n)]
  simp only [Finsupp.prod, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  exact (dedekindPsi_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)
    (Finsupp.mem_support_iff.mp hp)).symm

/-- The image of Γ₀(N) in the projective modular group has the same index. -/
theorem relIndex_map_Gamma0_eq_card_primitiveReps (n : ℕ) [NeZero n] :
    ((Gamma0 n).map sl2zToPSL2R).relIndex psl2zToPSL2R.range = (primitiveReps (n : ℤ)).card := by
  rw [Subgroup.relIndex_map_sl2zToPSL2R,
    le_antisymm (withCenter_le_Gamma0 le_rfl) (Gamma0 n).le_withCenter,
    Gamma0_index_eq_card_primitiveReps]

local instance (n : ℕ) [NeZero n] :
    CompactSpace ((Gamma0 n).map sl2zToPSL2R).CompactifiedQuotient :=
  (Subgroup.isCofinite_map_sl2zToPSL2R (Gamma0 n)).compactSpace_compactifiedQuotient

/-- On X₀(N) the degree of the map to the j-line is the number of primitive
determinant-N representatives. The central sign is already in Γ₀(N). -/
theorem degree_jFiniteHolomorphicMap_comp_Gamma0_eq_card_primitiveReps (n : ℕ) [NeZero n] :
    degree (TauCeti.ModularGroup.jFiniteHolomorphicMap.comp
      (TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
        (Gamma0 n).map_sl2zToPSL2R_le_range_psl2zToPSL2R)) = (primitiveReps (n : ℤ)).card := by
  rw [degree_comp, TauCeti.ModularGroup.coe_jFiniteHolomorphicMap,
    TauCeti.ModularGroup.degree_jSphere, one_mul,
    TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap,
    degree_compactifiedQuotientMap_Gamma0, Gamma0_index_eq_card_primitiveReps]

end CongruenceSubgroup
