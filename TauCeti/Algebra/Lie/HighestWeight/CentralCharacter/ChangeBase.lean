/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Reductive.Basic
import TauCeti.Algebra.Lie.HighestWeight.ExtremalWeight
import TauCeti.Algebra.Lie.HighestWeight.Weight.Density
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases

/-!
# Changing the positive system in an infinitesimal character

Keep the Cartan subalgebra fixed. The Harish-Chandra projection translated by the
negative Weyl vector is independent of the base of the root system. The Verma weight
for an infinitesimal weight μ changes from μ − ρ to μ − ρ' when we change bases.

For a dominant integral weight λ, a highest weight vector and an extremal weight
vector for the second base compute the same central character on the same module.
Weyl invariance identifies the two shifted evaluations at λ + ρ. Polynomial density
then gives the equality at every weight. The argument also works for reductive
Lie algebras, keeping the functional on the centre unchanged.
-/

public section

namespace TauCeti

open LieAlgebra _root_.LieModule Module _root_.SymmetricAlgebra TauCeti.SymmetricAlgebra

section Semisimple

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b b' : (IsKilling.rootSystem H).Base)

/-- The shifted Harish-Chandra projection for a fixed Cartan subalgebra is independent
of the positive system. -/
theorem hcProjectionLinear_eq : hcProjectionLinear b = hcProjectionLinear b' := by
  obtain ⟨w, rfl, -⟩ := b.existsUnique_map_eq b'
  let P := IsKilling.rootSystem H
  ext z
  apply (translation (weylVector P b)).injective
  apply sub_eq_zero.mp
  apply polynomial_eq_zero_of_dominantIntegral b
  intro lam hlam
  rw [map_sub, sub_eq_zero, lift_translation, lift_translation, Algebra.linearMap_self,
    LinearMap.id_comp, lift_add_weylVector_hcProjectionLinear]
  have hinv := mem_linearInvariants_iff.mp
    (hcProjectionLinear_mem_linearInvariants (b.map (w : P.Aut)) z) w (lam + weylVector P b)
  rw [← hinv, smul_add]
  have hr : w • weylVector P b = weylVector P (b.map (w : P.Aut)) :=
    (weylVector_map b (w : P.Aut)).symm
  rw [hr, lift_add_weylVector_hcProjectionLinear]
  -- Evaluate on the extremal line of the same irreducible module using the second base.
  symm
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b lam
  have hdim := hv.finrank_weightSpace_weylGroup_smul_eq_one hlam w
  have := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨u, hu⟩ := exists_ne (0 : weightSpace (irreducibleQuotient b lam) ⇑(w • lam))
  have hu₀ : (u : irreducibleQuotient b lam) ≠ 0 := fun h ↦ hu (Subtype.ext h)
  have hw := hv.isHighestWeightVector_map_weylGroup_smul hlam w hu₀
    ((mem_weightSpace _ _).mp u.property)
  exact hw.vermaCentralCharacter_eq_of_representation_eq_smul <|
    hv.representation_eq_vermaCentralCharacter_smul_of_lieSpan_eq_top
      (lieSpan_irreducibleQuotientGenerator_eq_top b lam) z u

/-- Fixing the infinitesimal weight and changing the positive system preserves
the central character. The corresponding Verma weights use the two different shifts. -/
theorem vermaCentralCharacter_sub_weylVector_eq (mu : Dual K H) :
    vermaCentralCharacter b (mu - weylVector (IsKilling.rootSystem H) b) =
      vermaCentralCharacter b' (mu - weylVector (IsKilling.rootSystem H) b') := by
  ext z
  rw [← lift_hcProjectionLinear, ← lift_hcProjectionLinear, hcProjectionLinear_eq b b']

end Semisimple

section Reductive

open TauCeti.UniversalEnvelopingAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]
  {H : LieSubalgebra K (derivedSeries K L 1)} [H.IsCartanSubalgebra]
  [IsTriangularizable K H (derivedSeries K L 1)] (b b' : (IsKilling.rootSystem H).Base)

/-- For a reductive Lie algebra the same change of base leaves the central weight fixed.
Only the semisimple Verma weight changes. -/
theorem reductiveCentralCharacter_sub_weylVector_eq (ζ : Dual K (center K L)) (mu : Dual K H) :
    reductiveCentralCharacter b ζ (mu - weylVector (IsKilling.rootSystem H) b) =
      reductiveCentralCharacter b' ζ (mu - weylVector (IsKilling.rootSystem H) b') := by
  ext z
  obtain ⟨t, rfl⟩ := (reductiveCenterEquiv K L).symm.surjective z
  induction t using TensorProduct.inductionOn with
  | tmul a c =>
    rw [reductiveCentralCharacter_reductiveCenterEquiv_symm_tmul,
      reductiveCentralCharacter_reductiveCenterEquiv_symm_tmul,
      vermaCentralCharacter_sub_weylVector_eq b b']
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

end Reductive

end TauCeti
