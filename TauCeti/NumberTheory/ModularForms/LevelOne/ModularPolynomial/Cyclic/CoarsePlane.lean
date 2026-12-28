/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Cyclic.QuotientPlane
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Cyclic.Forgetful

/-!
# The finite morphism from the coarse cyclic curve to the modular plane

The plane point of a family descends to the coarse scheme by its universal property.
Projection onto the source coordinate forgets the subgroup, so the descended map is finite.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry ModuliProblem

universe u

variable (K : Type u) [Field K] [CharZero K] (N : ℕ) [NeZero N]

local notation "B" => Spec (CommRingCat.of K)
local notation "hn" => Scheme.Hom.natCast_residueField_ne_zero_of_invertible (𝟙 B)

/-- The map from the coarse cyclic moduli scheme to the plane modular equation
given by the j-invariants of a curve and its cyclic quotient. -/
def cyclicCoarseToPlane : cyclicInvariantQuotient B N ⟶ modularPolynomialPlane N K :=
  (gammaZeroCoarseModuliData (hn 3) (hn N)).desc (cyclicFamilyToPlane (N := N))
    (fun p c ↦ (comp_cyclicFamilyToPlane p c).symm)

/-- The coarse plane map recovers the two j-invariants of a family. -/
@[reassoc (attr := simp)]
theorem toCyclicInvariantQuotient_cyclicCoarseToPlane (X : EllObj B)
    (c : (gammaZero B N).obj (op X)) :
    toCyclicInvariantQuotient (hn 3) (hn N) c ≫ cyclicCoarseToPlane K N =
      cyclicFamilyToPlane X c :=
  (gammaZeroCoarseModuliData (hn 3) (hn N)).classify_desc (cyclicFamilyToPlane (N := N))
    (fun p a ↦ (comp_cyclicFamilyToPlane p a).symm) X c

/-- The source coordinate of the plane map is the forgetful map in the ordinary j-coordinate. -/
@[reassoc (attr := simp)]
theorem cyclicCoarseToPlane_source :
    cyclicCoarseToPlane K N ≫ modularPolynomialPlaneToSourceLine N K =
      cyclicForgetLevel K N ≫ (jLineNormalizationIso K).inv := by
  refine (gammaZeroCoarseModuliData (hn 3) (hn N)).hom_ext fun X a ↦ ?_
  simp

/-- The coarse plane map lies over the coefficient field. -/
@[reassoc (attr := simp)]
theorem cyclicCoarseToPlane_structureMap :
    cyclicCoarseToPlane K N ≫ modularPolynomialPlaneToSpec N K =
      cyclicInvariantStructureMap B N := by
  rw [modularPolynomialPlaneToSpec, ← Spec.algebraMap_comp_algebraMap K K[X],
    cyclicCoarseToPlane_source_assoc, Spec.algebraMap, Polynomial.algebraMap_eq,
    jLineNormalizationIso_inv_comp_SpecMap_C, cyclicForgetLevel_structureMap]

/-- The coarse plane map is a morphism of schemes over the coefficient field. -/
instance isOver_cyclicCoarseToPlane : (cyclicCoarseToPlane K N).IsOver B :=
  ⟨cyclicCoarseToPlane_structureMap K N⟩

/-- The map to the plane is finite since its composite with the source projection is finite. -/
instance isFinite_cyclicCoarseToPlane : IsFinite (cyclicCoarseToPlane K N) := by
  have : IsFinite (cyclicCoarseToPlane K N ≫ modularPolynomialPlaneToSourceLine N K) := by
    rw [cyclicCoarseToPlane_source]
    infer_instance
  exact IsFinite.of_comp _ (modularPolynomialPlaneToSourceLine N K)

end TauCeti.ModularForm
