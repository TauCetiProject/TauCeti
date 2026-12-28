/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.Coarse.Data
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.GeneratorForget
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.LevelOne.Coarse
public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Descent
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.OpenProjection

/-!
# Forgetting a cyclic subgroup over the j-line

Over an integrally closed domain with 3 and N invertible, forgetting the subgroup
maps the coarse cyclic scheme to the normalized level-one equation. When 2 is also
invertible, the two universal properties give an isomorphism at level one.
Forgetting the generator on the marked parameter schemes is finite étale.
Openness descends through the quotient projections, as does finiteness over a
Noetherian base.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Polynomial

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry ModuliProblem

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Invertible (3 : R)]
  (N : ℕ) [Invertible (N : R)]

local notation "B" => Spec (CommRingCat.of R)
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 R)
  (genericPoint (modularPolynomialPlane 1 R))
local notation "hn" => Scheme.Hom.natCast_residueField_ne_zero_of_invertible (𝟙 B)

/-- The map to the normalized level-one equation induced by forgetting the subgroup. -/
noncomputable def cyclicForgetLevel : cyclicInvariantQuotient B N ⟶ (η).normalization :=
  (gammaZeroCoarseModuliData (hn 3) (hn N)).desc
    (fun X _ ↦ toLevelOneModularPolynomialNormalization X.curve X.structureMap)
    (fun f _ ↦ (toLevelOneModularPolynomialNormalization_naturality f).symm)

/-- On families the forgetful map records the j-invariant of the underlying curve. -/
@[reassoc (attr := simp)]
theorem toCyclicInvariantQuotient_cyclicForgetLevel (X : EllObj B)
    (a : (gammaZero B N).obj (op X)) :
    toCyclicInvariantQuotient (hn 3) (hn N) a ≫ cyclicForgetLevel R N =
      toLevelOneModularPolynomialNormalization X.curve X.structureMap :=
  (gammaZeroCoarseModuliData (hn 3) (hn N)).classify_desc
    (fun Y _ ↦ toLevelOneModularPolynomialNormalization Y.curve Y.structureMap)
    (fun f _ ↦ (toLevelOneModularPolynomialNormalization_naturality f).symm) X a

/-- Forgetting the subgroup preserves the map to the coefficient scheme. -/
@[reassoc (attr := simp)]
theorem cyclicForgetLevel_structureMap :
    cyclicForgetLevel R N ≫ (η).fromNormalization ≫ modularPolynomialPlaneToSpec 1 R =
      cyclicInvariantStructureMap B N := by
  apply (gammaZeroCoarseModuliData (hn 3) (hn N)).hom_ext
  intro X a
  rw [toCyclicInvariantQuotient_cyclicForgetLevel_assoc,
    toLevelOneModularPolynomialNormalization_fromNormalization_modularPolynomialPlaneToSpec,
    toCyclicInvariantQuotient_structureMap]

variable [Invertible (2 : R)]

/-- At level one every elliptic curve has a unique level structure. The inverse is the
classifying map of that structure, descended along the normalized level-one equation. -/
instance [Invertible ((1 : ℕ) : R)] : IsIso (cyclicForgetLevel R 1) := by
  have h6 : (6 : R) ≠ 0 := by
    rw [show (6 : R) = 2 * 3 by norm_num]
    exact mul_ne_zero (Invertible.ne_zero _) (Invertible.ne_zero _)
  let C := gammaZeroCoarseModuliData (hn 3) (hn 1)
  obtain ⟨g, hg, -⟩ := existsUnique_toLevelOneModularPolynomialNormalization_desc h6
    (fun X ↦ C.classify X default) (fun f ↦
      (C.classify_natural f default).symm.trans (congrArg (C.classify _) (Subsingleton.elim _ _)))
  refine ⟨g, C.hom_ext fun X a ↦ ?_, ?_⟩
  · rw [toCyclicInvariantQuotient_cyclicForgetLevel_assoc, hg, Category.comp_id]
    exact congrArg (C.classify X) (Subsingleton.elim _ _)
  · apply (existsUnique_toLevelOneModularPolynomialNormalization_desc h6
      (fun X ↦ toLevelOneModularPolynomialNormalization X.curve X.structureMap)
      toLevelOneModularPolynomialNormalization_naturality).unique
    · intro X
      rw [← Category.assoc, hg]
      exact toCyclicInvariantQuotient_cyclicForgetLevel R 1 _ _
    · exact fun _ ↦ Category.comp_id _

omit [Invertible (2 : R)] in
/-- Forgetting the cyclic subgroup commutes with forgetting the marked generator. -/
theorem cyclicInvariantProjection_cyclicForgetLevel [Invertible ((1 : ℕ) : R)] :
    cyclicInvariantProjection B N ≫ cyclicForgetLevel R N =
      (gammaOneLevelThreeToLevelOne B N).base ≫ cyclicInvariantProjection B 1 ≫
        cyclicForgetLevel R 1 := by
  rw [← toCyclicInvariantQuotient_universal (hn 3) (hn N),
    ← toCyclicInvariantQuotient_universal (hn 3) (hn 1),
    toCyclicInvariantQuotient_cyclicForgetLevel, toCyclicInvariantQuotient_cyclicForgetLevel,
    toLevelOneModularPolynomialNormalization_naturality]

/-- The finite map of marked curves induces a finite map of coarse schemes. -/
instance [IsNoetherianRing R] : IsFinite (cyclicForgetLevel R N) := by
  apply (MorphismProperty.cancel_right_of_respectsIso (P := @IsFinite)
    (cyclicForgetLevel R N) (jLineNormalizationIso R).inv).mp
  let : Invertible ((1 : ℕ) : R) := invertibleOne.copy _ Nat.cast_one
  let π := cyclicInvariantProjection B N
  have : IsSchemeTheoreticallyDominant π :=
    (isSchemeTheoreticallyDominant_iff_appTop_injective π).mpr π.appTop_injective_of_epi
  have : IsFinite (π ≫ cyclicForgetLevel R N ≫ (jLineNormalizationIso R).inv) := by
    rw [← Category.assoc, cyclicInvariantProjection_cyclicForgetLevel]
    infer_instance
  exact IsFinite.of_comp_of_isSchemeTheoreticallyDominant π _

/-- The forgetful morphism is open, including above the exceptional j-invariants. -/
theorem isOpenMap_cyclicForgetLevel : IsOpenMap (cyclicForgetLevel R N) := by
  let : Invertible ((1 : ℕ) : R) := invertibleOne.copy _ Nat.cast_one
  have := etale_gammaOneLevelThreeToLevelOne_base B N
    ((EllObj.universalLevelThree B).structureMap.natCast_residueField_ne_zero_of_invertible N)
  have ho : IsOpenMap (cyclicInvariantProjection B 1) :=
    InvariantQuotient.isOpenMap_projection
      (hasInvariantAffineCover_gammaOneLevelThreeBaseAction B 1)
  apply IsOpenMap.of_comp (cyclicInvariantProjection B N).continuous
    (Surjective.surj (f := cyclicInvariantProjection B N))
  rw [← TopCat.coe_comp, ← Scheme.Hom.comp_base, cyclicInvariantProjection_cyclicForgetLevel]
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp]
  exact ((cyclicForgetLevel R 1).isOpenMap.comp ho).comp
    (gammaOneLevelThreeToLevelOne B N).base.isOpenMap

end TauCeti.ModularForm
