/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pushforward.SchematicImage
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Twists
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Restriction to a closed projective family

The restriction of a twist to a projective quotient by homogeneous equations agrees with
restriction to the closed subscheme defined by the kernel of the embedding. The comparison
identifies the restriction maps as well as their targets, over arbitrary coefficient rings.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace HomogeneousIdeal

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {n : ℕ}

local notation "A₀" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "p" => Proj.toSpecCoeff A₀

variable (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) (d : ℤ)

local notation "hf" => (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective)

/-- Restriction to the projective quotient, viewed as a morphism on the affine base. -/
def projRestriction :
    (pushforward p).obj (Proj.twistingSheaf A₀ d) ⟶
      (pushforward p).obj ((pushforward I.projι).obj (Proj.twistingSheaf I.quotientGrading d)) :=
  (pushforward p).map (Proj.twistingSheafMap I.quotientGradingMk hf d ≫
    (pushforwardCongr I.projι_def).inv.app _)

/-- Restriction is the direct image of the morphism of twisting sheaves. -/
theorem projRestriction_def : I.projRestriction d =
    (pushforward p).map (Proj.twistingSheafMap I.quotientGradingMk hf d ≫
      (pushforwardCongr I.projι_def).inv.app _) := (rfl)

/-- On an open of the base, restriction is evaluated on its inverse image in projective space. -/
theorem projRestriction_app (U : (Spec (CommRingCat.of R)).Opens) :
    (I.projRestriction d).app U =
      (Proj.twistingSheafMap I.quotientGradingMk hf d).app (p ⁻¹ᵁ U) ≫
        ((pushforwardCongr I.projι_def).inv.app _).app (p ⁻¹ᵁ U) := by
  rw [projRestriction_def, pushforward_map_app, Hom.comp_app]

/-- The section sheaf of the closed family is identified with the sections of the quotient twist. -/
def projSectionIso :
    (pushforward (I.projι.ker.subschemeι ≫ p)).obj
      ((pullback I.projι.ker.subschemeι).obj ((pullback (𝟙 (Proj A₀))).obj
        (Proj.twistingSheaf A₀ d))) ≅
      (pushforward p).obj ((pushforward I.projι).obj (Proj.twistingSheaf I.quotientGrading d)) :=
  I.projι.closedFamilySectionIso p _ (I.pullbackProjιTwistingSheafIso d)

/-- The section comparison is induced by pulling back the twist along the projective inclusion. -/
theorem projSectionIso_def : I.projSectionIso d =
    I.projι.closedFamilySectionIso p _ (I.pullbackProjιTwistingSheafIso d) := (rfl)

/-- The section comparison carries closed family restriction to projective restriction. -/
@[reassoc]
theorem closedFamilySectionRestriction_comp_projSectionIso_hom :
    I.projι.ker.closedFamilySectionRestriction (IsPullback.of_id_fst (f := p))
      (Proj.twistingSheaf A₀ d) ≫ (I.projSectionIso d).hom =
    (pullbackId (Spec (CommRingCat.of R))).hom.app _ ≫ I.projRestriction d := by
  rw [projSectionIso_def, projRestriction_def]
  apply I.projι.closedFamilySectionRestriction_comp_closedFamilySectionIso_hom
  rw [unit_app_comp_pushforward_map_pullbackProjιTwistingSheafIso_hom]

end HomogeneousIdeal
