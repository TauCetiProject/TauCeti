/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sections.Surjectivity
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sections.Image
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ZeroLocus
import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-!
# Restriction to a closed projective quotient

For a homogeneous ideal `I`, `HomogeneousIdeal.projRestriction` maps the direct image of the
ambient twist to the direct image of the quotient twist. Whenever the canonical comparison of
twists is invertible, the section comparison identifies the restriction maps as well as their
targets. It suffices that the images of degree-one elements give a cover of the quotient.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules MonoidalCategory

universe u

namespace HomogeneousIdeal

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] (I : HomogeneousIdeal 𝒜) (d : ℤ)

local notation "p" => Proj.toSpecCoeff 𝒜
local notation "hf" => (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective)

/-- Restriction to the projective quotient, viewed as a morphism on the affine base. -/
def projRestriction :
    (pushforward p).obj (Proj.twistingSheaf 𝒜 d) ⟶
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

/-- Restriction on the affine base vanishes on a form exactly when its image under
the map of twisting sheaves vanishes on the ambient projective scheme. -/
theorem projRestriction_app_top_eq_zero_iff_twistingSheafMap_app_top_eq_zero
    {n : ℕ} (r : 𝒜 n) :
    (I.projRestriction n).app ⊤ (Proj.toTwistingSheaf _ (rfl : (n : ℤ) = n) (p ⁻¹ᵁ ⊤) r) = 0 ↔
    (Proj.twistingSheafMap I.quotientGradingMk
      (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective) (n : ℤ)).app ⊤
        (Proj.toTwistingSheaf _ (rfl : (n : ℤ) = n) ⊤ r) = 0 := by
  rw [projRestriction_app]
  -- The inverse image of the whole base is definitionally the whole projective scheme.
  have h : ((pushforwardCongr I.projι_def).inv.app
      (Proj.twistingSheaf I.quotientGrading (n : ℤ))).app (p ⁻¹ᵁ ⊤) =
      𝟙 Γ(Proj.twistingSheaf I.quotientGrading (n : ℤ), ⊤) :=
    pushforwardCongr_hom_app_top I.projι_def.symm _
  -- The composite lands in sections of the iterated pushforward over the whole base.
  -- Matching `h` requires unfolding that carrier to sections over the whole quotient.
  erw [ConcreteCategory.comp_apply, h]
  -- The identity acts trivially, and the input form over `p ⁻¹ᵁ ⊤` is the one over `⊤`.
  rfl

/-- In a fixed degree, a factorization of restriction maps forces each form in the first
ideal to vanish as a section of the twist on the second projective quotient. -/
theorem twistingSheafMap_app_top_eq_zero_of_projRestriction_factors
    (I J : HomogeneousIdeal 𝒜) {d : ℕ} (r : 𝒜 d)
    (a : (pushforward p).obj ((pushforward I.projι).obj
      (Proj.twistingSheaf I.quotientGrading (d : ℤ))) ⟶
      (pushforward p).obj ((pushforward J.projι).obj
        (Proj.twistingSheaf J.quotientGrading (d : ℤ))))
    (ha : I.projRestriction d ≫ a = J.projRestriction d)
    (hr : r.val ∈ I.toIdeal) :
    (Proj.twistingSheafMap J.quotientGradingMk
      (irrelevant_le_map_of_surjective _ J.quotientGradingMk_surjective) (d : ℤ)).app ⊤
        (Proj.toTwistingSheaf _ (rfl : (d : ℤ) = d) ⊤ r) = 0 := by
  have hq : (⟨I.quotientGradingMk r, Graded.map_mem _ r.property⟩ : I.quotientGrading d) = 0 :=
    Subtype.ext ((I.quotientGradingMk_apply r).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hr))
  have hI := (I.projRestriction_app_top_eq_zero_iff_twistingSheafMap_app_top_eq_zero r).mpr
    (by rw [Proj.twistingSheafMap_app_toTwistingSheaf, hq]; exact map_zero _)
  apply (J.projRestriction_app_top_eq_zero_iff_twistingSheafMap_app_top_eq_zero r).mp
  let t : Γ((pushforward p).obj (Proj.twistingSheaf 𝒜 (d : ℤ)), ⊤) :=
    Proj.toTwistingSheaf _ (rfl : (d : ℤ) = d) (p ⁻¹ᵁ ⊤) r
  -- Both component maps evaluate the same section of the pushforward.
  change (I.projRestriction d).app ⊤ t = 0 at hI
  change (J.projRestriction d).app ⊤ t = 0
  rw [← ha, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hI, map_zero]

section Comparison

variable (hiso : IsIso (Proj.pullbackTwistingSheafMap I.quotientGradingMk
  (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective) d))

/-- Identify the quotient twist with the pullback via the canonical comparison. -/
def pullbackProjιTwistingSheafIso : (pullback I.projι).obj (Proj.twistingSheaf 𝒜 d) ≅
    Proj.twistingSheaf I.quotientGrading d :=
  have := hiso
  (pullbackCongr I.projι_def).app _ ≪≫
    asIso (Proj.pullbackTwistingSheafMap I.quotientGradingMk hf d)

/-- The isomorphism of twists is induced by the quotient map on the graded rings. -/
@[simp]
theorem pullbackProjιTwistingSheafIso_hom : (I.pullbackProjιTwistingSheafIso d hiso).hom =
    (pullbackCongr I.projι_def).hom.app _ ≫
      Proj.pullbackTwistingSheafMap I.quotientGradingMk hf d := by
  rfl

/-- The transported quotient map of twists is the transpose of the pullback comparison. -/
@[reassoc]
theorem unit_app_comp_pushforward_map_pullbackProjιTwistingSheafIso_hom :
    (pullbackPushforwardAdjunction I.projι).unit.app (Proj.twistingSheaf 𝒜 d) ≫
      (pushforward I.projι).map (I.pullbackProjιTwistingSheafIso d hiso).hom =
    Proj.twistingSheafMap I.quotientGradingMk hf d ≫ (pushforwardCongr I.projι_def).inv.app _ := by
  rw [pullbackProjιTwistingSheafIso_hom, unit_comp_pushforward_map_pullbackCongr_hom_app,
    Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap_assoc]

/-- The canonical comparison of twists identifies the sections of the closed family with
the sections of the quotient twist. -/
def projSectionIso :
    (pushforward (I.projι.ker.subschemeι ≫ p)).obj
      ((pullback I.projι.ker.subschemeι).obj ((pullback (𝟙 (Proj 𝒜))).obj
        (Proj.twistingSheaf 𝒜 d))) ≅
      (pushforward p).obj ((pushforward I.projι).obj (Proj.twistingSheaf I.quotientGrading d)) :=
  I.projι.closedFamilySectionIso p _ (I.pullbackProjιTwistingSheafIso d hiso)

/-- The section comparison is induced by pulling back the twist along the projective inclusion. -/
theorem projSectionIso_def : I.projSectionIso d hiso =
    I.projι.closedFamilySectionIso p _ (I.pullbackProjιTwistingSheafIso d hiso) := (rfl)

/-- The section comparison carries closed family restriction to projective restriction. -/
@[reassoc (attr := simp)]
theorem closedFamilySectionRestriction_comp_projSectionIso_hom :
    I.projι.ker.closedFamilySectionRestriction (IsPullback.of_id_fst (f := p)).toCommSq
      (Proj.twistingSheaf 𝒜 d) ≫ (I.projSectionIso d hiso).hom =
    (pullbackId (Spec (CommRingCat.of R))).hom.app _ ≫ I.projRestriction d := by
  rw [projSectionIso_def, Scheme.Hom.closedFamilySectionRestriction_comp_closedFamilySectionIso_hom,
    unit_app_comp_pushforward_map_pullbackProjιTwistingSheafIso_hom, projRestriction_def]
  -- The object of the composite pushforward unfolds to the iterated direct image.
  rfl

include hiso in
/-- An invertible comparison of twists identifies epimorphic
closed family restriction with epimorphic projective restriction. -/
theorem epi_closedFamilySectionRestriction_iff_epi_projRestriction :
    Epi (I.projι.ker.closedFamilySectionRestriction
      (IsPullback.of_id_fst (f := p)).toCommSq (Proj.twistingSheaf 𝒜 d)) ↔
    Epi (I.projRestriction d) := by
  rw [← epi_comp_iff_of_isIso _ (I.projSectionIso d hiso).hom,
    I.closedFamilySectionRestriction_comp_projSectionIso_hom]
  exact epi_comp_iff_of_epi ((pullbackId (Spec (CommRingCat.of R))).hom.app
    ((pushforward p).obj (Proj.twistingSheaf 𝒜 d))) (I.projRestriction d)

end Comparison

/-- Suppose degree-one standard opens cover the ambient projective scheme and the closed family
is quasi-compact over the base. Projective restriction is an epimorphism if first cohomology of
the twisted ideal vanishes. -/
theorem epi_projRestriction {ι : Type*} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) [QuasiCompact (I.projι.ker.subschemeι ≫ p)]
    (hI : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 d ⊗ I.projι.ker.sheaf) 1)) :
    Epi (I.projRestriction d) := by
  have hiso := Proj.isIso_pullbackTwistingSheafMap I.quotientGradingMk hf a ha hcover d
  apply (I.epi_closedFamilySectionRestriction_iff_epi_projRestriction d hiso).mp
  let J := I.projι.ker
  let L : FiniteLocallyFreeSheaf (Proj 𝒜) :=
    (InvertibleSheaf.toFiniteLocallyFree (Proj 𝒜)).obj
      ⟨Proj.twistingSheaf 𝒜 d, Proj.isInvertible_twistingSheaf_of_iSup_eq_top a ha hcover d⟩
  let w := (IsPullback.of_id_fst (f := p)).toCommSq
  have := isIso_pushforwardBaseChange_app_of_isOpenImmersion (IsPullback.of_id_fst (f := p)) L.obj
  have hs : Function.Surjective (((pushforwardBaseChange w).app L.obj).app ⊤) :=
    (ConcreteCategory.bijective_of_isIso _).surjective
  -- Forgetting the invertible structure retains the underlying twisting sheaf.
  have hL : L.obj = Proj.twistingSheaf 𝒜 d := rfl
  rw [← hL] at hI ⊢
  exact J.epi_closedFamilySectionRestriction_of_quasiCompact w L.obj hs
    ((subsingleton_cohomology_congr
      (whiskerRightIso ((pullbackId (Proj 𝒜)).app L.obj) J.sheaf) 1).mpr hI)

end HomogeneousIdeal
