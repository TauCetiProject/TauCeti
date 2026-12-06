/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Changes of homogeneous coordinates for projective maps

Postcomposition with a graded substitution of homogeneous coordinates is given by evaluating
the substituted linear forms in the generating sections of the line bundle. This compares
the maps obtained from different frames of a linear system.

Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/CoordinateChange.lean`.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {R I : Type u} [CommRing R]
  (s : I → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))
  (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "g" => L.projectiveMap s c hcover
local notation "e" => L.projectiveMapPullbackTwistingSheafIso s c hcover

variable {S J : Type u} [CommRing S]

local notation "ℬ" => MvPolynomial.homogeneousSubmodule J S
local notation "𝒰" => Proj.twistingSheaf ℬ 1

private theorem exists_pullbackIso_comp_map (F : ℬ →+*ᵍ 𝒜)
    (hF : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map F) :
    ∃ φ : (Scheme.Modules.pullback (g ≫ Proj.map F hF)).obj 𝒰 ≅ L.obj, ∀ j,
      φ.hom.app ⊤ ((g ≫ Proj.map F hF).pullbackSectionsLE 𝒰 ⊤ ⊤
        (g ≫ Proj.map F hF).preimage_top.ge (Proj.polynomialCoordinateSection ⊤ j)) =
      L.evalProjectiveLinearForm s c
        ⟨F (MvPolynomial.X j), F.map_mem (MvPolynomial.X_mem_homogeneousSubmodule j)⟩ := by
  let p := Proj.map F hF
  let E := Proj.pullbackTwistingSheafIso F hF MvPolynomial.X
    MvPolynomial.X_mem_homogeneousSubmodule (Proj.iSup_basicOpen_X_eq_top S J) 1
  have hmap (j : J) : E.hom.app ⊤ (p.pullbackSectionsLE 𝒰 ⊤ ⊤ p.preimage_top.ge
        (Proj.polynomialCoordinateSection ⊤ j)) =
      Proj.toTwistingSheaf 𝒜 (n := (1 : ℤ)) (j := 1) rfl ⊤
        ⟨F (MvPolynomial.X j), F.map_mem (MvPolynomial.X_mem_homogeneousSubmodule j)⟩ := by
    let x : ℬ 1 := ⟨MvPolynomial.X j, MvPolynomial.X_mem_homogeneousSubmodule j⟩
    have h := Proj.pullbackTwistingSheafMap_app_pullbackSections F hF 1 ⊤
      (Proj.toTwistingSheaf ℬ (rfl : (1 : ℤ) = 1) ⊤ x)
    have hform := Proj.comap_toTwistingSheaf F hF (U := ⊤) (V := ⊤)
      Set.Subset.rfl (rfl : (1 : ℤ) = 1) x
    dsimp only [E, p]
    rw [Proj.pullbackTwistingSheafIso_hom, Scheme.Hom.pullbackSectionsLE_top,
      Proj.polynomialCoordinateSection_def]
    exact h.trans hform
  obtain ⟨φ, hφ⟩ := p.exists_pullbackIso_comp_of_pullback 𝒰 ⊤ g ⊤ p.preimage_top.ge E _ _ hmap
    (g).preimage_top.ge
  refine ⟨φ ≪≫ e, fun j ↦ ?_⟩
  rw [Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply, hφ,
    ← L.evalProjectiveLinearForm_apply s c hcover]

/-- The linear forms substituted for the homogeneous coordinates by a graded map, evaluated on a
generating family of sections, again generate the line bundle. -/
theorem iSup_nonvanishingLocus_evalProjectiveLinearForm_eq_top
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (F : ℬ →+*ᵍ 𝒜)
    (hF : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map F) :
    ⨆ j, L.obj.nonvanishingLocus (L.evalProjectiveLinearForm s c
      ⟨F (MvPolynomial.X j), F.map_mem (MvPolynomial.X_mem_homogeneousSubmodule j)⟩) = ⊤ := by
  obtain ⟨φ, hφ⟩ := L.exists_pullbackIso_comp_map s c hcover F hF
  exact L.iSup_nonvanishingLocus_eq_top_of_pullback _ _ φ hφ

/-- Postcomposing the morphism from a generating family of sections with the projective map of
a graded substitution evaluates the substituted linear forms in the same sections. The
coefficient homomorphism is the degree-zero part of the substitution followed by the original
one. -/
theorem projectiveMap_comp_map (F : ℬ →+*ᵍ 𝒜)
    (hF : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map F) :
    g ≫ Proj.map F hF = L.projectiveMap
      (fun j ↦ L.evalProjectiveLinearForm s c
        ⟨F (MvPolynomial.X j), F.map_mem (MvPolynomial.X_mem_homogeneousSubmodule j)⟩)
      (c.comp (MvPolynomial.constantCoeff.comp (F.toRingHom.comp MvPolynomial.C)))
      (L.iSup_nonvanishingLocus_evalProjectiveLinearForm_eq_top s c hcover F hF) := by
  obtain ⟨φ, hφ⟩ := L.exists_pullbackIso_comp_map s c hcover F hF
  refine L.eq_projectiveMap_of_pullback _ _ (g ≫ Proj.map F hF) ?_ φ hφ
  rw [Category.assoc, Proj.map_toSpecCoeff_polynomial, L.projectiveMap_toSpecCoeff_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
