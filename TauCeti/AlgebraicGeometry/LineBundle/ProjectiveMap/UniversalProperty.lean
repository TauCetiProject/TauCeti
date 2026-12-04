/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.MorphismExt
import TauCeti.CategoryTheory.Thin

/-!
# The tautological quotient of polynomial projective space

A generating family of sections of an invertible sheaf determines a unique morphism over the
coefficient ring to polynomial projective space. Pullback of the coordinate sections of `𝒪(1)`
recovers the given sections, and the isomorphism identifying the sections is unique.

The converse to the twisting-sheaf comparison adapts
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/CoordinateChange.lean`.
See [Stacks, Lemma 27.13.1](https://stacks.math.columbia.edu/tag/01NE).
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {R I : Type u} [CommRing R]
  (s : I → Γ(L.obj, ⊤))

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "𝒯" => Proj.twistingSheaf 𝒜 1
local notation "D[" i "]" => Proj.basicOpen 𝒜 (MvPolynomial.X i)
local notation "coord" => Proj.polynomialCoordinateSection (R := R) (I := I)

/-- A morphism equipped with a twisting-sheaf comparison carrying the tautological coordinates
to the given sections pulls the coordinate opens back to their nonvanishing loci. -/
theorem preimage_basicOpen_eq_nonvanishingLocus_of_pullback (g : X ⟶ Proj 𝒜)
    (e : (Scheme.Modules.pullback g).obj 𝒯 ≅ L.obj)
    (hs : ∀ i, e.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) = s i)
    (i : I) :
    g ⁻¹ᵁ D[i] = L.obj.nonvanishingLocus (s i) := by
  rw [← hs i, nonvanishingLocus_hom_app, g.nonvanishingLocus_pullbackSectionsLE,
    Proj.nonvanishingLocus_polynomialCoordinateSection, top_inf_eq]

private theorem appLE_awayXRatio_eq_sectionRatio_of_pullback (g : X ⟶ Proj 𝒜)
    (e : (Scheme.Modules.pullback g).obj 𝒯 ≅ L.obj)
    (hs : ∀ i, e.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) = s i)
    (i j : I) :
    g.appLE D[i] (L.obj.nonvanishingLocus (s i))
        (L.preimage_basicOpen_eq_nonvanishingLocus_of_pullback s g e hs i).ge
        (Proj.awayToSection 𝒜 (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
      L.sectionRatio s i j := by
  let V := L.obj.nonvanishingLocus (s i)
  have hV : V ≤ g ⁻¹ᵁ D[i] :=
    (L.preimage_basicOpen_eq_nonvanishingLocus_of_pullback s g e hs i).ge
  have he (k : I) : e.hom.app V (g.pullbackSectionsLE 𝒯 D[i] V hV (coord D[i] k)) =
      L.sectionOnNonvanishing s i k := by
    rw [← Proj.res_polynomialCoordinateSection (D[i]).leTop,
      g.pullbackSectionsLE_map, L.sectionOnNonvanishing_def, ← hs k,
      ← e.hom.naturality_apply, g.presheaf_map_pullbackSectionsLE]
  apply (L.eq_sectionRatio_iff s i j _).mpr
  have hr := congrArg (e.hom.app V ∘ g.pullbackSectionsLE 𝒯 D[i] V hV)
    (Proj.awayXRatio_smul_polynomialCoordinateSection (R := R) i j)
  simpa only [Function.comp_apply, map_smulₛₗ, Hom.app_smul, he] using hr

/-- A map over the coefficient ring is the projective map of the given sections if a
twisting-sheaf isomorphism sends the pulled-back coordinates to those sections. -/
theorem eq_projectiveMap_of_pullback (c : R →+* Γ(X, ⊤))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (g : X ⟶ Proj 𝒜)
    (hg : g ≫ Proj.toSpecCoeff 𝒜 = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c))
    (e : (Scheme.Modules.pullback g).obj 𝒯 ≅ L.obj)
    (hs : ∀ i, e.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) = s i) :
    g = L.projectiveMap s c hcover := by
  refine g.eq_of_appLE_awayXRatio _ (hg.trans (L.projectiveMap_toSpecCoeff s c hcover).symm)
    (fun i ↦ L.obj.nonvanishingLocus (s i)) hcover
    (fun i ↦ (L.preimage_basicOpen_eq_nonvanishingLocus_of_pullback s g e hs i).ge)
    (fun i ↦ (L.projectiveMap_preimage_basicOpen s c hcover i).ge) fun i j ↦ ?_
  rw [L.appLE_awayXRatio_eq_sectionRatio_of_pullback s g e hs,
    L.projectiveMap_appLE_awayXRatio]

/-- Pullback of the coordinate sections generates the pulled-back twisting sheaf, so an
isomorphism from it to a fixed line bundle is determined by its values on those sections. -/
theorem pullbackPolynomialTwistingSheafIso_ext (g : X ⟶ Proj 𝒜)
    (e e' : (Scheme.Modules.pullback g).obj 𝒯 ≅ L.obj)
    (h : ∀ i, e.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) =
      e'.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i))) :
    e = e' := by
  apply Iso.ext
  refine hom_ext_of_iSup_nonvanishingLocus_eq_top ?_ _ _ h
  simp only [g.nonvanishingLocus_pullbackSectionsLE,
    Proj.nonvanishingLocus_polynomialCoordinateSection, top_inf_eq]
  exact g.iSup_preimage_eq_top (Proj.iSup_basicOpen_X_eq_top R I)

/-- The projective map is the unique morphism over the coefficient ring admitting an
isomorphism that sends its coordinate sections to the given generators. That isomorphism
is unique as well. -/
theorem existsUnique_projectiveMap (c : R →+* Γ(X, ⊤))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    ∃! g : X ⟶ Proj 𝒜,
      g ≫ Proj.toSpecCoeff 𝒜 = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) ∧
        ∃! e : (Scheme.Modules.pullback g).obj 𝒯 ≅ L.obj,
          ∀ i, e.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) = s i := by
  let g := L.projectiveMap s c hcover
  let e := L.projectiveMapPullbackTwistingSheafIso s c hcover
  have he (i : I) :
      e.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) = s i := by
    simpa only [CategoryTheory.Functor.map_apply_eq_self] using
      L.projectiveMapPullbackTwistingSheafIso_hom_coordinate s c hcover ⊤
        (V := ⊤) g.preimage_top.ge i
  refine ⟨g, ⟨L.projectiveMap_toSpecCoeff s c hcover, e, he, ?_⟩, ?_⟩
  · intro e' he'
    exact L.pullbackPolynomialTwistingSheafIso_ext g e' e fun i ↦ (he' i).trans (he i).symm
  · rintro g' ⟨hg', e', hs', -⟩
    exact L.eq_projectiveMap_of_pullback s c hcover g' hg' e' hs'

/-- The projective map of the pulled-back sections is the composite of the original projective
map with the morphism used for pullback. The sections still generate the pulled-back line bundle. -/
theorem comp_projectiveMap (c : R →+* Γ(X, ⊤))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) {Y : Scheme.{u}} (f : Y ⟶ X) :
    let M := (InvertibleSheaf.pullback f).obj L
    let t (i : I) := f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (s i)
    ∃ ht : ⨆ i, M.obj.nonvanishingLocus (t i) = ⊤,
      f ≫ L.projectiveMap s c hcover = M.projectiveMap t (f.appTop.hom.comp c) ht := by
  intro M t
  let g := L.projectiveMap s c hcover
  let d := L.projectiveMapPullbackTwistingSheafIso s c hcover
  let e : (Scheme.Modules.pullback (f ≫ g)).obj 𝒯 ≅ (Scheme.Modules.pullback f).obj L.obj :=
    ((Scheme.Modules.pullbackComp f g).app 𝒯).symm ≪≫ (Scheme.Modules.pullback f).mapIso d
  have he (i : I) :
      e.hom.app ⊤ ((f ≫ g).pullbackSectionsLE 𝒯 ⊤ ⊤ (f ≫ g).preimage_top.ge (coord ⊤ i)) =
        t i := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
      Hom.comp_app, ConcreteCategory.comp_apply]
    rw [Scheme.Hom.pullbackSectionsLE_comp g 𝒯 ⊤ f ⊤ g.preimage_top.ge f.preimage_top.ge,
      Scheme.Hom.pullbackSectionsLE_naturality]
    simp only [d, g, L.projectiveMapPullbackTwistingSheafIso_hom_coordinate,
      Functor.map_apply_eq_self, t]
  have ht : ⨆ i, M.obj.nonvanishingLocus (t i) = ⊤ := by
    simpa only [M.preimage_basicOpen_eq_nonvanishingLocus_of_pullback t (f ≫ g) e he] using
      (f ≫ g).iSup_preimage_eq_top (Proj.iSup_basicOpen_X_eq_top R I)
  refine ⟨ht, M.eq_projectiveMap_of_pullback t _ ht (f ≫ g) ?_ e he⟩
  rw [Category.assoc, L.projectiveMap_toSpecCoeff, Scheme.toSpecΓ_naturality_assoc,
    ← Spec.map_comp]
  exact congrArg (fun a : CommRingCat.of R ⟶ Γ(Y, ⊤) ↦ Y.toSpecΓ ≫ Spec.map a)
    (CommRingCat.hom_ext rfl)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
