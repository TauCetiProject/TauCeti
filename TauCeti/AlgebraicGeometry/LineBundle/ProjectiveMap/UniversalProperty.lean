/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ext

/-!
# Universal property of polynomial projective space

A generating family of sections of an invertible sheaf determines a unique morphism over the
coefficient ring to polynomial projective space, characterized by an isomorphism of the pulled-back
`𝒪(1)` with the line bundle carrying the coordinate sections to the given sections
(`eq_projectiveMap_of_pullback`, `existsUnique_projectiveMap`). Since a morphism out of the
pullback of `𝒪(1)` is determined by its values on the pulled-back coordinates, the identifying
isomorphism is unique as well. Such an isomorphism along `g` induces one along `f ≫ g` carrying
the coordinates to the pulled-back sections, so precomposing the projective map with a morphism
`f` gives the projective map of the sections pulled back along `f` (`comp_projectiveMap`).
The projective map depends only on the line bundle with its sections up to isomorphism
(`projectiveMap_eq_of_iso`), so two points `x` and `y` have the same image if some isomorphism
`x^* L ≅ y^* L` matches the pulled-back sections (`comp_projectiveMap_eq_of_iso`), and an
endomorphism `f` over `Spec R` fixes the projective map if some isomorphism `f^* L ≅ L` carries
the pulled-back sections to a unit multiple of the sections
(`comp_projectiveMap_eq_of_pullback_iso`).

The characterization of a morphism by such an isomorphism adapts
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/CoordinateChange.lean`. The uniqueness
of the comparison generalizes `eq_pullbackTwistingSheafOneToProjectiveSpace_hom_iff` of
`QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/TwistingSheaf.lean`.
See [Stacks, Lemma 27.13.1](https://stacks.math.columbia.edu/tag/01NE).
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {R I : Type u} [CommRing R]
  (s : I → Γ(L.obj, ⊤))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "𝒯" => Proj.twistingSheaf 𝒜 1
local notation "D[" i "]" => Proj.basicOpen 𝒜 (MvPolynomial.X i)
local notation "coord" => Proj.polynomialCoordinateSection (R := R) (I := I)

private noncomputable def variable₁ (i : I) : 𝒜 1 :=
  ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩

/-- A morphism equipped with a twisting-sheaf comparison carrying a tautological coordinate
to a given section pulls the coordinate open back to its nonvanishing locus. -/
theorem preimage_basicOpen_eq_nonvanishingLocus_of_pullback (g : X ⟶ Proj 𝒜)
    (e : (Scheme.Modules.pullback g).obj 𝒯 ≅ L.obj) (i : I)
    (hs : e.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) = s i) :
    g ⁻¹ᵁ D[i] = L.obj.nonvanishingLocus (s i) := by
  rw [← hs, Proj.polynomialCoordinateSection_def]
  exact g.preimage_basicOpen_eq_nonvanishingLocus_toTwistingSheaf (variable₁ (R := R))
    (Proj.iSup_basicOpen_X_eq_top R I) 1 e (variable₁ (R := R) i)

/-- If a twisting-sheaf comparison carries the pulled-back coordinates to the given sections,
those sections generate the line bundle. -/
theorem iSup_nonvanishingLocus_eq_top_of_pullback (g : X ⟶ Proj 𝒜)
    (e : (Scheme.Modules.pullback g).obj 𝒯 ≅ L.obj)
    (hs : ∀ i, e.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) = s i) :
    ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤ := by
  have h (i : I) := L.preimage_basicOpen_eq_nonvanishingLocus_of_pullback s g e i (hs i)
  simpa only [h] using g.iSup_preimage_eq_top (Proj.iSup_basicOpen_X_eq_top R I)

/-- A map over the coefficient ring is the projective map of the given sections if a
twisting-sheaf isomorphism sends the pulled-back coordinates to those sections. -/
theorem eq_projectiveMap_of_pullback (c : R →+* Γ(X, ⊤)) (g : X ⟶ Proj 𝒜)
    (hg : g ≫ Proj.toSpecCoeff 𝒜 = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c))
    (e : (Scheme.Modules.pullback g).obj 𝒯 ≅ L.obj)
    (hs : ∀ i, e.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) = s i) :
    g = L.projectiveMap s c (L.iSup_nonvanishingLocus_eq_top_of_pullback s g e hs) := by
  have hcover := L.iSup_nonvanishingLocus_eq_top_of_pullback s g e hs
  refine Scheme.Hom.ext_of_pullback_toTwistingSheaf_one (variable₁ (R := R))
    MvPolynomial.adjoin_range_X g _ (hg.trans (L.projectiveMap_toSpecCoeff s c hcover).symm) e
    (L.projectiveMapPullbackTwistingSheafIso s c hcover) fun i ↦ ?_
  simpa only [variable₁, ← Proj.polynomialCoordinateSection_def,
    Scheme.Hom.pullbackSectionsLE_top] using
    (hs i).trans (L.projectiveMapPullbackTwistingSheafIso_hom_coordinate_top s c hcover i).symm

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
  have he (i : I) : e.hom.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) =
      s i := by
    rw [Scheme.Hom.pullbackSectionsLE_top]
    exact L.projectiveMapPullbackTwistingSheafIso_hom_coordinate_top s c hcover i
  refine ⟨g, ⟨L.projectiveMap_toSpecCoeff s c hcover, e, he, ?_⟩, ?_⟩
  · intro e' he'
    exact Iso.ext (g.pullbackPolynomialTwistingSheaf_hom_ext _ _ fun i ↦
      (he' i).trans (he i).symm)
  · rintro g' ⟨hg', e', hs', -⟩
    exact L.eq_projectiveMap_of_pullback s c g' hg' e' hs'

/-- The projective map of the sections `s i` of `L` is the projective map of the sections `t i`
of `N` if some isomorphism `L ≅ N` maps each `s i` to `t i`. -/
theorem projectiveMap_eq_of_iso (c : R →+* Γ(X, ⊤))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) {N : InvertibleSheaf X}
    {t : I → Γ(N.obj, ⊤)} (hN : ⨆ i, N.obj.nonvanishingLocus (t i) = ⊤) (e : L.obj ≅ N.obj)
    (he : ∀ i, e.hom.app ⊤ (s i) = t i) :
    L.projectiveMap s c hcover = N.projectiveMap t c hN :=
  N.eq_projectiveMap_of_pullback t c _ (L.projectiveMap_toSpecCoeff s c hcover)
    (L.projectiveMapPullbackTwistingSheafIso s c hcover ≪≫ e) fun i ↦
      (congrArg (e.hom.app ⊤) (by
        rw [Scheme.Hom.pullbackSectionsLE_top]
        exact L.projectiveMapPullbackTwistingSheafIso_hom_coordinate_top s c hcover i)).trans
        (he i)

/-- The projective map of the pulled-back sections is the composite of the original projective
map with the morphism used for pullback. -/
theorem comp_projectiveMap (c : R →+* Γ(X, ⊤))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) {Y : Scheme.{u}} (f : Y ⟶ X) :
    f ≫ L.projectiveMap s c hcover =
      ((InvertibleSheaf.pullback f).obj L).projectiveMap
        (fun i ↦ f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (s i))
        (f.appTop.hom.comp c) (L.iSup_nonvanishingLocus_pullbackSectionsLE_eq_top s hcover f) := by
  let g := L.projectiveMap s c hcover
  obtain ⟨e, he⟩ := g.exists_pullbackIso_comp_of_pullback 𝒯 ⊤ f ⊤ g.preimage_top.ge
    (L.projectiveMapPullbackTwistingSheafIso s c hcover) (coord ⊤) s
    (fun i ↦ by
      rw [Scheme.Hom.pullbackSectionsLE_top]
      exact L.projectiveMapPullbackTwistingSheafIso_hom_coordinate_top s c hcover i)
    f.preimage_top.ge
  refine ((InvertibleSheaf.pullback f).obj L).eq_projectiveMap_of_pullback _ _ (f ≫ g) ?_ e he
  rw [Category.assoc, L.projectiveMap_toSpecCoeff, Scheme.toSpecΓ_naturality_assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_hom f.appTop, ← CommRingCat.ofHom_comp]

/-- Two points `x` and `y` of `X`, with the same composite with the coefficient map, have the
same image under the projective map of the sections `s i` of `L` if some isomorphism
`x^* L ≅ y^* L` maps the pull-back of each `s i` along `x` to its pull-back along `y`. -/
theorem comp_projectiveMap_eq_of_iso (c : R →+* Γ(X, ⊤))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) {T : Scheme.{u}} {x y : T ⟶ X}
    (hxy : x.appTop.hom.comp c = y.appTop.hom.comp c)
    (e : (Scheme.Modules.pullback x).obj L.obj ≅ (Scheme.Modules.pullback y).obj L.obj)
    (he : ∀ i, e.hom.app ⊤ (x.pullbackSectionsLE L.obj ⊤ ⊤ x.preimage_top.ge (s i)) =
      y.pullbackSectionsLE L.obj ⊤ ⊤ y.preimage_top.ge (s i)) :
    x ≫ L.projectiveMap s c hcover = y ≫ L.projectiveMap s c hcover := by
  rw [L.comp_projectiveMap s c hcover x, L.comp_projectiveMap s c hcover y, ← hxy]
  exact projectiveMap_eq_of_iso _ _ _ _ _ e he

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {R I : Type u} [CommRing R] {G : Over (Spec (.of R))} {L : InvertibleSheaf G.left}
  {s : I → Γ(L.obj, ⊤)}

/-- **Projective-map invariance under pull-back isomorphisms.** Let `f` be an endomorphism of `G`
over `Spec R` with an isomorphism `f^* L ≅ L` carrying each pulled-back section `f^* s i` to
`a • s i`, for some `a : R` whose image in the global functions of `G` is a unit. Then
precomposing the projective map of the sections `s i` with `f` leaves it unchanged. -/
theorem comp_projectiveMap_eq_of_pullback_iso (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    (f : G ⟶ G) (e : (Scheme.Modules.pullback f.left).obj L.obj ≅ L.obj) {a : R}
    (ha : IsUnit (baseRingToGlobalSections R G.left a))
    (he : ∀ i, e.hom.app ⊤ (f.left.pullbackSectionsLE L.obj ⊤ ⊤ f.left.preimage_top.ge (s i)) =
      a • s i) :
    f.left ≫ L.projectiveMap s (baseRingToGlobalSections R G.left) hcover =
      L.projectiveMap s (baseRingToGlobalSections R G.left) hcover := by
  have hfR : f.left.appTop.hom.comp (baseRingToGlobalSections R G.left) =
      baseRingToGlobalSections R G.left :=
    RingHom.ext fun r ↦ f.left.appTop_baseRingToGlobalSections r
  -- the isomorphism `f^* L ≅ L` followed by division by the unit `a`
  let e' : (Scheme.Modules.pullback f.left).obj L.obj ≅ L.obj :=
    e ≪≫ asIso (L.obj.globalSectionsSmul ↑ha.unit⁻¹)
  have he' (i : I) :
      e'.hom.app ⊤ (f.left.pullbackSectionsLE L.obj ⊤ ⊤ f.left.preimage_top.ge (s i)) = s i := by
    simp only [e', Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      asIso_hom, globalSectionsSmul_app_top_apply]
    rw [he i, base_smul_globalSections, smul_smul, ha.val_inv_mul, one_smul]
  rw [L.comp_projectiveMap s (baseRingToGlobalSections R G.left) hcover f.left, hfR]
  exact projectiveMap_eq_of_iso _ _ _ _ _ e' he'

end TauCeti.AlgebraicGeometry.InvertibleSheaf
