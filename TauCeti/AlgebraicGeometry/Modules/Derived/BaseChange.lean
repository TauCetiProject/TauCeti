/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Exact
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
public import TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion
public import TauCeti.AlgebraicGeometry.Modules.Derived.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Open base change for total direct images and derived pullbacks

For a morphism `f : X ⟶ Y` and an open `U` of `Y`, restricting `Rf_*` to `U` agrees with
the total direct image along `f ∣_ U` of the restriction to `f ⁻¹ᵁ U`.
The natural isomorphism `AlgebraicGeometry.Scheme.Hom.restrictTotalDirectImageIso`
holds for unbounded complexes, with no assumptions on `f`.

Restriction is exact and preserves K-injective complexes. These two properties allow the
underived open base change isomorphism `TauCeti.AlgebraicGeometry.restrictPushforwardIso`
to pass to unbounded right derived functors. This is the locality input for studying
quasi-coherence of total direct images on affine opens of the target.

Similarly, restricting the derived pullback `Lf^*` to `f ⁻¹ᵁ U` is the derived pullback along
`f ∣_ U` of the restriction to `U`
(`AlgebraicGeometry.Scheme.Hom.restrictDerivedPullbackIso`), compatibly with shifts. This follows
from the composition of derived pullbacks, as derived pullback along an open immersion is derived
restriction.

`Scheme.Opens.restrictTotalDirectImageIsoInf` compares restriction of a total direct image from
one open to another with the total direct image from their intersection. So the total direct image
from `U` vanishes on `V` if and only if the object vanishes on `U ⊓ V`
(`Scheme.Opens.isZero_derivedRestrict_totalDirectImage_obj_iff`). On a two-open cover,
this implies that a derived object vanishing on one open is the total direct image of its
restriction to the other.

`Scheme.Hom.exists_totalDirectImage_two_opens_triangles` supplies the two distinguished
triangles for a two-open cover after total direct image, with their common cone identified
up to isomorphism. They support both quasi-coherence and cohomological amplitude arguments.

## References

* [Stacks Project, Lemma 20.32.4](https://stacks.math.columbia.edu/tag/08FE), open base change.
* [Stacks Project, Lemma 36.4.1](https://stacks.math.columbia.edu/tag/08D5), whose proof begins
  by working locally on the target.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Functor

universe w₁ w₂ w₃ w₄ u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]
  [HasDerivedCategory.{w₂} Y.Modules] (f : X ⟶ Y) (U : Y.Opens)
  [HasDerivedCategory.{w₃} U.toScheme.Modules]
  [HasDerivedCategory.{w₄} (f ⁻¹ᵁ U).toScheme.Modules]

/-- **Open base change for the total direct image.** Restriction of `Rf_*` to an open `U` of
the target is the total direct image of restriction to its inverse image. -/
def restrictTotalDirectImageIso :
    f.totalDirectImage ⋙ U.ι.derivedRestrict ≅
      (f ⁻¹ᵁ U).ι.derivedRestrict ⋙ (f ∣_ U).totalDirectImage :=
  ((pushforward f).rightDerivedFunctorCompMapDerivedCategoryIso
    (Modules.restrictFunctor U.ι)).symm ≪≫
    NatIso.rightDerivedFunctor (TauCeti.AlgebraicGeometry.restrictPushforwardIso f U) ≪≫
    (Modules.restrictFunctor (f ⁻¹ᵁ U).ι).rightDerivedFunctorCompIso (pushforward (f ∣_ U))
      (fun I _ ↦ isKInjective_restrictFunctor_mapHomologicalComplex_obj _ I) ≪≫
    Functor.isoWhiskerRight
      (Modules.restrictFunctor (f ⁻¹ᵁ U).ι).rightDerivedFunctorIsoMapDerivedCategory
      (f ∣_ U).totalDirectImage

/-- The open base change isomorphism is induced by the ordinary open base change isomorphism:
its compatibility with the maps into total direct images, on the homotopy category. -/
@[reassoc]
lemma restrictTotalDirectImageIso_hom_app_fac (K : HomotopyCategory X.Modules (.up ℤ)) :
    U.ι.derivedRestrict.map ((pushforward f).rightDerivedFunctorUnith.app K) ≫
        (f.restrictTotalDirectImageIso U).hom.app (Qh.obj K) =
      (Modules.restrictFunctor U.ι).mapDerivedCategoryFactorsh.hom.app
          (((pushforward f).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((mapHomotopyCategoryCompIso
          (Iso.refl (pushforward f ⋙ Modules.restrictFunctor U.ι)) (.up ℤ)).hom.app K) ≫
        Qh.map ((NatIso.mapHomotopyCategory
          (TauCeti.AlgebraicGeometry.restrictPushforwardIso f U) (.up ℤ)).hom.app K) ≫
        Qh.map ((mapHomotopyCategoryCompIso
          (Iso.refl (Modules.restrictFunctor (f ⁻¹ᵁ U).ι ⋙ pushforward (f ∣_ U)))
          (.up ℤ)).inv.app K) ≫
        (pushforward (f ∣_ U)).rightDerivedFunctorUnith.app
          (((Modules.restrictFunctor (f ⁻¹ᵁ U).ι).mapHomotopyCategory (.up ℤ)).obj K) ≫
        (f ∣_ U).totalDirectImage.map
          ((Modules.restrictFunctor (f ⁻¹ᵁ U).ι).mapDerivedCategoryFactorsh.inv.app K) := by
  simp only [restrictTotalDirectImageIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, whiskerRight_app]
  rw [comp_rightDerivedFunctorCompMapDerivedCategoryIso_inv_app_assoc,
    NatIso.comp_rightDerivedFunctor_hom_app_assoc,
    comp_rightDerivedFunctorCompIso_hom_app_assoc, ← Functor.map_comp,
    comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app]

/-- **Open base change for the derived pullback.** Restricting `Lf^*` to the inverse image of an
open `U` of the target is the derived pullback along `f ∣_ U` of the restriction to `U`:
`(Lf^* K)|_{f⁻¹U} ≅ L(f ∣_ U)^* (K|_U)`, naturally in `K ∈ D(𝒪_Y)`. It is the composite of the
identifications of derived pullback along a composite
(`AlgebraicGeometry.Scheme.Hom.derivedPullbackCompIso`) for the two factorizations
`(f ⁻¹ᵁ U).ι ≫ f = f ∣_ U ≫ U.ι`, and of derived pullback along an open immersion with derived
restriction (`AlgebraicGeometry.Scheme.Hom.derivedPullbackIsoDerivedRestrict`). It is
characterized on classes of complexes by
`AlgebraicGeometry.Scheme.Hom.restrictDerivedPullbackIso_hom_app_fac`. -/
def restrictDerivedPullbackIso :
    f.derivedPullback ⋙ (f ⁻¹ᵁ U).ι.derivedRestrict ≅
      U.ι.derivedRestrict ⋙ (f ∣_ U).derivedPullback :=
  Functor.isoWhiskerLeft f.derivedPullback (derivedPullbackIsoDerivedRestrict _).symm ≪≫
    (derivedPullbackCompIso _ f).symm ≪≫ eqToIso (by rw [morphismRestrict_ι]) ≪≫
    derivedPullbackCompIso (f ∣_ U) U.ι ≪≫
    Functor.isoWhiskerRight (derivedPullbackIsoDerivedRestrict U.ι) _

/-- The open base change isomorphism for the derived pullback is induced by the underived
identification `(f^* K)|_{f⁻¹U} ≅ (f ∣_ U)^* (K|_U)`. On the class of a complex `K`, the
isomorphism followed by the comparison `L(f ∣_ U)^* (K|_U) ⟶ (f ∣_ U)^* (K|_U)` with termwise
pullback is the restriction of the comparison `Lf^* K ⟶ f^* K`, followed by the identification of
termwise pullbacks coming from `(f ⁻¹ᵁ U).ι ≫ f = f ∣_ U ≫ U.ι`. -/
@[reassoc]
lemma restrictDerivedPullbackIso_hom_app_fac (K : HomotopyCategory Y.Modules (.up ℤ)) :
    (f.restrictDerivedPullbackIso U).hom.app (Qh.obj K) ≫
        (f ∣_ U).derivedPullback.map ((derivedRestrictFactorshPullback U.ι).hom.app K) ≫
        (f ∣_ U).derivedPullbackCounit.app (((pullback U.ι).mapHomotopyCategory (.up ℤ)).obj K) =
      (f ⁻¹ᵁ U).ι.derivedRestrict.map (f.derivedPullbackCounit.app K) ≫
        (derivedRestrictFactorshPullback (f ⁻¹ᵁ U).ι).hom.app
          (((pullback f).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((mapHomotopyCategoryCompIso (pullbackComp (f ⁻¹ᵁ U).ι f) (.up ℤ)).hom.app K) ≫
        Qh.map ((NatIso.mapHomotopyCategory (pullbackCongr (morphismRestrict_ι f U).symm)
          (.up ℤ)).hom.app K) ≫
        Qh.map ((mapHomotopyCategoryCompIso (pullbackComp (f ∣_ U) U.ι) (.up ℤ)).inv.app K) := by
  -- Derived pullback along equal morphisms: the `eqToIso` matches `pullbackCongr`.
  have hcongr {h₁ h₂ : (f ⁻¹ᵁ U).toScheme ⟶ Y} (e : h₁ = h₂)
      (p : h₁.derivedPullback = h₂.derivedPullback) :
      (eqToIso p).hom.app (Qh.obj K) ≫ h₂.derivedPullbackCounit.app K =
        h₁.derivedPullbackCounit.app K ≫
          Qh.map ((NatIso.mapHomotopyCategory (pullbackCongr e) (.up ℤ)).hom.app K) := by
    subst e
    simp [pullbackCongr, NatIso.mapHomologicalComplex, NatTrans.mapHomologicalComplex_id]
  rw [← cancel_mono (Qh.map ((mapHomotopyCategoryCompIso (pullbackComp (f ∣_ U) U.ι)
    (.up ℤ)).hom.app K))]
  simp only [restrictDerivedPullbackIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app, Category.assoc,
    ← Functor.map_comp_assoc, derivedPullbackIsoDerivedRestrict_hom_app_fac,
    derivedPullbackCompIso_hom_app_fac, ← Qh.map_comp, Iso.inv_hom_id_app, Category.comp_id]
  rw [hcongr (morphismRestrict_ι f U).symm,
    ← derivedPullbackCompIso_hom_app_fac_assoc (f ⁻¹ᵁ U).ι f K, Iso.inv_hom_id_app_assoc,
    ← NatTrans.naturality_assoc, ← derivedPullbackIsoDerivedRestrict_hom_app_fac (f ⁻¹ᵁ U).ι,
    Category.assoc, Iso.inv_hom_id_app_assoc, Qh.map_comp]

/-- The open base change isomorphism for the derived pullback commutes with shifts. -/
instance restrictDerivedPullbackIso_hom_commShift :
    NatTrans.CommShift (f.restrictDerivedPullbackIso U).hom ℤ := by
  -- The derived pullbacks along equal morphisms are identified compatibly with shifts.
  have hcongr {h₁ h₂ : (f ⁻¹ᵁ U).toScheme ⟶ Y} (e : h₁ = h₂)
      (p : h₁.derivedPullback = h₂.derivedPullback) : NatTrans.CommShift (eqToHom p) ℤ := by
    subst e
    rw [eqToHom_refl]
    infer_instance
  have := hcongr (morphismRestrict_ι f U).symm (by rw [morphismRestrict_ι])
  dsimp only [restrictDerivedPullbackIso, Iso.trans_hom, Iso.symm_hom, isoWhiskerLeft_hom,
    isoWhiskerRight_hom, eqToIso.hom]
  infer_instance

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Opens

open Limits

variable {X : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]
  (U V : X.Opens) [HasDerivedCategory.{w₂} U.toScheme.Modules]
  [HasDerivedCategory.{w₃} V.toScheme.Modules] [HasDerivedCategory.{w₄} (U ⊓ V).toScheme.Modules]

/-- The restriction to `V` of a total direct image from `U` is the total direct image to
`V` of the restriction to `U ⊓ V`. -/
def restrictTotalDirectImageIsoInf :
    U.ι.totalDirectImage ⋙ V.ι.derivedRestrict ≅
      (X.homOfLE (inf_le_left : U ⊓ V ≤ U)).derivedRestrict ⋙
        (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).totalDirectImage :=
  have : IsIso (whiskerRight ((X.homOfLE (inf_le_left : U ⊓ V ≤ U)).totalDirectImageRestrict
      U.ι (U ⊓ V).ι (X.homOfLE_ι inf_le_left)) V.ι.derivedRestrict) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro K
    exact TauCeti.AlgebraicGeometry.Coherent.isIso_derivedRestrict_map_totalDirectImageRestrict_app
      (U := V) (inf_le_left : U ⊓ V ≤ U) (inf_comm V U).le K
  asIso (whiskerRight ((X.homOfLE (inf_le_left : U ⊓ V ≤ U)).totalDirectImageRestrict
      U.ι (U ⊓ V).ι (X.homOfLE_ι inf_le_left)) V.ι.derivedRestrict) ≪≫
    isoWhiskerRight (isoWhiskerLeft (X.homOfLE (inf_le_left : U ⊓ V ≤ U)).derivedRestrict
      ((X.homOfLE (inf_le_right : U ⊓ V ≤ V)).totalDirectImageCompIsoOfEq V.ι
        (X.homOfLE_ι inf_le_right))) V.ι.derivedRestrict ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft (X.homOfLE (inf_le_left : U ⊓ V ≤ U)).derivedRestrict
      (associator _ _ _ ≪≫ isoWhiskerLeft _ V.ι.totalDirectImageCompDerivedRestrictIso ≪≫
        rightUnitor _)

/-- The comparison `Scheme.Opens.restrictTotalDirectImageIsoInf` is the restriction to `V` of
the restriction map `R(U.ι)_* K ⟶ R((U ⊓ V).ι)_* (K|_{U ⊓ V})`, followed by the factorization of
`(U ⊓ V).ι` through `V` and the derived counit of `V.ι`. -/
lemma restrictTotalDirectImageIsoInf_hom_app (K : DerivedCategory U.toScheme.Modules) :
    (U.restrictTotalDirectImageIsoInf V).hom.app K =
      V.ι.derivedRestrict.map (((X.homOfLE (inf_le_left : U ⊓ V ≤ U)).totalDirectImageRestrict
          U.ι (U ⊓ V).ι (X.homOfLE_ι inf_le_left)).app K) ≫
        V.ι.derivedRestrict.map
          (((X.homOfLE (inf_le_right : U ⊓ V ≤ V)).totalDirectImageCompIsoOfEq
            V.ι (X.homOfLE_ι inf_le_right)).hom.app
              ((X.homOfLE (inf_le_left : U ⊓ V ≤ U)).derivedRestrict.obj K)) ≫
        V.ι.totalDirectImageCompDerivedRestrictIso.hom.app
          ((X.homOfLE (inf_le_right : U ⊓ V ≤ V)).totalDirectImage.obj
            ((X.homOfLE (inf_le_left : U ⊓ V ≤ U)).derivedRestrict.obj K)) := by
  simp [restrictTotalDirectImageIsoInf]

/-- The total direct image of `K ∈ D(𝒪_U)` along `U.ι` vanishes on `V` if and only if `K` vanishes
on `U ⊓ V`. -/
theorem isZero_derivedRestrict_totalDirectImage_obj_iff (K : DerivedCategory U.toScheme.Modules) :
    IsZero (V.ι.derivedRestrict.obj (U.ι.totalDirectImage.obj K)) ↔
      IsZero ((X.homOfLE (inf_le_left : U ⊓ V ≤ U)).derivedRestrict.obj K) :=
  ((U.restrictTotalDirectImageIsoInf V).app K).isZero_iff.trans
    ((X.homOfLE (inf_le_right : U ⊓ V ≤ V)).totalDirectImage.isZero_obj_iff _)

end AlgebraicGeometry.Scheme.Opens

namespace AlgebraicGeometry.Scheme

open Limits

/-- If `U` and `V` cover a scheme and a derived object vanishes on `U`, its unit map
to the total direct image of its restriction to `V` is an isomorphism. -/
theorem isIso_derivedRestrictAdjunction_unit_app_of_isZero
    {X : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]
    {U V : X.Opens} [HasDerivedCategory.{w₂} U.toScheme.Modules]
    [HasDerivedCategory.{w₂} V.toScheme.Modules] (hUV : U ⊔ V = ⊤)
    {K : DerivedCategory X.Modules} (hK : IsZero (U.ι.derivedRestrict.obj K)) :
    IsIso (V.ι.derivedRestrictAdjunction.unit.app K) := by
  let := IsGrothendieckAbelian.hasDerivedCategory (V ⊓ U : X.Opens).toScheme.Modules
  have h' := (V.isZero_derivedRestrict_totalDirectImage_obj_iff U _).2
    (V.isZero_derivedRestrict_derivedRestrict_of_isZero hK)
  let A : Bool → X.Opens := fun b ↦ bif b then U else V
  let (b : Bool) : HasDerivedCategory.{w₂} (A b).toScheme.Modules := by
    cases b <;> assumption
  refine (Modules.isIso_derivedCategory_iff_of_iSup_eq_top A
    (by simpa [A, iSup_bool_eq] using hUV) _).2 ?_
  intro b
  cases b
  · exact V.ι.isIso_derivedRestrict_map_unit K
  · exact hK.isIso h' _

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

open Limits Pretriangulated

/-- The two distinguished triangles used for Mayer–Vietoris arguments on total direct images.
The first has vertices `Rf_* K`, `R(U.ι ≫ f)_* (K|_U)` and a cone; the second has vertices
`R(V.ι ≫ f)_* (K|_V)`, `R((U ⊓ V).ι ≫ f)_* ((K|_U)|_{U ⊓ V})` and an isomorphic cone.
Vertices are identified up to isomorphism, so no choice of a functorial cone is needed. -/
theorem exists_totalDirectImage_two_opens_triangles
    {X Y : Scheme.{u}} [HasDerivedCategory.{w₁} X.Modules]
    [HasDerivedCategory.{w₂} Y.Modules] (f : X ⟶ Y)
    (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    [HasDerivedCategory.{w₃} U.toScheme.Modules] [HasDerivedCategory.{w₃} V.toScheme.Modules]
    [HasDerivedCategory.{w₄} (U ⊓ V).toScheme.Modules] (K : DerivedCategory X.Modules) :
    ∃ T₁ T₂ : Triangle (DerivedCategory Y.Modules),
      T₁ ∈ distTriang _ ∧ T₂ ∈ distTriang _ ∧
      Nonempty (f.totalDirectImage.obj K ≅ T₁.obj₁) ∧
      Nonempty ((U.ι ≫ f).totalDirectImage.obj (U.ι.derivedRestrict.obj K) ≅ T₁.obj₂) ∧
      Nonempty (T₂.obj₃ ≅ T₁.obj₃) ∧
      Nonempty ((V.ι ≫ f).totalDirectImage.obj (V.ι.derivedRestrict.obj K) ≅ T₂.obj₁) ∧
      Nonempty (((U ⊓ V).ι ≫ f).totalDirectImage.obj
        ((X.homOfLE (inf_le_left : U ⊓ V ≤ U)).derivedRestrict.obj
          (U.ι.derivedRestrict.obj K)) ≅ T₂.obj₂) := by
  let η := U.ι.derivedRestrictAdjunction.unit.app K
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle η
  have hz : IsZero (U.ι.derivedRestrict.obj C) :=
    (Triangle.isZero₃_iff_isIso₁ _ (U.ι.derivedRestrict.map_distinguished _ hT)).2
      (U.ι.isIso_derivedRestrict_map_unit K)
  have := isIso_derivedRestrictAdjunction_unit_app_of_isZero hUV hz
  let r := X.homOfLE (inf_le_right : U ⊓ V ≤ V)
  let F := V.ι.derivedRestrict ⋙ (V.ι ≫ f).totalDirectImage
  refine ⟨_, _, f.totalDirectImage.map_distinguished _ hT, F.map_distinguished _ hT,
    ⟨Iso.refl _⟩, ⟨(U.ι.totalDirectImageCompIso f).app _⟩,
    ⟨(V.ι.totalDirectImageCompIso f).app _ ≪≫
      f.totalDirectImage.mapIso (asIso (V.ι.derivedRestrictAdjunction.unit.app C)).symm⟩,
    ⟨Iso.refl _⟩, ⟨?_⟩⟩
  exact (r.totalDirectImageCompIsoOfEq (V.ι ≫ f)
    (by rw [← Category.assoc, X.homOfLE_ι inf_le_right])).app _ ≪≫
      (V.ι ≫ f).totalDirectImage.mapIso ((U.restrictTotalDirectImageIsoInf V).symm.app _)

end AlgebraicGeometry.Scheme.Hom
