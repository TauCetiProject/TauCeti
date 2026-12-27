/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski

/-!
# Morphisms to and from relatively glued spectra

Let `F` be a presheaf of rings on the affine opens of a scheme `X`, under the structure presheaf and
coequifibered over it. Mathlib glues the spectra `Spec F(U)` to a scheme affine over `X`
(`AlgebraicGeometry.Scheme.AffineZariskiSite.relativeGluingData`). This file describes the functions
on the glued scheme, and the morphisms to and from it, in terms of `F`.

* The functions on the part over an affine open `U` of `X` are `F(U)`.
* For a scheme `q : T ⟶ X` over `X`, a morphism from `F` to the presheaf `U ↦ Γ(T, q⁻¹ U)` under the
  structure presheaf gives a morphism from `T` to the glued scheme over `X`. Over each `U`, every
  morphism over `X` is the spectrum of a ring homomorphism `F(U) → Γ(T, q⁻¹ U)`.
* A family of elements of the rings `F(U)`, compatible with restriction, is a function on the glued
  scheme. It gives a morphism from the glued scheme to the affine line over `X`.

For the presheaf of sections of a quasi-coherent algebra, the second point is the universal property
of the relative spectrum (`CategoryTheory.CommMon.relativeSpecHomEquiv`).

## Main declarations

* `Scheme.AffineZariskiSite.relativeGluingDataSectionsIso`: the functions over `U` are `F(U)`.
* `Scheme.AffineZariskiSite.relativeGluingDataLift`: the morphism `T ⟶ (relativeGluingData H).glued`
  induced by ring homomorphisms `F(U) → Γ(T, q⁻¹ U)`.
* `Scheme.AffineZariskiSite.exists_ι_comp_eq_of_comp_toBase`: every morphism over `X` has this form
  over each affine open.
* `Scheme.AffineZariskiSite.relativeGluingDataToAffineLine`: the morphism to the affine line given
  by a compatible family of elements.

## References

* The Stacks Project, [Tag 01LL](https://stacks.math.columbia.edu/tag/01LL) (relative
  spectrum via gluing).
* The gluing of the charts follows `CategoryTheory.CommMon.relativeSpecLift`.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.AffineZariskiSite

noncomputable section

variable {X T : Scheme.{u}} {F : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
  {α : (toOpensFunctor X).op ⋙ X.presheaf ⟶ F} (H : α.Coequifibered)

/-- The chart `Spec F(U)` of the glued scheme over an affine open `U`, with its source stated as a
spectrum. -/
def relativeGluingDataChart (U : X.AffineZariskiSite) :
    Spec (F.obj (op U)) ⟶ (relativeGluingData H).glued :=
  (relativeGluingData H).cover.f U

/-- The chart over `U` is the member of the open cover of the glued scheme indexed by `U`. -/
lemma relativeGluingDataChart_def (U : X.AffineZariskiSite) :
    relativeGluingDataChart H U = (relativeGluingData H).cover.f U :=
  (rfl)

instance isOpenImmersion_relativeGluingDataChart (U : X.AffineZariskiSite) :
    IsOpenImmersion (relativeGluingDataChart H U) :=
  isOpenImmersion_relativeGluingData_cover_f H U

/-- The charts of the glued scheme are compatible with restriction. -/
@[reassoc (attr := simp)]
lemma map_comp_relativeGluingDataChart {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    Spec.map (F.map i.op) ≫ relativeGluingDataChart H V = relativeGluingDataChart H U :=
  colimit.w (relativeGluingData H).functor i

/-- Over an affine open `U`, the structure morphism of the glued scheme is `Spec` of the structure
map `Γ(X, U) ⟶ F(U)`. -/
@[reassoc (attr := simp)]
lemma relativeGluingDataChart_toBase (U : X.AffineZariskiSite) :
    relativeGluingDataChart H U ≫ (relativeGluingData H).toBase =
      Spec.map (α.app (op U)) ≫ U.property.fromSpec :=
  relativeGluingData_cover_f_toBase H U

/-- The part of the glued scheme over an affine open `U` is the image of the chart over `U`. -/
lemma opensRange_relativeGluingDataChart (U : X.AffineZariskiSite) :
    (relativeGluingDataChart H U).opensRange = (relativeGluingData H).toBase ⁻¹ᵁ U.toOpens :=
  (relativeGluingData_toBase_preimage H U).symm

/-- The chart over an affine open `U` is the base change of the structure morphism. -/
lemma isPullback_relativeGluingDataChart (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (α.app (op U)) ≫ U.property.isoSpec.inv)
      (relativeGluingDataChart H U) U.toOpens.ι (relativeGluingData H).toBase :=
  isPullback_relativeGluingData_cover H U

/-- The chart over an affine open `U` is the base change of the structure morphism along the
morphism `Spec Γ(X, U) ⟶ X`. -/
lemma isPullback_relativeGluingDataChart_fromSpec (U : X.AffineZariskiSite) :
    IsPullback (relativeGluingDataChart H U) (Spec.map (α.app (op U)))
      (relativeGluingData H).toBase U.property.fromSpec := by
  refine (isPullback_relativeGluingDataChart H U).flip.of_iso
    (Iso.refl _) (Iso.refl _) U.property.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.assoc _ _ _).trans (((congrArg _ U.property.isoSpec.inv_hom_id).trans
      (Category.comp_id _)).trans (Category.id_comp _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (U.property.toSpecΓ_fromSpec).symm

/-- Morphisms from the glued scheme are equal if they agree on the charts. -/
lemma relativeGluingData_hom_ext {Z : Scheme.{u}} {f g : (relativeGluingData H).glued ⟶ Z}
    (h : ∀ U, relativeGluingDataChart H U ≫ f = relativeGluingDataChart H U ≫ g) : f = g :=
  Scheme.Cover.hom_ext (relativeGluingData H).cover f g h

/-! ### Functions on the glued scheme -/

/-- The functions on the part of the glued scheme over an affine open `U` of `X` are `F(U)`. -/
def relativeGluingDataSectionsIso (U : X.AffineZariskiSite) :
    Γ((relativeGluingData H).glued, (relativeGluingData H).toBase ⁻¹ᵁ U.toOpens) ≅ F.obj (op U) :=
  (relativeGluingData H).glued.presheaf.mapIso
      (eqToIso ((Scheme.Hom.image_top_eq_opensRange _).trans
        (opensRange_relativeGluingDataChart H U))).op ≪≫
    (relativeGluingDataChart H U).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

/-- The identification of the functions over `U` with `F(U)` is pullback to the chart. -/
lemma relativeGluingDataSectionsIso_hom (U : X.AffineZariskiSite)
    (e : ⊤ ≤ relativeGluingDataChart H U ⁻¹ᵁ (relativeGluingData H).toBase ⁻¹ᵁ U.toOpens) :
    (relativeGluingDataSectionsIso H U).hom =
      (relativeGluingDataChart H U).appLE _ ⊤ e ≫ (Scheme.ΓSpecIso _).hom := by
  rw [relativeGluingDataSectionsIso, Iso.trans_hom, Iso.trans_hom, Scheme.Hom.appIso_hom',
    ← Category.assoc]
  congr 1
  exact Scheme.Hom.map_appLE _ _ _

/-- Under the identification of the functions over `U` with `F(U)`, pullback along the structure
morphism is the structure map `Γ(X, U) ⟶ F(U)`. -/
@[reassoc (attr := simp)]
lemma toBase_app_relativeGluingDataSectionsIso_hom (U : X.AffineZariskiSite) :
    (relativeGluingData H).toBase.app U.toOpens ≫ (relativeGluingDataSectionsIso H U).hom =
      α.app (op U) := by
  have e : ⊤ ≤ relativeGluingDataChart H U ⁻¹ᵁ (relativeGluingData H).toBase ⁻¹ᵁ U.toOpens := by
    rw [← opensRange_relativeGluingDataChart, Scheme.Hom.preimage_opensRange]
  have hU : IsAffineOpen U.toOpens := U.property
  -- The structure map, with its source stated as the ring of functions on `U`.
  let a : Γ(X, U.toOpens) ⟶ F.obj (op U) := α.app (op U)
  have hc : relativeGluingDataChart H U ≫ (relativeGluingData H).toBase =
      Spec.map a ≫ hU.fromSpec := relativeGluingDataChart_toBase H U
  have e' : ⊤ ≤ (relativeGluingDataChart H U ≫ (relativeGluingData H).toBase) ⁻¹ᵁ U.toOpens := e
  calc (relativeGluingData H).toBase.app U.toOpens ≫ (relativeGluingDataSectionsIso H U).hom
      = (relativeGluingDataChart H U ≫ (relativeGluingData H).toBase).appLE U.toOpens ⊤ e' ≫
          (Scheme.ΓSpecIso _).hom := by
        rw [relativeGluingDataSectionsIso_hom H U e, Scheme.Hom.app_eq_appLE,
          Scheme.Hom.appLE_comp_appLE_assoc]
    _ = a := by
        rw [Scheme.Hom.appLE_ΓSpecIso_hom_naturality hU.fromSpec a hc
          hU.fromSpec_preimage_self.ge e', hU.fromSpec_appLE_self, Iso.inv_hom_id, Category.id_comp]

/-! ### The morphism to the affine line given by a compatible family of elements -/

section AffineLine

variable (s : ∀ U : X.AffineZariskiSite, F.obj (op U))
  (hs : ∀ ⦃U V : X.AffineZariskiSite⦄ (i : U ⟶ V), F.map i.op (s V) = s U)

/-- For a family of elements `s U` of the rings `F(U)`, compatible with restriction, the morphism
from the glued scheme to the affine line over `X` with coordinate `s U` on the chart over `U`. -/
def relativeGluingDataToAffineLine :
    (relativeGluingData H).glued ⟶ 𝔸(ULift.{u} Unit; X) :=
  colimit.desc (relativeGluingData H).functor
    { pt := 𝔸(ULift.{u} Unit; X)
      ι :=
        { app U := AffineSpace.homOfVector
            (relativeGluingDataChart H U ≫ (relativeGluingData H).toBase)
            fun _ ↦ (Scheme.ΓSpecIso _).inv (s U)
          naturality U V i := by
            refine Eq.trans (b := Spec.map (F.map i.op) ≫ AffineSpace.homOfVector
              (relativeGluingDataChart H V ≫ (relativeGluingData H).toBase)
              fun _ ↦ (Scheme.ΓSpecIso _).inv (s V)) rfl ?_
            refine Eq.trans ?_ (Category.comp_id _).symm
            rw [AffineSpace.specMap_comp_homOfVector, hs, map_comp_relativeGluingDataChart_assoc]
            rfl } }

/-- On the chart over `U`, the morphism `relativeGluingDataToAffineLine H s hs` is given by the
element `s U` of `F(U)`. -/
@[reassoc (attr := simp)]
lemma relativeGluingDataChart_toAffineLine (U : X.AffineZariskiSite) :
    relativeGluingDataChart H U ≫ relativeGluingDataToAffineLine H s hs =
      AffineSpace.homOfVector (relativeGluingDataChart H U ≫ (relativeGluingData H).toBase)
        fun _ ↦ (Scheme.ΓSpecIso _).inv (s U) :=
  colimit.ι_desc _ _

/-- The morphism `relativeGluingDataToAffineLine H s hs` lies over `X`. -/
@[reassoc (attr := simp)]
lemma relativeGluingDataToAffineLine_over :
    relativeGluingDataToAffineLine H s hs ≫ 𝔸(ULift.{u} Unit; X) ↘ X =
      (relativeGluingData H).toBase :=
  relativeGluingData_hom_ext H fun U ↦ by
    rw [relativeGluingDataChart_toAffineLine_assoc, AffineSpace.homOfVector_over]

/-- Under the identification of the functions over `U` with `F(U)`, the coordinate of
`relativeGluingDataToAffineLine H s hs` is `s U`. -/
lemma relativeGluingDataSectionsIso_hom_toAffineLine_coord (U : X.AffineZariskiSite)
    (i : ULift.{u} Unit) :
    (relativeGluingDataSectionsIso H U).hom
      ((relativeGluingData H).glued.presheaf.map (homOfLE le_top).op
        ((relativeGluingDataToAffineLine H s hs).appTop (AffineSpace.coord X i))) = s U := by
  have e : ⊤ ≤ relativeGluingDataChart H U ⁻¹ᵁ (relativeGluingData H).toBase ⁻¹ᵁ U.toOpens := by
    rw [← opensRange_relativeGluingDataChart, Scheme.Hom.preimage_opensRange]
  have h₁ : (relativeGluingData H).glued.presheaf.map (homOfLE le_top).op ≫
      (relativeGluingDataChart H U).appLE _ ⊤ e = (relativeGluingDataChart H U).appTop :=
    (Scheme.Hom.map_appLE _ _ _).trans (Scheme.Hom.appLE_eq_app (relativeGluingDataChart H U)
      (U := ⊤))
  have h₂ : (relativeGluingDataChart H U).appTop
      ((relativeGluingDataToAffineLine H s hs).appTop (AffineSpace.coord X i)) =
        (Scheme.ΓSpecIso _).inv (s U) := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
      relativeGluingDataChart_toAffineLine, AffineSpace.homOfVector_appTop_coord]
  rw [relativeGluingDataSectionsIso_hom H U e, ConcreteCategory.comp_apply]
  refine (congrArg _ ((ConcreteCategory.congr_hom h₁ _).trans h₂)).trans ?_
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (F.obj (op U))).inv_hom_id (s U)

end AffineLine

/-! ### Morphisms to the glued scheme -/

section Lift

variable (q : T ⟶ X) (ψ : ∀ U : X.AffineZariskiSite, F.obj (op U) ⟶ Γ(T, q ⁻¹ᵁ U.toOpens))
  (hψ : ∀ ⦃U V : X.AffineZariskiSite⦄ (i : U ⟶ V),
    ψ V ≫ T.presheaf.map (homOfLE (q.preimage_mono (toOpens_mono i.le))).op = F.map i.op ≫ ψ U)

/-- The lift over an affine open `U` of `X`. -/
private def liftChart (U : X.AffineZariskiSite) :
    (q ⁻¹ᵁ U.toOpens).toScheme ⟶ (relativeGluingData H).glued :=
  (q ⁻¹ᵁ U.toOpens).toSpecΓ ≫ Spec.map (ψ U) ≫ relativeGluingDataChart H U

include hψ in
private lemma homOfLE_liftChart {U V : X.AffineZariskiSite} (i : U ⟶ V)
    (hle : q ⁻¹ᵁ U.toOpens ≤ q ⁻¹ᵁ V.toOpens) :
    T.homOfLE hle ≫ liftChart H q ψ V = liftChart H q ψ U := by
  have hring : ψ V ≫ T.presheaf.map (homOfLE hle).op = F.map i.op ≫ ψ U := hψ i
  rw [liftChart, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc _ _ hle, ← Spec.map_comp_assoc,
    hring, Spec.map_comp_assoc, map_comp_relativeGluingDataChart, liftChart]

include hψ in
open TauCeti.AlgebraicGeometry.Scheme.AffineZariskiSite in
private lemma glue_compat {U V : ((directedCover X).pullback₁ q).I₀} (i : U ⟶ V) :
    Scheme.Cover.trans ((directedCover X).pullback₁ q) i ≫
        (pullbackRestrictIsoRestrict q (toOpens V)).hom ≫ liftChart H q ψ V =
      (pullbackRestrictIsoRestrict q (toOpens U)).hom ≫ liftChart H q ψ U :=
  (directedCover_pullback₁_trans_pullbackRestrictIsoRestrict_hom_assoc q i
    (liftChart H q ψ V)).trans ((Category.assoc _ _ _).trans (congrArg _
      (homOfLE_liftChart H q ψ hψ (U := U) (V := V) i
        (q.preimage_mono ((toOpensFunctor X).map i).le))))

/-- For a scheme `q : T ⟶ X` over `X` and ring homomorphisms `F(U) → Γ(T, q⁻¹ U)` compatible with
restriction, the morphism from `T` to the glued scheme which over `U` is the spectrum of
`F(U) → Γ(T, q⁻¹ U)` (`ι_relativeGluingDataLift`). It lies over `X` if the homomorphisms are
compatible with the structure maps (`relativeGluingDataLift_toBase`). -/
def relativeGluingDataLift : T ⟶ (relativeGluingData H).glued :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected ((directedCover X).pullback₁ q)
    (fun U ↦ (pullbackRestrictIsoRestrict q U.toOpens).hom ≫ liftChart H q ψ U)
    (glue_compat H q ψ hψ)

/-- Over an affine open `U` of `X`, the morphism `relativeGluingDataLift H q ψ hψ` is the spectrum
of `F(U) → Γ(T, q⁻¹ U)` followed by the chart over `U`. -/
@[reassoc (attr := simp)]
lemma ι_relativeGluingDataLift (U : X.AffineZariskiSite) :
    (q ⁻¹ᵁ U.toOpens).ι ≫ relativeGluingDataLift H q ψ hψ =
      (q ⁻¹ᵁ U.toOpens).toSpecΓ ≫ Spec.map (ψ U) ≫ relativeGluingDataChart H U := by
  rw [← cancel_epi (pullbackRestrictIsoRestrict q U.toOpens).hom, ← Category.assoc,
    pullbackRestrictIsoRestrict_hom_ι]
  exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected ((directedCover X).pullback₁ q) _
    (glue_compat H q ψ hψ) (U : ((directedCover X).pullback₁ q).I₀)

/-- The morphism `relativeGluingDataLift H q ψ hψ` lies over `X` if the homomorphisms
`F(U) → Γ(T, q⁻¹ U)` are compatible with the structure maps. -/
@[reassoc]
lemma relativeGluingDataLift_toBase (h : ∀ U, α.app (op U) ≫ ψ U = q.app U.toOpens) :
    relativeGluingDataLift H q ψ hψ ≫ (relativeGluingData H).toBase = q := by
  refine Scheme.Cover.hom_ext (T.openCoverOfIsOpenCover (fun U : X.AffineZariskiSite ↦
    q ⁻¹ᵁ U.toOpens) (q.iSup_preimage_eq_top (iSup_affineOpens_eq_top X))) _ _
      fun (U : X.AffineZariskiSite) ↦ ?_
  refine (ι_relativeGluingDataLift_assoc H q ψ hψ U _).trans ?_
  have hU : IsAffineOpen U.toOpens := U.property
  -- The structure map, with its source stated as the ring of functions on `U`.
  let a : Γ(X, U.toOpens) ⟶ F.obj (op U) := α.app (op U)
  have ha : a ≫ ψ U = q.app U.toOpens := h U
  calc (q ⁻¹ᵁ U.toOpens).toSpecΓ ≫ Spec.map (ψ U) ≫
        relativeGluingDataChart H U ≫ (relativeGluingData H).toBase
      = (q ⁻¹ᵁ U.toOpens).toSpecΓ ≫ Spec.map (ψ U) ≫ Spec.map a ≫ hU.fromSpec :=
        congrArg (_ ≫ _ ≫ ·) (relativeGluingDataChart_toBase H U)
    _ = (q ⁻¹ᵁ U.toOpens).ι ≫ q := by
        rw [← Spec.map_comp_assoc, ha, Scheme.Opens.toSpecΓ_naturality_assoc,
          IsAffineOpen.toSpecΓ_fromSpec, morphismRestrict_ι]

end Lift

/-- A morphism to an affine scheme `Spec R` is determined by the ring homomorphism from `R` to the
global functions. -/
private lemma toSpecΓ_SpecMap_injective {V : T.Opens} {R : CommRingCat.{u}} {φ φ' : R ⟶ Γ(T, V)}
    (h : V.toSpecΓ ≫ Spec.map φ = V.toSpecΓ ≫ Spec.map φ') : φ = φ' := by
  have h' := congrArg Scheme.Hom.appTop h
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality_assoc, Scheme.ΓSpecIso_naturality_assoc, cancel_epi,
    cancel_mono] at h'
  exact h'

/-- Over an affine open `U` of `X`, every morphism over `X` from `q : T ⟶ X` to the glued scheme is
the spectrum of a ring homomorphism `F(U) → Γ(T, q⁻¹ U)` compatible with the structure maps,
followed by the chart over `U`. -/
theorem exists_ι_comp_eq_of_comp_toBase {q : T ⟶ X} {f : T ⟶ (relativeGluingData H).glued}
    (hf : f ≫ (relativeGluingData H).toBase = q) (U : X.AffineZariskiSite) :
    ∃ ψ : F.obj (op U) ⟶ Γ(T, q ⁻¹ᵁ U.toOpens),
      α.app (op U) ≫ ψ = q.app U.toOpens ∧
        (q ⁻¹ᵁ U.toOpens).ι ≫ f =
          (q ⁻¹ᵁ U.toOpens).toSpecΓ ≫ Spec.map ψ ≫ relativeGluingDataChart H U := by
  have hU : IsAffineOpen U.toOpens := U.property
  let V := q ⁻¹ᵁ U.toOpens
  -- The chart over `U` is the part of the glued scheme over `U`, so the restriction of `f` to
  -- `q⁻¹ U` factors through it.
  have hw : (q ∣_ U.toOpens) ≫ U.toOpens.ι = (V.ι ≫ f) ≫ (relativeGluingData H).toBase := by
    rw [Category.assoc, hf, morphismRestrict_ι]
  let k : V.toScheme ⟶ Spec (F.obj (op U)) := (isPullback_relativeGluingDataChart H U).lift _ _ hw
  -- The structure map, with its source stated as the ring of functions on `U`.
  let a : Γ(X, U.toOpens) ⟶ F.obj (op U) := α.app (op U)
  have hk₁ : k ≫ Spec.map a ≫ hU.isoSpec.inv = q ∣_ U.toOpens :=
    (isPullback_relativeGluingDataChart H U).lift_fst _ _ hw
  have hk₂ : k ≫ relativeGluingDataChart H U = V.ι ≫ f :=
    (isPullback_relativeGluingDataChart H U).lift_snd _ _ hw
  let ψ : F.obj (op U) ⟶ Γ(T, V) := (Scheme.ΓSpecIso _).inv ≫ k.appTop ≫ V.topIso.hom
  have hψ : V.toSpecΓ ≫ Spec.map ψ = k := by
    have h : V.topIso.hom ≫ V.topIso.inv = 𝟙 _ := V.topIso.hom_inv_id
    rw [Scheme.Opens.toSpecΓ, Category.assoc, ← Spec.map_comp, Category.assoc, Category.assoc, h,
      Category.comp_id, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have ha : a ≫ ψ = q.app U.toOpens := toSpecΓ_SpecMap_injective <| by
    rw [Spec.map_comp, reassoc_of% hψ, Scheme.Opens.toSpecΓ_naturality, ← hU.isoSpec_hom, ← hk₁,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨ψ, ha, by rw [reassoc_of% hψ, hk₂]⟩

end

end AlgebraicGeometry.Scheme.AffineZariskiSite
