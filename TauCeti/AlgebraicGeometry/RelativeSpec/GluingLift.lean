/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski

/-!
# Functions on, and morphisms to, relatively glued spectra

Let `F` be a presheaf of rings on the affine opens of a scheme `X`, under the structure presheaf and
coequifibered over it. Mathlib glues the spectra `Spec F(U)` to a scheme affine over `X`
(`AlgebraicGeometry.Scheme.AffineZariskiSite.relativeGluingData`). This file describes the functions
on the glued scheme, and the morphisms to it, in terms of `F`.

* The functions on the part over an affine open `U` of `X` are `F(U)`.
* For a scheme `q : T ⟶ X` over `X`, a morphism from `F` to the presheaf `U ↦ Γ(T, q⁻¹ U)` under the
  structure presheaf gives a morphism from `T` to the glued scheme over `X`. Over each `U`, every
  morphism over `X` is the spectrum of a ring homomorphism `F(U) → Γ(T, q⁻¹ U)`.
* A family of elements of the rings `F(U)`, compatible with restriction, is a function on the glued
  scheme.

For the presheaf of sections of a quasi-coherent algebra, the second point is the universal property
of the relative spectrum: `CategoryTheory.CommMon.relativeSpecLift` is an instance of it, and
`CategoryTheory.CommMon.relativeSpecHomEquiv` is the resulting bijection.

## Main declarations

* `Scheme.AffineZariskiSite.relativeGluingDataSectionsIso`: the functions over `U` are `F(U)`,
  compatibly with restriction (`relativeGluingDataSectionsIso_hom_naturality`).
* `Scheme.AffineZariskiSite.relativeGluingDataLift`: the morphism `T ⟶ (relativeGluingData H).glued`
  induced by ring homomorphisms `F(U) → Γ(T, q⁻¹ U)`, which is determined by its restrictions to
  the `q⁻¹ U` (`eq_relativeGluingDataLift`).
* `Scheme.AffineZariskiSite.exists_ι_comp_eq_of_comp_toBase`: every morphism over `X` has this form
  over each affine open.
* `Scheme.AffineZariskiSite.relativeGluingDataFunction`: the function given by a compatible family
  of elements. A function is determined by its pullbacks to the charts
  (`relativeGluingData_function_ext`).
* `Scheme.AffineZariskiSite.hom_ext_of_preimage` and
  `Scheme.AffineZariskiSite.function_ext_of_preimage`: for `q : T ⟶ X`, morphisms from `T` and
  functions on `T` are determined by their restrictions to the `q⁻¹ U`.

## References

* The Stacks Project, [Tag 01LL](https://stacks.math.columbia.edu/tag/01LL) (relative
  spectrum via gluing).
* The gluing of the charts follows Mathlib's `AlgebraicGeometry.Scheme.Hom.toNormalization`, which
  glues maps into the relative normalization along the same pulled-back directed affine cover.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.AffineZariskiSite

noncomputable section

variable {X T : Scheme.{u}} {F : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
  {α : (toOpensFunctor X).op ⋙ X.presheaf ⟶ F} (H : α.Coequifibered)

/-! ### Restriction to the inverse images of the affine opens -/

/-- For `q : T ⟶ X`, morphisms from `T` are equal if they agree on the inverse images of the affine
opens of `X`. -/
lemma hom_ext_of_preimage (q : T ⟶ X) {Z : Scheme.{u}} {f g : T ⟶ Z}
    (h : ∀ U : X.AffineZariskiSite, (q ⁻¹ᵁ U.toOpens).ι ≫ f = (q ⁻¹ᵁ U.toOpens).ι ≫ g) : f = g :=
  Scheme.Cover.hom_ext (T.openCoverOfIsOpenCover (fun U : X.AffineZariskiSite ↦ q ⁻¹ᵁ U.toOpens)
    (q.iSup_preimage_eq_top (iSup_affineOpens_eq_top X))) _ _ h

/-- For `q : T ⟶ X`, global functions on `T` are equal if they agree on the inverse images of the
affine opens of `X`. -/
lemma function_ext_of_preimage (q : T ⟶ X) {s t : Γ(T, ⊤)}
    (h : ∀ U : X.AffineZariskiSite,
      T.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U.toOpens ≤ ⊤)).op s =
        T.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U.toOpens ≤ ⊤)).op t) : s = t := by
  refine T.IsSheaf.section_ext fun x _ ↦ ?_
  obtain ⟨U : X.AffineZariskiSite, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((q.iSup_preimage_eq_top (iSup_affineOpens_eq_top X)).ge (Set.mem_univ x))
  exact ⟨q ⁻¹ᵁ U.toOpens, le_top, hxU, h U⟩

/-! ### Functions on the glued scheme -/

/-- Global functions on the glued scheme are equal if their pullbacks to the charts agree. -/
lemma relativeGluingData_function_ext {s t : Γ((relativeGluingData H).glued, ⊤)}
    (h : ∀ U, (relativeGluingDataChart H U).appTop s = (relativeGluingDataChart H U).appTop t) :
    s = t := by
  -- A function is a morphism to `Spec ℤ[x]`, and morphisms are determined on the charts.
  have h' : (AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} Unit)).symm (fun _ ↦ s) =
      (AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} Unit)).symm fun _ ↦ t :=
    relativeGluingData_hom_ext H fun U ↦ by
      rw [AffineSpace.comp_toSpecMvPolyIntEquiv_symm, AffineSpace.comp_toSpecMvPolyIntEquiv_symm,
        Function.comp_def, Function.comp_def, h U]
  exact congrFun ((AffineSpace.toSpecMvPolyIntEquiv _).symm.injective h') (ULift.up ())

/-- The chart of the glued scheme over an affine open `U` of `X` lies over `U`. -/
lemma top_le_preimage_relativeGluingDataChart (U : X.AffineZariskiSite) :
    ⊤ ≤ relativeGluingDataChart H U ⁻¹ᵁ (relativeGluingData H).toBase ⁻¹ᵁ U.toOpens := by
  rw [relativeGluingData_toBase_preimage H U, Scheme.Hom.preimage_opensRange]

/-- The functions on the part of the glued scheme over an affine open `U` of `X` are `F(U)`. -/
def relativeGluingDataSectionsIso (U : X.AffineZariskiSite) :
    Γ((relativeGluingData H).glued, (relativeGluingData H).toBase ⁻¹ᵁ U.toOpens) ≅ F.obj (op U) :=
  (relativeGluingData H).glued.presheaf.mapIso
      (eqToIso ((Scheme.Hom.image_top_eq_opensRange _).trans
        (relativeGluingData_toBase_preimage H U).symm)).op ≪≫
    (relativeGluingDataChart H U).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

/-- The identification of the functions over `U` with `F(U)` is pullback to the chart. The
inequality is `top_le_preimage_relativeGluingDataChart H U`. -/
lemma relativeGluingDataSectionsIso_hom (U : X.AffineZariskiSite)
    (e : ⊤ ≤ relativeGluingDataChart H U ⁻¹ᵁ (relativeGluingData H).toBase ⁻¹ᵁ U.toOpens) :
    (relativeGluingDataSectionsIso H U).hom =
      (relativeGluingDataChart H U).appLE _ ⊤ e ≫ (Scheme.ΓSpecIso _).hom := by
  rw [relativeGluingDataSectionsIso, Iso.trans_hom, Iso.trans_hom, Scheme.Hom.appIso_hom',
    ← Category.assoc]
  congr 1
  exact Scheme.Hom.map_appLE _ _ _

/-- The identifications of the functions over the affine opens of `X` with the rings `F(U)` are
compatible with restriction. -/
@[reassoc]
lemma relativeGluingDataSectionsIso_hom_naturality {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    (relativeGluingData H).glued.presheaf.map
        (homOfLE ((relativeGluingData H).toBase.preimage_mono (toOpens_mono i.le))).op ≫
      (relativeGluingDataSectionsIso H U).hom =
    (relativeGluingDataSectionsIso H V).hom ≫ F.map i.op := by
  rw [relativeGluingDataSectionsIso_hom H U (top_le_preimage_relativeGluingDataChart H U),
    relativeGluingDataSectionsIso_hom H V (top_le_preimage_relativeGluingDataChart H V),
    Scheme.Hom.map_appLE_assoc]
  exact Scheme.Hom.appLE_ΓSpecIso_hom_naturality _ _ (map_comp_relativeGluingDataChart H i).symm _ _

/-- Under the identification of the functions over `U` with `F(U)`, pullback along the structure
morphism is the structure map `Γ(X, U) ⟶ F(U)`. -/
@[reassoc (attr := simp)]
lemma toBase_app_relativeGluingDataSectionsIso_hom (U : X.AffineZariskiSite) :
    (relativeGluingData H).toBase.app U.toOpens ≫ (relativeGluingDataSectionsIso H U).hom =
      α.app (op U) := by
  have e := top_le_preimage_relativeGluingDataChart H U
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

/-! ### The function given by a compatible family of elements -/

section Function

variable (s : ∀ U : X.AffineZariskiSite, F.obj (op U))
  (hs : ∀ ⦃U V : X.AffineZariskiSite⦄ (i : U ⟶ V), F.map i.op (s V) = s U)

/-- For a family of elements `s U` of the rings `F(U)`, compatible with restriction, the global
function on the glued scheme which is `s U` on the chart over `U`. -/
def relativeGluingDataFunction : Γ((relativeGluingData H).glued, ⊤) :=
  -- A function is a morphism to `Spec ℤ[x]`, and morphisms are glued by the colimit property.
  AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} Unit)
    (colimit.desc (relativeGluingData H).functor
      { pt := Spec (.of (MvPolynomial (ULift.{u} Unit) (ULift.{u} ℤ)))
        ι :=
          { app U := (AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} Unit)).symm
              fun _ ↦ (Scheme.ΓSpecIso (F.obj (op U))).inv (s U)
            naturality U V i := by
              have h : Spec.map (F.map i.op) ≫ (AffineSpace.toSpecMvPolyIntEquiv _).symm
                    (fun _ ↦ (Scheme.ΓSpecIso (F.obj (op V))).inv (s V)) =
                  (AffineSpace.toSpecMvPolyIntEquiv (ULift.{u} Unit)).symm
                    fun _ ↦ (Scheme.ΓSpecIso (F.obj (op U))).inv (s U) := by
                rw [AffineSpace.comp_toSpecMvPolyIntEquiv_symm, Function.comp_def, ← hs i]
                simp only [← ConcreteCategory.comp_apply, Scheme.ΓSpecIso_inv_naturality]
              exact (congrArg (· ≫ _) (relativeGluingData_functor_map H i)).trans
                (h.trans (Category.comp_id _).symm) } })
    (ULift.up ())

/-- On the chart over `U`, the function `relativeGluingDataFunction H s hs` is the element `s U` of
`F(U)`. -/
@[simp]
lemma relativeGluingDataChart_appTop_function (U : X.AffineZariskiSite) :
    (relativeGluingDataChart H U).appTop (relativeGluingDataFunction H s hs) =
      (Scheme.ΓSpecIso _).inv (s U) := by
  rw [relativeGluingDataFunction, ← AffineSpace.toSpecMvPolyIntEquiv_comp]
  refine (congrArg (AffineSpace.toSpecMvPolyIntEquiv _ · _) (colimit.ι_desc _ U)).trans ?_
  exact congrFun (Equiv.apply_symm_apply _ _) _

/-- Under the identification of the functions over `U` with `F(U)`, the function
`relativeGluingDataFunction H s hs` is `s U`. -/
@[simp]
lemma relativeGluingDataSectionsIso_hom_function (U : X.AffineZariskiSite) :
    (relativeGluingDataSectionsIso H U).hom
      ((relativeGluingData H).glued.presheaf.map (homOfLE le_top).op
        (relativeGluingDataFunction H s hs)) = s U := by
  have e := top_le_preimage_relativeGluingDataChart H U
  have h : (relativeGluingData H).glued.presheaf.map (homOfLE le_top).op ≫
      (relativeGluingDataChart H U).appLE _ ⊤ e = (relativeGluingDataChart H U).appTop :=
    (Scheme.Hom.map_appLE _ _ _).trans (Scheme.Hom.appLE_eq_app (relativeGluingDataChart H U)
      (U := ⊤))
  rw [relativeGluingDataSectionsIso_hom H U e, ConcreteCategory.comp_apply]
  refine (congrArg _ ((ConcreteCategory.congr_hom h _).trans
    (relativeGluingDataChart_appTop_function H s hs U))).trans ?_
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (F.obj (op U))).inv_hom_id (s U)

end Function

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

/-- A morphism which over every affine open `U` of `X` is the spectrum of `F(U) → Γ(T, q⁻¹ U)`
followed by the chart over `U` is `relativeGluingDataLift H q ψ hψ`. -/
lemma eq_relativeGluingDataLift {f : T ⟶ (relativeGluingData H).glued}
    (hf : ∀ U : X.AffineZariskiSite, (q ⁻¹ᵁ U.toOpens).ι ≫ f =
      (q ⁻¹ᵁ U.toOpens).toSpecΓ ≫ Spec.map (ψ U) ≫ relativeGluingDataChart H U) :
    f = relativeGluingDataLift H q ψ hψ :=
  hom_ext_of_preimage q fun U ↦ (hf U).trans (ι_relativeGluingDataLift H q ψ hψ U).symm

/-- The morphism `relativeGluingDataLift H q ψ hψ` lies over `X` if the homomorphisms
`F(U) → Γ(T, q⁻¹ U)` are compatible with the structure maps. -/
@[reassoc]
lemma relativeGluingDataLift_toBase (h : ∀ U, α.app (op U) ≫ ψ U = q.app U.toOpens) :
    relativeGluingDataLift H q ψ hψ ≫ (relativeGluingData H).toBase = q := by
  refine hom_ext_of_preimage q fun U ↦ ?_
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
      Category.comp_id]
    exact Scheme.toSpecΓ_SpecMap_eq_iff.mpr rfl
  have ha : a ≫ ψ = q.app U.toOpens := Scheme.Opens.toSpecΓ_SpecMap_inj.mp <| by
    rw [Spec.map_comp, reassoc_of% hψ, Scheme.Opens.toSpecΓ_naturality, ← hU.isoSpec_hom, ← hk₁,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨ψ, ha, by rw [reassoc_of% hψ, hk₂]⟩

end

end AlgebraicGeometry.Scheme.AffineZariskiSite
