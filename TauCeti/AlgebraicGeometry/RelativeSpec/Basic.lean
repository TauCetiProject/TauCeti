/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Sections

/-!
# The relative spectrum of a quasi-coherent commutative algebra

Let `X` be a scheme. A commutative `𝒪ₓ`-algebra is a commutative monoid object `A` in the symmetric
monoidal category `X.Modules`, and it is quasi-coherent when its underlying module `A.X` is. This
file constructs the relative spectrum `Spec_X(A) ⟶ X` of a quasi-coherent commutative
`𝒪ₓ`-algebra by gluing the affine schemes `Spec Γ(A.X, U)` over the affine opens `U` of `X`.

The sections `Γ(A.X, U)` of a commutative `𝒪ₓ`-algebra form a commutative `Γ(X, U)`-algebra: the
sections functor `Scheme.Modules.sectionsFunctor U` is lax braided monoidal, so it carries `A` to a
commutative monoid in `Γ(X, U)`-modules. Restriction of sections is a ring homomorphism, which gives
a presheaf of commutative rings `A.sectionsPresheaf` on `X` under the structure presheaf. When `A`
is quasi-coherent, the sections over a basic open `X.basicOpen f` of an affine open `U` are the
localization of the sections over `U` at `f` (`CategoryTheory.CommMon.isLocalization_basicOpen`).
This is exactly the input of Mathlib's relative gluing on the small affine Zariski site
(`AlgebraicGeometry.Scheme.AffineZariskiSite.relativeGluingData`).

## Main declarations

* `CategoryTheory.CommMon.isLocalization_basicOpen`: for quasi-coherent `A`, an affine open `U`
  and `f ∈ Γ(X, U)`, `Γ(A.X, X.basicOpen f)` is the localization of `Γ(A.X, U)` away from `f`;
* `AlgebraicGeometry.Scheme.AffineZariskiSite.isPullback_relativeGluingDataChart` and
  `AlgebraicGeometry.Scheme.AffineZariskiSite.isAffineHom_relativeGluingData_toBase`: for any
  presheaf of rings on the affine opens of `X` coequifibered over the structure presheaf, the glued
  scheme is affine over `X`, with chart `Spec F(U)` over each affine open `U`;
* `AlgebraicGeometry.Scheme.AffineZariskiSite.relativeGluingDataMap`: the morphism of glued schemes
  induced by a morphism of such presheaves;
* `CategoryTheory.CommMon.relativeSpec A`: the relative spectrum of a quasi-coherent commutative
  `𝒪ₓ`-algebra, with structure morphism `CategoryTheory.CommMon.relativeSpecToBase A`, which is
  affine;
* `CategoryTheory.CommMon.isPullback_relativeSpecCover`: over an affine open `U` of `X`, the
  relative spectrum is `Spec Γ(A.X, U)`.

## References

* The Stacks Project, [Tag 01LL](https://stacks.math.columbia.edu/tag/01LL) (relative spectrum
  via gluing).
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique II*, §1.3.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry
open Scheme.AffineZariskiSite

open TauCeti

universe u

noncomputable section

variable {X : Scheme.{u}} (A : CommMon X.Modules)

namespace TauCeti

/-- The `Γ(X, U)`-module structure on the sections over a basic open `X.basicOpen f` of an
`𝒪ₓ`-module (`Scheme.Modules.moduleBasicOpen`) is, for a commutative `𝒪ₓ`-algebra, multiplication
by the restriction of the structure map. -/
private lemma smul_basicOpen {U : X.Opens} (f r : Γ(X, U)) (x : Γ(A.X, X.basicOpen f)) :
    r • x = A.X.presheaf.map (homOfLE (X.basicOpen_le f)).op
      (algebraMap Γ(X, U) Γ(A.X, U) r) * x := by
  have h := A.toSectionsPresheaf.naturality (homOfLE (X.basicOpen_le f)).op
  dsimp only [CommMon.sectionsPresheaf] at h
  erw [CommMon.toSectionsPresheaf_app, CommMon.toSectionsPresheaf_app] at h
  have hh := congrArg (fun q ↦ CommRingCat.Hom.hom q r) h
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    CommMon.restrictSections_apply] at hh
  exact (Algebra.smul_def (R := Γ(X, X.basicOpen f)) _ x).trans (congrArg (· * x) hh)

end TauCeti

namespace CategoryTheory.CommMon

/-- The sections of a quasi-coherent commutative `𝒪ₓ`-algebra over the basic open `X.basicOpen f`
of an affine open `U` are the localization of its sections over `U` away from `f`. This is the
algebra counterpart of `AlgebraicGeometry.IsAffineOpen.isLocalization_basicOpen`. -/
theorem isLocalization_basicOpen [A.X.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) :
    letI := (A.restrictSections (homOfLE (X.basicOpen_le f))).toAlgebra
    IsLocalization.Away (algebraMap Γ(X, U) Γ(A.X, U) f) Γ(A.X, X.basicOpen f) := by
  let := (A.restrictSections (homOfLE (X.basicOpen_le f))).toAlgebra
  have hloc := A.X.isLocalizedModule_basicOpenRestrict hU f
  have hres : ∀ r : Γ(X, U), algebraMap Γ(A.X, U) Γ(A.X, X.basicOpen f)
      (algebraMap Γ(X, U) Γ(A.X, U) r) =
        algebraMap Γ(X, X.basicOpen f) Γ(A.X, X.basicOpen f) (algebraMap Γ(X, U) _ r) :=
    fun r ↦ by
      have h := A.toSectionsPresheaf.naturality (homOfLE (X.basicOpen_le f)).op
      dsimp only [CommMon.sectionsPresheaf] at h
      erw [CommMon.toSectionsPresheaf_app, CommMon.toSectionsPresheaf_app] at h
      exact (congrArg (fun q ↦ CommRingCat.Hom.hom q r) h).symm
  -- Each condition for a localization is read off from the module localization `hloc`, using
  -- that `f` acts on sections by multiplication by the image of the structure map.
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    dsimp only
    rw [map_pow, hres]
    exact (X.toRingedSpace.isUnit_res_basicOpen f).map _ |>.pow n
  · intro z
    obtain ⟨⟨x, _, n, rfl⟩, hx⟩ :=
      IsLocalizedModule.surj (Submonoid.powers f) (A.X.basicOpenRestrict f) z
    refine ⟨⟨x, ⟨algebraMap Γ(X, U) Γ(A.X, U) f ^ n, n, rfl⟩⟩, ?_⟩
    dsimp only at hx ⊢
    rw [Submonoid.smul_def, smul_basicOpen, Scheme.Modules.basicOpenRestrict_apply] at hx
    rw [mul_comm, ← map_pow]
    simpa only [RingHom.algebraMap_toAlgebra, CommMon.restrictSections_apply] using hx
  · intro x y h
    have h' : A.X.basicOpenRestrict f x = A.X.basicOpenRestrict f y := by
      rw [Scheme.Modules.basicOpenRestrict_apply, Scheme.Modules.basicOpenRestrict_apply]
      simpa only [RingHom.algebraMap_toAlgebra, CommMon.restrictSections_apply] using h
    obtain ⟨⟨s, hs⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f) h'
    rw [Submonoid.mk_smul, Submonoid.mk_smul] at hc
    obtain ⟨n, rfl⟩ := hs
    refine ⟨⟨_, n, rfl⟩, ?_⟩
    dsimp only
    rw [← map_pow]
    exact (Algebra.smul_def (R := Γ(X, U)) _ x).symm.trans
      (hc.trans (Algebra.smul_def (R := Γ(X, U)) _ y))

/-- On the affine opens of `X`, the presheaf of sections of a quasi-coherent commutative
`𝒪ₓ`-algebra is coequifibered over the structure presheaf: its sections over basic opens are
localizations. This is the condition under which Mathlib glues the spectra of its sections
(`AlgebraicGeometry.Scheme.AffineZariskiSite.relativeGluingData`). -/
theorem coequifibered_toSectionsPresheaf [A.X.IsQuasicoherent] :
    ((toOpensFunctor X).op.whiskerLeft A.toSectionsPresheaf).Coequifibered := by
  apply coequifibered_iff_forall_isLocalizationAway.mpr
  intro U f
  dsimp only [CommMon.sectionsPresheaf]
  erw [Functor.whiskerLeft_app, CommMon.toSectionsPresheaf_app]
  exact A.isLocalization_basicOpen U.property f

end CategoryTheory.CommMon

namespace AlgebraicGeometry.Scheme.AffineZariskiSite

section RelativeGluingData

/-! ### Relative gluing of a coequifibered presheaf of rings

The relative spectrum of a quasi-coherent commutative `𝒪ₓ`-algebra, and its variants such as the
relative spectrum of an equalizer of such algebras, are all glued by Mathlib's
`Scheme.AffineZariskiSite.relativeGluingData` from a presheaf of rings `F` on the affine opens of
`X` under the structure presheaf, coequifibered over it. The lemmas below describe the glued scheme
over the affine opens of `X` for an arbitrary such `F`, and the morphisms of glued schemes induced
by morphisms of such presheaves. -/

variable {F : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
  {α : (toOpensFunctor X).op ⋙ X.presheaf ⟶ F} (H : α.Coequifibered)

/-- The gluing diagram of a coequifibered presheaf of rings on the affine opens is locally
directed. -/
instance isLocallyDirected_relativeGluingData :
    ((relativeGluingData H).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

/-- The chart `Spec F(U)` of the glued scheme over an affine open `U`. It is the member of the open
cover of the glued scheme indexed by `U`, with its source stated as a spectrum. -/
@[expose]
def relativeGluingDataChart (U : X.AffineZariskiSite) :
    Spec (F.obj (op U)) ⟶ (relativeGluingData H).glued :=
  (relativeGluingData H).cover.f U

/-- The chart over `U` is the member of the open cover of the glued scheme indexed by `U`. -/
lemma relativeGluingDataChart_def (U : X.AffineZariskiSite) :
    relativeGluingDataChart H U = (relativeGluingData H).cover.f U :=
  (rfl)

instance isOpenImmersion_relativeGluingDataChart (U : X.AffineZariskiSite) :
    IsOpenImmersion (relativeGluingDataChart H U) :=
  (relativeGluingData H).cover.map_prop U

/-- The charts of the glued scheme are compatible with restriction. -/
@[reassoc (attr := simp)]
lemma map_comp_relativeGluingDataChart {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    Spec.map (F.map i.op) ≫ relativeGluingDataChart H V = relativeGluingDataChart H U :=
  colimit.w (relativeGluingData H).functor i

/-- The transition maps between the charts of the glued scheme are the spectra of the restriction
maps of `F`. -/
lemma relativeGluingData_functor_map {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    (relativeGluingData H).functor.map i = Spec.map (F.map i.op) :=
  (rfl)

lemma relativeGluingData_cover_X
    (U : X.AffineZariskiSite) : (relativeGluingData H).cover.X U = Spec (F.obj (op U)) :=
  (rfl)

/-- Over an affine open `U`, the structure morphism of the glued scheme is `Spec` of the structure
map `Γ(X, U) ⟶ F(U)`. -/
@[reassoc (attr := simp)]
lemma relativeGluingDataChart_toBase
    (U : X.AffineZariskiSite) :
    relativeGluingDataChart H U ≫ (relativeGluingData H).toBase =
      Spec.map (α.app (op U)) ≫ U.property.fromSpec :=
  colimit.ι_desc _ _

/-- The preimage of an affine open `U` under the structure morphism of the glued scheme is the
image of the chart `Spec F(U)`. -/
lemma relativeGluingData_toBase_preimage
    (U : X.AffineZariskiSite) :
    (relativeGluingData H).toBase ⁻¹ᵁ U.val = (relativeGluingDataChart H U).opensRange := by
  have h := (relativeGluingData H).toBase_preimage_eq_opensRange_ι U
  simp only [Scheme.Opens.opensRange_ι] at h
  exact h

/-- Over an affine open `U` of `X`, the glued scheme is `Spec F(U)`: its chart over `U` is the
base change of the structure morphism along `U ⟶ X`. -/
lemma isPullback_relativeGluingDataChart
    (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (α.app (op U)) ≫ U.property.isoSpec.inv)
      (relativeGluingDataChart H U) U.val.ι (relativeGluingData H).toBase :=
  (relativeGluingData H).isPullback_natTrans_ι_toBase U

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

/-- The structure morphism of the scheme glued from a coequifibered presheaf of rings is affine. -/
instance isAffineHom_relativeGluingData_toBase :
    IsAffineHom (relativeGluingData H).toBase := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
  let V : X.AffineZariskiSite := ⟨U.val, U.property⟩
  refine ⟨V.val, hxU, V.property, ?_⟩
  rw [relativeGluingData_toBase_preimage H V]
  exact isAffineOpen_opensRange _

section Map

variable {F G E : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
  {α : (toOpensFunctor X).op ⋙ X.presheaf ⟶ F} (H : α.Coequifibered)
  {β : (toOpensFunctor X).op ⋙ X.presheaf ⟶ G} (H' : β.Coequifibered)
  {γ : (toOpensFunctor X).op ⋙ X.presheaf ⟶ E} (H'' : γ.Coequifibered)

/-- The morphism of glued schemes induced by a morphism `φ : F ⟶ G` of coequifibered presheaves of
rings on the affine opens of `X`, contravariant in `φ`. -/
def relativeGluingDataMap (φ : F ⟶ G) :
    (relativeGluingData H').glued ⟶ (relativeGluingData H).glued :=
  colimMap (Functor.whiskerRight φ.rightOp Scheme.Spec)

/-- On the chart over `U`, the morphism of glued schemes induced by `φ` is `Spec` of `φ`. -/
@[reassoc (attr := simp)]
lemma relativeGluingDataChart_relativeGluingDataMap (φ : F ⟶ G) (U : X.AffineZariskiSite) :
    relativeGluingDataChart H' U ≫ relativeGluingDataMap H H' φ =
      Spec.map (φ.app (op U)) ≫ relativeGluingDataChart H U :=
  ι_colimMap _ U

/-- The morphism of glued schemes induced by a morphism of presheaves of rings under the structure
presheaf lies over `X`. -/
@[reassoc]
lemma relativeGluingDataMap_toBase {φ : F ⟶ G} (h : α ≫ φ = β) :
    relativeGluingDataMap H H' φ ≫ (relativeGluingData H).toBase =
      (relativeGluingData H').toBase := by
  subst h
  refine colimit.hom_ext fun U ↦ ?_
  -- Composed as terms, since the objects of the cover are the spectra `Spec (F.obj (op U))` only
  -- after unfolding (`relativeGluingData_cover_X`), which `rw` does not do.
  exact (relativeGluingDataChart_relativeGluingDataMap_assoc H H' φ U _).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (Spec.map (φ.app (op U)) ≫ ·) (relativeGluingDataChart_toBase H U)).trans <|
    (Spec.map_comp_assoc _ _ _).symm.trans (relativeGluingDataChart_toBase H' U).symm

/-- The morphisms of glued schemes induced by morphisms of presheaves of rings compose. -/
@[reassoc (attr := simp)]
lemma relativeGluingDataMap_comp (φ : F ⟶ G) (ψ : G ⟶ E) :
    relativeGluingDataMap H' H'' ψ ≫ relativeGluingDataMap H H' φ =
      relativeGluingDataMap H H'' (φ ≫ ψ) := by
  refine colimit.hom_ext fun U ↦ ?_
  -- Composed as terms for the same reason as in `relativeGluingDataMap_toBase`.
  exact (relativeGluingDataChart_relativeGluingDataMap_assoc H' H'' ψ U _).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (Spec.map (ψ.app (op U)) ≫ ·)
      (relativeGluingDataChart_relativeGluingDataMap H H' φ U)).trans <|
    (Spec.map_comp_assoc _ _ _).symm.trans
      (relativeGluingDataChart_relativeGluingDataMap H H'' (φ ≫ ψ) U).symm

/-- The morphism of glued schemes induced by the identity is the identity. -/
@[simp]
lemma relativeGluingDataMap_id :
    relativeGluingDataMap H H (𝟙 F) = 𝟙 (relativeGluingData H).glued := by
  refine colimit.hom_ext fun U ↦ ?_
  refine (relativeGluingDataChart_relativeGluingDataMap H H (𝟙 F) U).trans ?_
  rw [NatTrans.id_app, Spec.map_id]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Map

end RelativeGluingData

end AlgebraicGeometry.Scheme.AffineZariskiSite

namespace CategoryTheory.CommMon

variable [A.X.IsQuasicoherent]

/-- The relative gluing datum of a quasi-coherent commutative `𝒪ₓ`-algebra: the affine schemes
`Spec Γ(A.X, U)` over the affine opens `U` of `X`. -/
@[expose]
def relativeSpecGluingData :
    (directedCover X).RelativeGluingData :=
  relativeGluingData A.coequifibered_toSectionsPresheaf

/-- The gluing diagram of the relative spectrum is locally directed. -/
instance isLocallyDirected_relativeSpecGluingData :
    (A.relativeSpecGluingData.functor ⋙ Scheme.forget).IsLocallyDirected :=
  isLocallyDirected_relativeGluingData _

/-- The relative spectrum `Spec_X(A)` of a quasi-coherent commutative `𝒪ₓ`-algebra `A`, glued from
the affine schemes `Spec Γ(A.X, U)` over the affine opens `U` of `X`. -/
@[expose, stacks 01LL]
def relativeSpec : Scheme.{u} :=
  A.relativeSpecGluingData.glued

/-- The structure morphism `Spec_X(A) ⟶ X` of the relative spectrum. -/
@[expose]
def relativeSpecToBase : A.relativeSpec ⟶ X :=
  A.relativeSpecGluingData.toBase

/-- The open cover of the relative spectrum by the spectra `Spec Γ(A.X, U)` of the sections over
the affine opens `U` of `X`. -/
@[expose]
def relativeSpecCover : A.relativeSpec.OpenCover :=
  A.relativeSpecGluingData.cover

instance isOpenImmersion_relativeSpecCover_f
    (U : X.AffineZariskiSite) : IsOpenImmersion (A.relativeSpecCover.f U) :=
  A.relativeSpecCover.map_prop U

lemma relativeSpecCover_X (U : X.AffineZariskiSite) :
    A.relativeSpecCover.X U = Spec (CommRingCat.of Γ(A.X, U.val)) :=
  (rfl)

/-- The member of the cover of the relative spectrum indexed by `U` is the chart over `U` of the
scheme glued from the presheaf of sections of `A`. -/
lemma relativeSpecCover_f (U : X.AffineZariskiSite) :
    A.relativeSpecCover.f U = relativeGluingDataChart A.coequifibered_toSectionsPresheaf U :=
  (rfl)

/-- Over an affine open `U`, the structure morphism of the relative spectrum is `Spec` of the
structure map `Γ(X, U) ⟶ Γ(A.X, U)`. -/
@[reassoc]
lemma relativeSpecCover_f_relativeSpecToBase
    (U : X.AffineZariskiSite) :
    A.relativeSpecCover.f U ≫ A.relativeSpecToBase =
      Spec.map (A.toSectionsPresheaf.app (op U.val)) ≫ U.property.fromSpec := by
  rw [relativeSpecCover_f]
  exact relativeGluingDataChart_toBase A.coequifibered_toSectionsPresheaf U

/-- The preimage of an affine open `U` under the structure morphism of the relative spectrum is the
image of the chart `Spec Γ(A.X, U)`. -/
lemma relativeSpecToBase_preimage (U : X.AffineZariskiSite) :
    A.relativeSpecToBase ⁻¹ᵁ U.val = (A.relativeSpecCover.f U).opensRange := by
  simp only [relativeSpecCover_f]
  exact relativeGluingData_toBase_preimage A.coequifibered_toSectionsPresheaf U

/-- Over an affine open `U` of `X`, the relative spectrum is `Spec Γ(A.X, U)`: the chart of the
relative spectrum over `U` is the base change of the structure morphism along `U ⟶ X`. -/
lemma isPullback_relativeSpecCover (U : X.AffineZariskiSite) :
    IsPullback (Spec.map (A.toSectionsPresheaf.app (op U.val)) ≫ U.property.isoSpec.inv)
      (A.relativeSpecCover.f U) U.val.ι A.relativeSpecToBase := by
  rw [relativeSpecCover_f]
  exact isPullback_relativeGluingDataChart A.coequifibered_toSectionsPresheaf U

/-- The structure morphism of the relative spectrum is affine. -/
instance isAffineHom_relativeSpecToBase :
    IsAffineHom A.relativeSpecToBase :=
  isAffineHom_relativeGluingData_toBase A.coequifibered_toSectionsPresheaf

end CategoryTheory.CommMon

end
