/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosedSubfunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Zariski.Subcanonical

/-!
# FOP schemes: locally representable functors

Let `R` be a commutative ring. A functor `F : (CommAlgCat R)ᵒᵖᵒᵖ ⥤ Type u` on the affine site is a
*FOP scheme over `R`* when it is a sheaf for the algebraic Zariski topology and has a
Zariski-jointly surjective family of open subfunctors, each of which is representable by an
`R`-algebra. This is the functor-of-points definition of a scheme
(Demazure–Gabriel I.1.3.11, Eisenbud–Harris Theorem VI-14), stated without locally ringed spaces.

## Main definitions

* `TauCeti.FunctorOfPoints.IsLocallyRepresentable F`: `F` is a FOP scheme over `R`.
* `TauCeti.FunctorOfPoints.LocallyRepresentable R`: the category of FOP schemes over `R`, the full
  subcategory of Zariski sheaves whose underlying presheaf is locally representable.
* `TauCeti.FunctorOfPoints.LocallyRepresentable.mk F hF`: the FOP scheme with underlying presheaf
  `F`; `LocallyRepresentable.toPresheaf R` forgets back to presheaves, fully faithfully.
* `TauCeti.FunctorOfPoints.LocallyRepresentable.affine R`: the affine FOP schemes `h_A`, as a fully
  faithful functor `(CommAlgCat R)ᵒᵖ ⥤ LocallyRepresentable R`.

## Main statements

* `isLocallyRepresentable_of_isRepresentable`: every representable functor `h_A` is a FOP
  scheme, by subcanonicity of the algebraic Zariski topology.
* `IsLocallyRepresentable.of_iso`: being a FOP scheme is invariant under isomorphism.
-/

public section

open CategoryTheory Opposite TauCeti.CommAlgCat

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- A functor on the affine site is a FOP scheme over `R` when it is a Zariski sheaf with a
Zariski-jointly surjective family of open subfunctors, each representable by an `R`-algebra. -/
structure IsLocallyRepresentable (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) : Prop where
  isSheaf : Presheaf.IsSheaf (zariskiTopology R) F
  exists_cover : ∃ (ι : Type u) (U : ι → Subfunctor F),
    (∀ i, IsOpenSubfunctor (U i)) ∧ (∀ i, (U i).toFunctor.IsRepresentable) ∧
      JointlySurjectiveZariski U

/-- Every representable functor `h_A` is a FOP scheme: it is a Zariski sheaf by subcanonicity, and
it is covered by the open subfunctor `⊤`. -/
theorem isLocallyRepresentable_of_isRepresentable (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u)
    [F.IsRepresentable] : IsLocallyRepresentable F where
  isSheaf := (isSheaf_iff_isSheaf_of_type _ _).2
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable F)
  exists_cover := by
    refine ⟨PUnit, fun _ ↦ ⊤, fun _ ↦ isOpenSubfunctor_top, fun _ ↦ ?_, ?_⟩
    · exact isRepresentable_of_natIso F (asIso (⊤ : Subfunctor F).ι).symm
    · rw [jointlySurjectiveZariski_iff_sheafify_iSup_eq_top, iSup_const]
      exact top_le_iff.1 (Subfunctor.le_sheafify _ _)

/-- Being a FOP scheme is invariant under isomorphism of functors: the cover of `F` pulls back
along `e.inv` to a cover of `G`. -/
theorem IsLocallyRepresentable.of_iso {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (e : F ≅ G)
    (hF : IsLocallyRepresentable F) : IsLocallyRepresentable G where
  isSheaf := (Presheaf.isSheaf_of_iso_iff e).1 hF.isSheaf
  exists_cover := by
    obtain ⟨ι, U, hopen, hrep, hcov⟩ := hF.exists_cover
    refine ⟨ι, fun i ↦ (U i).preimage e.inv, fun i ↦ (hopen i).preimage e.inv, fun i ↦ ?_, ?_⟩
    · have hiso : ∀ X, IsIso (((U i).fromPreimage e.inv).app X) := by
        intro X
        rw [isIso_iff_bijective]
        refine ⟨fun x y h ↦ Subtype.ext ?_, fun y ↦ ⟨⟨e.hom.app X y.val, ?_⟩, Subtype.ext ?_⟩⟩
        · -- `fromPreimage` applies `e.inv` to the underlying point.
          have h' : e.inv.app X x.val = e.inv.app X y.val := congr_arg Subtype.val h
          simpa using congr_arg (e.hom.app X) h'
        · simp
        · -- `fromPreimage` applies `e.inv` to the underlying point.
          change e.inv.app X (e.hom.app X y.val) = y.val
          simp
      have : IsIso ((U i).fromPreimage e.inv) := NatIso.isIso_of_isIso_app _
      exact isRepresentable_of_natIso _ (asIso ((U i).fromPreimage e.inv)).symm
    · rw [jointlySurjectiveZariski_iff] at hcov ⊢
      intro A x
      obtain ⟨n, f, hf, hk⟩ := hcov A (e.inv.app _ x)
      refine ⟨n, f, hf, fun k ↦ ?_⟩
      obtain ⟨i, hi⟩ := hk k
      exact ⟨i, by simpa [NatTrans.naturality_apply] using hi⟩

variable (R) in
/-- The category of FOP schemes over `R`: Zariski sheaves on the affine site whose underlying
presheaf is locally representable. Morphisms are natural transformations. -/
abbrev LocallyRepresentable :=
  ObjectProperty.FullSubcategory fun F : Sheaf (zariskiTopology R) (Type u) =>
    IsLocallyRepresentable F.obj

namespace LocallyRepresentable

/-- The FOP scheme with underlying presheaf `F`. -/
def mk (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) (hF : IsLocallyRepresentable F) :
    LocallyRepresentable R :=
  ⟨⟨F, hF.isSheaf⟩, hF⟩

@[simp]
lemma mk_obj_obj (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) (hF : IsLocallyRepresentable F) :
    (mk F hF).obj.obj = F :=
  (rfl)

/-- The underlying presheaf of a FOP scheme is locally representable. -/
lemma isLocallyRepresentable (X : LocallyRepresentable R) : IsLocallyRepresentable X.obj.obj :=
  X.property

variable (R) in
/-- The forgetful functor from FOP schemes over `R` to presheaves on the affine site. -/
abbrev toPresheaf : LocallyRepresentable R ⥤ ((CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :=
  ObjectProperty.ι _ ⋙ sheafToPresheaf _ _

variable (R) in
/-- The forgetful functor from FOP schemes to presheaves is fully faithful. -/
def fullyFaithfulToPresheaf : (toPresheaf R).FullyFaithful :=
  (ObjectProperty.fullyFaithfulι _).comp (fullyFaithfulSheafToPresheaf _ _)

instance : (toPresheaf R).Full := (fullyFaithfulToPresheaf R).full

instance : (toPresheaf R).Faithful := (fullyFaithfulToPresheaf R).faithful

variable (R) in
/-- The affine FOP schemes: an `R`-algebra `A` gives the FOP scheme `h_A`. Its underlying presheaf
and its action on morphisms are those of the Yoneda embedding (`affine_obj_obj_obj`,
`affine_map_hom_hom`, `affineCompToPresheafIso`). -/
def affine : (CommAlgCat.{u} R)ᵒᵖ ⥤ LocallyRepresentable R :=
  ObjectProperty.lift _ (zariskiTopology R).yoneda fun A ↦
    isLocallyRepresentable_of_isRepresentable (yoneda.obj A)

/-- The underlying presheaf of the affine FOP scheme of `A` is `h_A`. -/
@[simp]
lemma affine_obj_obj_obj (A : (CommAlgCat.{u} R)ᵒᵖ) : ((affine R).obj A).obj.obj = yoneda.obj A :=
  (rfl)

/-- On morphisms, the affine FOP schemes act as the Yoneda embedding. -/
@[simp]
lemma affine_map_hom_hom {A B : (CommAlgCat.{u} R)ᵒᵖ} (f : A ⟶ B) :
    ((affine R).map f).hom.hom =
      eqToHom (affine_obj_obj_obj A) ≫ yoneda.map f ≫ eqToHom (affine_obj_obj_obj B).symm := by
  -- Inside this file `affine` unfolds, and both `eqToHom`s are identities.
  rfl

variable (R) in
/-- The underlying presheaves of the affine FOP schemes are the representable functors. -/
def affineCompToPresheafIso : affine R ⋙ toPresheaf R ≅ yoneda :=
  NatIso.ofComponents (fun A ↦ eqToIso (affine_obj_obj_obj A)) fun f ↦ by
    simp [affine_map_hom_hom]

variable (R) in
/-- The affine FOP schemes form a fully faithful functor. -/
def fullyFaithfulAffine : (affine R).FullyFaithful :=
  .ofCompFaithful (G := toPresheaf R) <| Functor.FullyFaithful.ofIso Yoneda.fullyFaithful
    (affineCompToPresheafIso R).symm

instance : (affine R).Full := (fullyFaithfulAffine R).full

instance : (affine R).Faithful := (fullyFaithfulAffine R).faithful

end LocallyRepresentable

end TauCeti.FunctorOfPoints
