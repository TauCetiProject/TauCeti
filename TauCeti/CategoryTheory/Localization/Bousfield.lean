/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.Shift.CommShift

import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Bousfield localization functors and reflective subcategories

A *Bousfield localization functor* on a category `C` is an endofunctor `L` with a natural
transformation `η : 𝟭 C ⟶ L` such that `Lη = ηL` is invertible. This is
`CategoryTheory.Functor.IsBousfieldLocalization`, a property of the pair `(L, η)`. Krause calls `L`
a localization functor if some `η` with this property exists.

These pairs are the idempotent monads without their multiplication, which is the inverse of `Lη`.
They are also the reflections onto full subcategories, seen as endofunctors. The condition on `η`
says that every morphism from `X` to an object in the essential image of `L` factors uniquely
through `X ⟶ L X`, that is, `X ⟶ L X` is local for the essential image in the sense of Mathlib's
`CategoryTheory.ObjectProperty.isLocal`. So the essential image is a reflective subcategory, and it
determines `L` with `η` up to unique isomorphism. If both natural transformations commute with
shifts, so does this isomorphism (`commShift_hom_of_comp_eq`).

If `C` has zero morphisms, the kernel of `L` is the left orthogonal of its essential image.

The reflector to a full subcategory is also a localization of categories, at the morphisms
inducing bijections into its objects. These morphisms are the ones that the reflection, viewed as
an endofunctor, sends to isomorphisms.

A left adjoint functor preserves local morphisms when its right adjoint preserves the objects that
they are local for.

## Main definitions

* `CategoryTheory.Functor.IsBousfieldLocalization`: Bousfield localization functors.

## Main results

* `CategoryTheory.Functor.isBousfieldLocalization_iff_isLocal`: the characterization by local
  morphisms.
* `CategoryTheory.Functor.isBousfieldLocalization_iff_exists_monad`: the characterization by
  idempotent monads.
* `CategoryTheory.Adjunction.isBousfieldLocalization`: a left adjoint of a full functor, for
  instance of the inclusion of a reflective subcategory, gives a Bousfield localization functor.
* `CategoryTheory.Functor.IsBousfieldLocalization.isRightAdjoint_ι_essImage`: the essential image is
  reflective.
* `CategoryTheory.Functor.IsBousfieldLocalization.existsUnique_iso_of_essImage_eq`: a Bousfield
  localization functor is determined up to isomorphism by its essential image.
* `CategoryTheory.Functor.IsBousfieldLocalization.leftOrthogonal_essImage`: the kernel is the left
  orthogonal of the essential image.
* `CategoryTheory.Adjunction.isLocalization_isLocal_of_ι`,
  `CategoryTheory.ObjectProperty.isLocalization_leftAdjoint_isLocal` and
  `CategoryTheory.ObjectProperty.isLocalization_reflector_isLocal`: the reflector is a
  localization.
* `CategoryTheory.ObjectProperty.isLocal_iff_isIso_leftAdjoint_map` and
  `CategoryTheory.ObjectProperty.isLocal_iff_isIso_comp_ι_map`: the morphisms inverted by the
  reflection are the local ones.
* `CategoryTheory.ObjectProperty.isoOfIsLocal`: two local morphisms with the same source, to objects
  satisfying the property, have isomorphic targets.
* `CategoryTheory.ObjectProperty.isLocal_biproduct_π`: the projection of a biproduct to one summand
  is local if the other summands are left orthogonal.
* `CategoryTheory.Adjunction.isColocal_essImage_iff`: a right adjoint inverts exactly the
  morphisms colocal for the essential image of its left adjoint.
* `CategoryTheory.Adjunction.isLocal_map`: left adjoints preserve local morphisms.

## References

* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*, Proc. Lond.
  Math. Soc. (3) 102 (2011), Definition 2.4. There `C` is triangulated and `L` is exact.
* H. Krause, *Localization theory for triangulated categories*, in *Triangulated categories*, LMS
  Lecture Note Series 375 (2010), Sections 2.4 to 2.6 and Proposition 4.10.1.
-/

public section

namespace CategoryTheory

-- The right adjoint is not determined by the left side, so this is not a simp lemma.
/-- A right adjoint inverts a morphism if and only if postcomposition with that morphism
induces bijections on morphisms from every object in the essential image of its left adjoint. -/
theorem Adjunction.isColocal_essImage_iff {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X Y : D} (f : X ⟶ Y) :
    F.essImage.isColocal f ↔ IsIso (G.map f) := by
  rw [← F.isoClosure_eq_essImage, ObjectProperty.isoClosure_isColocal]
  constructor
  · intro hf
    exact isIso_of_yoneda_map_bijective _ fun A ↦
      (adj.comp_map_bijective_iff f A).2 (hf _ ⟨A, rfl⟩)
  · rintro hf _ ⟨A, rfl⟩
    exact (adj.comp_map_bijective_iff f A).1
      (ObjectProperty.isColocal_of_isIso ⊤ (G.map f) A trivial)

/-- If the right adjoint `G` of `F` sends the objects satisfying `Q` to objects satisfying `P`, then
`F` sends the maps inducing bijections into the objects satisfying `P` to maps inducing bijections
into the objects satisfying `Q`. -/
theorem Adjunction.isLocal_map {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) {P : ObjectProperty C} {Q : ObjectProperty D} (hG : Q ≤ P.inverseImage G)
    {X Y : C} {f : X ⟶ Y} (hf : P.isLocal f) : Q.isLocal (F.map f) :=
  fun M hM ↦ (adj.map_comp_bijective_iff f M).2 (hf _ (hG _ hM))

open Limits

variable {C : Type*} [Category* C]

namespace ObjectProperty

/-- For a left adjoint `L` of the inclusion of `P`, a map induces bijections into the objects
satisfying `P` exactly when `L` sends it to an isomorphism. -/
theorem isLocal_iff_isIso_leftAdjoint_map {P : ObjectProperty C}
    {L : C ⥤ P.FullSubcategory} (adj : L ⊣ P.ι) {X Y : C} (f : X ⟶ Y) :
    P.isLocal f ↔ IsIso (L.map f) := by
  have hι : P.ι.obj = FullSubcategory.obj := funext fun _ ↦ P.ι_obj
  simpa only [hι, P.range_fullSubcategory_obj, Set.mem_ofPred_eq] using isLocal_iff_isIso_map adj f

/-- For a left adjoint `L` of the inclusion of `P`, a map induces bijections into the objects
satisfying `P` exactly when the reflection `L ⋙ P.ι` sends it to an isomorphism. -/
theorem isLocal_iff_isIso_comp_ι_map {P : ObjectProperty C}
    {L : C ⥤ P.FullSubcategory} (adj : L ⊣ P.ι) {X Y : C} (f : X ⟶ Y) :
    P.isLocal f ↔ IsIso ((L ⋙ P.ι).map f) :=
  (isLocal_iff_isIso_leftAdjoint_map adj f).trans (isIso_iff_of_reflects_iso (L.map f) P.ι).symm

/-- A left adjoint of the inclusion of `P` is a localization at the maps inducing bijections into
the objects satisfying `P`. -/
theorem _root_.CategoryTheory.Adjunction.isLocalization_isLocal_of_ι {P : ObjectProperty C}
    {L : C ⥤ P.FullSubcategory} (adj : L ⊣ P.ι) : L.IsLocalization P.isLocal := by
  have hι : P.ι.obj = FullSubcategory.obj := funext fun _ ↦ P.ι_obj
  simpa only [hι, P.range_fullSubcategory_obj, Set.mem_ofPred_eq] using isLocalization_isLocal adj

/-- The reflector to `P.FullSubcategory` is a localization at the maps inducing bijections into
the objects satisfying `P`. -/
instance isLocalization_leftAdjoint_isLocal (P : ObjectProperty C) [P.ι.IsRightAdjoint] :
    P.ι.leftAdjoint.IsLocalization P.isLocal :=
  (Adjunction.ofIsRightAdjoint P.ι).isLocalization_isLocal_of_ι

/-- The chosen reflector to a reflective full subcategory `P.FullSubcategory` is a localization at
the maps inducing bijections into the objects satisfying `P`. -/
instance isLocalization_reflector_isLocal (P : ObjectProperty C) [Reflective P.ι] :
    (reflector P.ι).IsLocalization P.isLocal :=
  (reflectorAdjunction P.ι).isLocalization_isLocal_of_ι

section NatTrans

variable {D : Type*} [Category* D] {P : ObjectProperty C} {F L G : D ⥤ C} {η : F ⟶ L}
  (hη : ∀ X, P.isLocal (η.app X)) (hG : ∀ X, P (G.obj X))
include hη hG

/-- Let `η : F ⟶ L` be a natural transformation of functors to `C` whose components are `P`-local.
Then every natural transformation from `F` to a functor with values in `P` factors uniquely through
`η`. -/
theorem existsUnique_natTrans_of_isLocal (α : F ⟶ G) : ∃! φ : L ⟶ G, η ≫ φ = α := by
  choose φ hφ using fun X ↦ (hη X _ (hG X)).2 (α.app X)
  dsimp only at hφ
  refine ⟨{ app := φ, naturality := fun X Y f ↦ (hη X _ (hG Y)).1 ?_ }, ?_, fun ψ hψ ↦ ?_⟩
  · dsimp only
    rw [← η.naturality_assoc, hφ, reassoc_of% hφ X, α.naturality]
  · ext X
    exact hφ X
  · ext X
    exact (hη X _ (hG X)).1 ((congr_app hψ X).trans (hφ X).symm)

/-- Let `η : F ⟶ L` be a natural transformation whose components are `P`-local, and `φ : L ⟶ G` a
natural transformation to a functor with values in `P`. If `η` and `η ≫ φ` commute with shifts, then
so does `φ`. -/
theorem commShift_of_isLocal {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A]
    [F.CommShift A] [L.CommShift A] [G.CommShift A] [NatTrans.CommShift η A] (φ : L ⟶ G)
    [NatTrans.CommShift (η ≫ φ) A] : NatTrans.CommShift φ A := by
  refine ⟨fun a ↦ ?_⟩
  ext X
  -- The common target `(G X)⟦a⟧` is isomorphic to `G (X⟦a⟧)`, so `η` is local for it.
  have hX : P.isoClosure ((G.obj X)⟦a⟧) := ⟨_, hG (X⟦a⟧), ⟨((G.commShiftIso a).app X).symm⟩⟩
  refine ((P.isoClosure_isLocal.symm ▸ hη (X⟦a⟧) : P.isoClosure.isLocal _) _ hX).1 ?_
  have h := NatTrans.shift_app_comm (η ≫ φ) a X
  simp only [NatTrans.comp_app, Functor.map_comp, Category.assoc] at h
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [← h, NatTrans.shift_app_comm_assoc]

/-- Two natural transformations `η : F ⟶ L` and `η' : F ⟶ G` whose components are `P`-local, to
functors with values in `P`, are isomorphic by a unique isomorphism `L ≅ G` under `F`. -/
theorem existsUnique_natIso_of_isLocal (hL : ∀ X, P (L.obj X)) {η' : F ⟶ G}
    (hη' : ∀ X, P.isLocal (η'.app X)) : ∃! e : L ≅ G, η ≫ e.hom = η' := by
  obtain ⟨φ, hφ, hφ'⟩ := existsUnique_natTrans_of_isLocal hη hG η'
  obtain ⟨ψ, hψ, -⟩ := existsUnique_natTrans_of_isLocal hη' hL η
  refine ⟨⟨φ, ψ, ?_, ?_⟩, hφ, fun e he ↦ Iso.ext (hφ' _ he)⟩
  · exact (existsUnique_natTrans_of_isLocal hη hL η).unique
      (by rw [reassoc_of% hφ, hψ]) (Category.comp_id η)
  · exact (existsUnique_natTrans_of_isLocal hη' hG η').unique
      (by rw [reassoc_of% hψ, hφ]) (Category.comp_id η')

end NatTrans

section Iso

variable {P : ObjectProperty C} {X Y Y' : C} {f : X ⟶ Y} {f' : X ⟶ Y'} (hf : P.isLocal f)
  (hf' : P.isLocal f') (hY : P Y) (hY' : P Y')

/-- Composing a `P`-local morphism `f` with the factorization of `g` through `f` gives `g`. -/
@[reassoc (attr := simp)]
theorem isLocal.comp_homEquiv_symm_apply (g : X ⟶ Y') : f ≫ (hf.homEquiv Y' hY').symm g = g :=
  (hf.homEquiv Y' hY').apply_symm_apply g

/-- **Uniqueness of the target of a local morphism.** Two `P`-local morphisms `f : X ⟶ Y` and
`f' : X ⟶ Y'` to objects satisfying `P` have isomorphic targets. The isomorphism is compatible with
`f` and `f'` (`CategoryTheory.ObjectProperty.comp_isoOfIsLocal_hom`), and it is the only one, since
`f` is `P`-local. -/
noncomputable def isoOfIsLocal : Y ≅ Y' where
  hom := (hf.homEquiv Y' hY').symm f'
  inv := (hf'.homEquiv Y hY).symm f
  hom_inv_id := (hf.homEquiv Y hY).injective (by simp)
  inv_hom_id := (hf'.homEquiv Y' hY').injective (by simp)

/-- The isomorphism between the targets of two local morphisms sends the first to the second. -/
@[reassoc (attr := simp)]
theorem comp_isoOfIsLocal_hom : f ≫ (isoOfIsLocal hf hf' hY hY').hom = f' := by
  simp [isoOfIsLocal]

/-- The inverse of the isomorphism between the targets of two local morphisms sends the second to
the first. -/
@[reassoc (attr := simp)]
theorem comp_isoOfIsLocal_inv : f' ≫ (isoOfIsLocal hf hf' hY hY').inv = f := by
  simp [isoOfIsLocal]

/-- The isomorphism from the target of a local morphism to itself is the identity. -/
@[simp]
theorem isoOfIsLocal_self : isoOfIsLocal hf hf hY hY = Iso.refl Y :=
  Iso.ext ((hf Y hY).1 (by simp))

/-- The inverse of the isomorphism between the targets of two local morphisms is the isomorphism for
the two morphisms in the other order. -/
@[simp]
theorem isoOfIsLocal_symm : (isoOfIsLocal hf hf' hY hY').symm = isoOfIsLocal hf' hf hY' hY :=
  Iso.ext ((hf' Y hY).1 (by simp))

/-- The isomorphisms between the targets of three local morphisms compose. -/
@[reassoc (attr := simp)]
theorem isoOfIsLocal_hom_comp_hom {Y'' : C} {f'' : X ⟶ Y''} (hf'' : P.isLocal f'') (hY'' : P Y'') :
    (isoOfIsLocal hf hf' hY hY').hom ≫ (isoOfIsLocal hf' hf'' hY' hY'').hom =
      (isoOfIsLocal hf hf'' hY hY'').hom :=
  (hf Y'' hY'').1 (by simp)

/-- The isomorphisms between the targets of three local morphisms compose. -/
@[simp]
theorem isoOfIsLocal_trans {Y'' : C} {f'' : X ⟶ Y''} (hf'' : P.isLocal f'') (hY'' : P Y'') :
    isoOfIsLocal hf hf' hY hY' ≪≫ isoOfIsLocal hf' hf'' hY' hY'' =
      isoOfIsLocal hf hf'' hY hY'' :=
  Iso.ext (by simp)

/-- The isomorphism between the targets of two local morphisms is natural: morphisms `v : Y ⟶ Z` and
`v' : Y' ⟶ Z'` over the same morphism `u` of the sources commute with the isomorphisms. -/
@[reassoc]
theorem isoOfIsLocal_hom_naturality {W Z Z' : C} {g : W ⟶ Z} {g' : W ⟶ Z'} (hg : P.isLocal g)
    (hg' : P.isLocal g') (hZ : P Z) (hZ' : P Z') {u : X ⟶ W} {v : Y ⟶ Z} {v' : Y' ⟶ Z'}
    (h : f ≫ v = u ≫ g) (h' : f' ≫ v' = u ≫ g') :
    v ≫ (isoOfIsLocal hg hg' hZ hZ').hom = (isoOfIsLocal hf hf' hY hY').hom ≫ v' :=
  (hf Z' hZ').1 (by simp [reassoc_of% h, h'])

end Iso

/-- The projection of a biproduct to the summand `X j` is `P`-local if the other summands have no
nonzero morphisms to objects satisfying `P`. -/
theorem isLocal_biproduct_π [HasZeroMorphisms C] {P : ObjectProperty C} {ι : Type*} {X : ι → C}
    [HasBiproduct X] {j : ι} (hX : ∀ i ≠ j, P.leftOrthogonal (X i)) :
    P.isLocal (biproduct.π X j) := by
  classical
  refine fun N hN ↦ ⟨fun f g hfg ↦ (cancel_epi (biproduct.π X j)).1 hfg, fun f ↦
    ⟨biproduct.ι X j ≫ f, biproduct.hom_ext' _ _ fun i ↦ ?_⟩⟩
  by_cases hij : i = j
  · subst hij
    simp
  · dsimp only
    rw [biproduct.ι_π_ne_assoc _ hij, zero_comp, hX i hij (biproduct.ι X i ≫ f) hN]

end ObjectProperty

namespace Functor

/-- `L.IsBousfieldLocalization η` says that the endofunctor `L` with the natural transformation
`η : 𝟭 C ⟶ L` is a Bousfield localization functor: the natural transformations `Lη` and `ηL` from
`L` to `L ⋙ L` are equal and invertible. -/
structure IsBousfieldLocalization (L : C ⥤ C) (η : 𝟭 C ⟶ L) : Prop where
  /-- The natural transformations `Lη` and `ηL` are equal. -/
  map_app (X : C) : L.map (η.app X) = η.app (L.obj X)
  /-- The natural transformation `Lη` is invertible. -/
  isIso_map_app (X : C) : IsIso (L.map (η.app X))

namespace IsBousfieldLocalization

variable {L : C ⥤ C} {η : 𝟭 C ⟶ L}

/-- Let `η : 𝟭 C ⟶ L` have `P`-local components, where `L` takes values in `P`. Then `L` is a
Bousfield localization functor. -/
theorem of_isLocal {P : ObjectProperty C} (hL : ∀ X, P (L.obj X))
    (hη : ∀ X, P.isLocal (η.app X)) : L.IsBousfieldLocalization η := by
  have h (X : C) : L.map (η.app X) = η.app (L.obj X) :=
    (hη X _ (hL _)).1 (η.naturality (η.app X)).symm
  exact ⟨h, fun X ↦ h X ▸ (P.isLocal_iff_isIso _ (hL X) (hL _)).1 (hη _)⟩

/-- Let `η : 𝟭 C ⟶ L` have `P`-local components, where `L` takes values in `P`. Then the essential
image of `L` consists of the objects isomorphic to one in `P`. -/
theorem essImage_eq_isoClosure_of_isLocal {P : ObjectProperty C} (hL : ∀ X, P (L.obj X))
    (hη : ∀ X, P.isLocal (η.app X)) : L.essImage = P.isoClosure := by
  refine le_antisymm (fun X ⟨Y, ⟨e⟩⟩ ↦ ⟨_, hL Y, ⟨e.symm⟩⟩)
    ((ObjectProperty.isoClosure_le_iff _ _).2 fun X hX ↦ ⟨X, ⟨?_⟩⟩)
  have := (P.isLocal_iff_isIso _ hX (hL X)).1 (hη X)
  exact (asIso (η.app X)).symm

variable (h : L.IsBousfieldLocalization η)
include h

/-- An object is in the essential image of a Bousfield localization functor `L` if and only if
`X ⟶ L X` is an isomorphism. -/
theorem essImage_iff_isIso_app (X : C) : L.essImage X ↔ IsIso (η.app X) := by
  refine ⟨fun ⟨Y, ⟨e⟩⟩ ↦ ?_, fun _ ↦ ⟨X, ⟨(asIso (η.app X)).symm⟩⟩⟩
  have : IsIso (η.app (L.obj Y)) := h.map_app Y ▸ h.isIso_map_app Y
  exact (NatTrans.isIso_app_iff_of_iso η e).1 this

/-- The morphism `X ⟶ L X` is local for the essential image of `L`: every morphism from `X` to an
object in the essential image factors uniquely through it. -/
theorem isLocal_app (X : C) : L.essImage.isLocal (η.app X) := by
  intro Z hZ
  have := (h.essImage_iff_isIso_app Z).1 hZ
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun f ↦ L.map f ≫ CategoryTheory.inv (η.app Z), fun g ↦ ?_, fun f ↦ ?_⟩
  · dsimp only
    rw [L.map_comp, h.map_app, Category.assoc, NatIso.naturality_2' η, Functor.id_map]
  · dsimp only
    rw [NatIso.naturality_2' η, Functor.id_map]

/-- A Bousfield localization functor inverts exactly the morphisms that are local for its essential
image. -/
theorem isIso_map_iff {X Y : C} (f : X ⟶ Y) : IsIso (L.map f) ↔ L.essImage.isLocal f := by
  rw [← L.essImage.isLocal_iff_isIso _ (L.obj_mem_essImage X) (L.obj_mem_essImage Y),
    ← L.essImage.isLocal.precomp_iff _ _ (h.isLocal_app X), ← η.naturality,
    L.essImage.isLocal.postcomp_iff _ _ (h.isLocal_app Y), Functor.id_map]

/-- The essential image of a Bousfield localization functor is a reflective subcategory. -/
theorem isRightAdjoint_ι_essImage : L.essImage.ι.IsRightAdjoint := by
  rw [isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top, eq_top_iff]
  -- Composition with `η.app X` represents the morphisms from `X` to the essential image.
  refine fun X _ ↦ (Functor.leftAdjointObjIsDefined_iff _ _).2
    ⟨⟨L.obj X, L.obj_mem_essImage X⟩, ⟨⟨fun {K} ↦ L.essImage.fullyFaithfulι.homEquiv.trans
      ((h.isLocal_app X).homEquiv K.obj K.property), fun a b ↦ ?_⟩⟩⟩
  have hι {K : L.essImage.FullSubcategory} (g : ⟨L.obj X, L.obj_mem_essImage X⟩ ⟶ K) :
      L.essImage.fullyFaithfulι.homEquiv g = g.hom := by
    simp only [Functor.FullyFaithful.homEquiv_apply, ObjectProperty.ι_map]
  simp [hι]

/-- Bousfield localization functors with the same essential image are isomorphic, by a unique
isomorphism compatible with the natural transformations from the identity functor. -/
theorem existsUnique_iso_of_essImage_eq {L' : C ⥤ C} {η' : 𝟭 C ⟶ L'}
    (h' : L'.IsBousfieldLocalization η') (hL : L.essImage = L'.essImage) :
    ∃! e : L ≅ L', η ≫ e.hom = η' :=
  ObjectProperty.existsUnique_natIso_of_isLocal h.isLocal_app
    (fun X ↦ hL ▸ L'.obj_mem_essImage X) L.obj_mem_essImage (fun X ↦ hL ▸ h'.isLocal_app X)

/-- Let `L` with unit `η` be a Bousfield localization functor and `L'` an endofunctor with a
natural transformation `η' : 𝟭 C ⟶ L'`. If both transformations commute with shifts, then so
does the forward map of any isomorphism `e : L ≅ L'` satisfying `η ≫ e.hom = η'`. -/
theorem commShift_hom_of_comp_eq {A : Type*} [AddMonoid A] [HasShift C A] [L.CommShift A]
    {L' : C ⥤ C} [L'.CommShift A] {η' : 𝟭 C ⟶ L'} [NatTrans.CommShift η A]
    [NatTrans.CommShift η' A] (e : L ≅ L') (he : η ≫ e.hom = η') : NatTrans.CommShift e.hom A := by
  subst he
  exact ObjectProperty.commShift_of_isLocal h.isLocal_app (fun X ↦ ⟨X, ⟨e.app X⟩⟩) e.hom

section Zero

variable [HasZeroMorphisms C]

/-- A Bousfield localization functor `L` kills `X` if and only if `X ⟶ L X` is zero. -/
theorem kernel_iff_app_eq_zero (X : C) : L.kernel X ↔ η.app X = 0 := by
  refine ⟨fun hX ↦ hX.eq_of_tgt _ _, fun hX ↦ (IsZero.iff_id_eq_zero _).2 ?_⟩
  refine (h.isLocal_app X _ (L.obj_mem_essImage X)).1 ?_
  dsimp only
  rw [hX, zero_comp, zero_comp]

/-- The kernel of a Bousfield localization functor `L` is the left orthogonal of its essential
image: `L X` is zero if and only if every morphism from `X` to an object in the essential image is
zero. -/
theorem leftOrthogonal_essImage : L.essImage.leftOrthogonal = L.kernel := by
  ext X
  rw [h.kernel_iff_app_eq_zero]
  refine ⟨fun hX ↦ hX _ (L.obj_mem_essImage X), fun hX Z f hZ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := (h.isLocal_app X _ hZ).2 f
  dsimp only
  rw [hX, zero_comp]

end Zero

end IsBousfieldLocalization

/-- An endofunctor `L` with a natural transformation `η : 𝟭 C ⟶ L` is a Bousfield localization
functor if and only if every morphism from `X` to an object in the essential image of `L` factors
uniquely through `η.app X : X ⟶ L.obj X`. -/
theorem isBousfieldLocalization_iff_isLocal {L : C ⥤ C} {η : 𝟭 C ⟶ L} :
    L.IsBousfieldLocalization η ↔ ∀ X, L.essImage.isLocal (η.app X) :=
  ⟨fun h ↦ h.isLocal_app, fun h ↦ .of_isLocal L.obj_mem_essImage h⟩

end Functor

/-- The underlying functor of an idempotent monad is a Bousfield localization functor. -/
theorem Monad.isBousfieldLocalization (T : Monad C) [IsIso T.μ] :
    T.toFunctor.IsBousfieldLocalization T.η where
  map_app X := T.map_unit_app X
  isIso_map_app X := isIso_of_comp_hom_eq_id (T.μ.app X) (T.right_unit X)

/-- An endofunctor `L` with a natural transformation `η : 𝟭 C ⟶ L` is a Bousfield localization
functor if and only if it is isomorphic to the underlying functor of an idempotent monad, by an
isomorphism that takes the unit of the monad to `η`. -/
theorem Functor.isBousfieldLocalization_iff_exists_monad {L : C ⥤ C} {η : 𝟭 C ⟶ L} :
    L.IsBousfieldLocalization η ↔
      ∃ (T : Monad C) (e : T.toFunctor ≅ L), IsIso T.μ ∧ T.η ≫ e.hom = η := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have : IsIso (Functor.whiskerRight η L) := by
      rw [NatTrans.isIso_iff_isIso_app]
      simpa only [Functor.whiskerRight_app] using h.isIso_map_app
    -- The multiplication is the inverse of `Lη`.
    let T : Monad C :=
      { toFunctor := L
        η := η
        μ := CategoryTheory.inv (Functor.whiskerRight η L)
        assoc := fun X ↦ by simp [← h.map_app]
        left_unit := fun X ↦ by simp [← h.map_app]
        right_unit := fun X ↦ by simp }
    exact ⟨T, Iso.refl _, inferInstanceAs (IsIso (CategoryTheory.inv (Functor.whiskerRight η L))),
      Category.comp_id _⟩
  · rintro ⟨T, e, _, rfl⟩
    refine .of_isLocal (P := T.toFunctor.essImage) (fun X ↦ ⟨X, ⟨e.app X⟩⟩) fun X ↦ ?_
    exact MorphismProperty.RespectsIso.postcomp _ _ _ (T.isBousfieldLocalization.isLocal_app X)

namespace Adjunction

variable {D : Type*} [Category* D] {F : C ⥤ D} {G : D ⥤ C} [G.Full] (adj : F ⊣ G)
include adj

/-- If `F` is left adjoint to a full functor `G`, then the unit `X ⟶ G (F X)` is local for the
essential image of `G`. -/
theorem isLocal_essImage_unit_app (X : C) : G.essImage.isLocal (adj.unit.app X) := by
  rw [← G.isoClosure_eq_essImage, ObjectProperty.isoClosure_isLocal]
  rintro _ ⟨Y, rfl⟩
  have h : (fun g ↦ adj.unit.app X ≫ g) ∘ G.map = adj.homEquiv X Y :=
    funext fun g ↦ (adj.homEquiv_unit X Y g).symm
  exact ⟨.of_comp_right (h ▸ (adj.homEquiv X Y).injective) G.map_surjective,
    .of_comp (h ▸ (adj.homEquiv X Y).surjective)⟩

/-- If `F` is left adjoint to a full functor `G`, for instance the inclusion of a reflective
subcategory, then `F ⋙ G` with the unit of the adjunction is a Bousfield localization functor. -/
theorem isBousfieldLocalization : (F ⋙ G).IsBousfieldLocalization adj.unit :=
  .of_isLocal (fun X ↦ G.obj_mem_essImage (F.obj X)) adj.isLocal_essImage_unit_app

/-- If `F` is left adjoint to a full functor `G`, then `F ⋙ G` and `G` have the same essential
image. -/
theorem essImage_comp : (F ⋙ G).essImage = G.essImage := by
  rw [Functor.IsBousfieldLocalization.essImage_eq_isoClosure_of_isLocal
    (fun X ↦ G.obj_mem_essImage (F.obj X)) adj.isLocal_essImage_unit_app,
    ObjectProperty.isoClosure_eq_self]

end Adjunction

end CategoryTheory
