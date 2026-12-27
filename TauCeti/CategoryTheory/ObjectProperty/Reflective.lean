/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Localization.Bousfield
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
import Mathlib.CategoryTheory.RepresentedBy
import TauCeti.CategoryTheory.Localization.Bousfield

/-!
# Reflective object properties

Let `P` be a property of objects of a category with zero morphisms whose inclusion has a left
adjoint `L`, the reflection. The reflection of an object `X` is zero exactly when `X` has no nonzero
map to an object satisfying `P` (`CategoryTheory.ObjectProperty.isZero_ι_obj_leftAdjoint_obj_iff`):
maps out of `ι(L X)` to objects satisfying `P` correspond to maps out of `X`, by composition with
the unit `X ⟶ ι(L X)`.

For any left adjoint `L` of the inclusion of `P`, maps from `ι(L X)` to an object satisfying `P`
correspond to maps from `X` by precomposition with the unit
(`CategoryTheory.ObjectProperty.bijective_unit_app_comp`), and when `P` is closed under
isomorphisms the unit at `X` is an isomorphism exactly when `X` satisfies `P`
(`CategoryTheory.ObjectProperty.isIso_unit_app_iff`). Two left adjoints of the inclusions of equal
properties agree, compatibly with the units
(`CategoryTheory.ObjectProperty.leftAdjointUniqOfEq`). Conversely, a natural transformation
`X ⟶ G X` into objects satisfying `P` with this universal property exhibits `G` as such a left
adjoint (`CategoryTheory.ObjectProperty.adjunctionOfBijectiveComp`).

A `P`-local morphism `f : X ⟶ Y` to an object satisfying `P`, that is, one through which every
morphism from `X` to an object satisfying `P` factors uniquely, exhibits `Y` as the reflection of
`X` (`CategoryTheory.Adjunction.isoOfIsLocal`), compatibly with the units and naturally in `f`.

Without assuming an adjoint, a partial left adjoint of the inclusion is defined at `X` exactly when
some morphism from `X` to an object satisfying `P` has this universal property, which is Mathlib's
`CategoryTheory.ObjectProperty.isLocal`
(`CategoryTheory.ObjectProperty.leftAdjointObjIsDefined_ι_iff`). The dual statement for partial
right adjoints is `CategoryTheory.ObjectProperty.rightAdjointObjIsDefined_ι_iff`.

If `P` and `Q` are reflective and the reflection onto `Q` sends objects satisfying `P` to objects
satisfying `P`, then `P ⊓ Q` is reflective
(`CategoryTheory.ObjectProperty.infReflectorAdjunction`,
`CategoryTheory.ObjectProperty.isRightAdjoint_ι_inf`): the reflection of `X` onto `P ⊓ Q`
(`CategoryTheory.ObjectProperty.infReflector`) is the reflection onto `Q` of the reflection of `X`
onto `P`. This builds reflections onto intersections one property at a time, for instance derived
completion along a finitely generated ideal from derived completions along its generators. Under the
same condition, the reflection onto `P` of the unit of the reflection onto `Q` is `Q`-local
(`CategoryTheory.ObjectProperty.isLocal_reflector_map_unit_app`).

Let `F ⊣ G` be an adjunction between `C` and `D` such that `G` sends objects satisfying `Q` to
objects satisfying `P`. If `Q` is reflective, then `F` followed by the reflection onto `Q` is left
adjoint to the restriction of `G` to the objects satisfying `Q`
(`CategoryTheory.Adjunction.restrictReflective`). If `P` is reflective too, then `F` followed
by the reflection onto `Q` does not change when an object is replaced by its reflection onto `P`
(`CategoryTheory.Adjunction.reflectorCompIso`).
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

section Unit

variable {C : Type*} [Category* C] {P : ObjectProperty C} {L : C ⥤ P.FullSubcategory}

/-- **The universal property of a reflection.** For a left adjoint `L` of the inclusion of `P`,
every map from `X` to an object satisfying `P` factors uniquely through the unit `X ⟶ ι(L X)`. -/
theorem bijective_unit_app_comp (adj : L ⊣ P.ι) (X : C) {Y : C} (hY : P Y) :
    Function.Bijective fun f : P.ι.obj (L.obj X) ⟶ Y ↦ adj.unit.app X ≫ f :=
  -- Precomposition with the unit is the adjunction bijection, up to the full faithfulness of `ι`.
  ((fullyFaithfulι P).homEquiv.symm.trans (adj.homEquiv X ⟨Y, hY⟩)).bijective

/-- Let `L` be a left adjoint of the inclusion of `P`, and let the property `R` imply `P`. If the
morphism `f` is `R`-local, then so is its reflection `ι(L f)`. -/
theorem isLocal_ι_map_leftAdjoint_map (adj : L ⊣ P.ι) {R : ObjectProperty C} (hR : R ≤ P)
    {X Y : C} {f : X ⟶ Y} (hf : R.isLocal f) : R.isLocal (P.ι.map (L.map f)) := by
  have hunit (Z : C) : R.isLocal (adj.unit.app Z) :=
    fun _ hW ↦ bijective_unit_app_comp adj Z (hR _ hW)
  -- This states the source of the unit as `X` rather than `(𝟭 C).obj X`, so that it rewrites.
  have hu : f ≫ adj.unit.app Y = adj.unit.app X ≫ P.ι.map (L.map f) := (adj.unit_naturality f).symm
  exact R.isLocal.of_precomp _ _ (hunit X) (hu ▸ R.isLocal.comp_mem _ _ hf (hunit Y))

/-- For a left adjoint `L` of the inclusion of `P`, the reflection `ι(L X)` is zero exactly when `X`
is left orthogonal to `P`, that is, has no nonzero map to an object satisfying `P`. -/
theorem isZero_ι_obj_leftAdjoint_obj_iff [HasZeroMorphisms C] (adj : L ⊣ P.ι) {X : C} :
    IsZero (P.ι.obj (L.obj X)) ↔ P.leftOrthogonal X := by
  have h := adj.isBousfieldLocalization.leftOrthogonal_essImage
  rw [adj.essImage_comp, essImage_ι] at h
  refine (iff_of_eq (congrFun h X)).symm.trans
    ⟨antitone_leftOrthogonal P.le_isoClosure X, fun hX Y f ⟨Z, hZ, ⟨e⟩⟩ ↦ ?_⟩
  exact (cancel_mono e.hom).1 ((hX (f ≫ e.hom) hZ).trans zero_comp.symm)

/-- For a left adjoint `L` of the inclusion of a property `P` closed under isomorphisms, the unit
`X ⟶ ι(L X)` is an isomorphism exactly when `X` satisfies `P`. -/
theorem isIso_unit_app_iff [P.IsClosedUnderIsomorphisms] (adj : L ⊣ P.ι) (X : C) :
    IsIso (adj.unit.app X) ↔ P X :=
  adj.isIso_unit_app_iff_mem_essImage.trans (by rw [essImage_ι, isoClosure_eq_self])

/-- **Uniqueness of reflections.** Left adjoints `L` and `L'` of the inclusions of equal properties
`P` and `Q` agree, as endofunctors of `C`. The isomorphism is compatible with the units
(`CategoryTheory.ObjectProperty.unit_app_comp_leftAdjointUniqOfEq_hom_app`,
`CategoryTheory.ObjectProperty.unit_app_comp_leftAdjointUniqOfEq_inv_app`). -/
noncomputable def leftAdjointUniqOfEq {Q : ObjectProperty C} {L' : C ⥤ Q.FullSubcategory}
    (adj : L ⊣ P.ι) (adj' : L' ⊣ Q.ι) (h : P = Q) : L ⋙ P.ι ≅ L' ⋙ Q.ι := by
  subst h
  exact Functor.isoWhiskerRight (adj.leftAdjointUniq adj') P.ι

/-- The isomorphism between two reflections onto equal properties sends the unit of the first to
the unit of the second. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_leftAdjointUniqOfEq_hom_app {Q : ObjectProperty C}
    {L' : C ⥤ Q.FullSubcategory} (adj : L ⊣ P.ι) (adj' : L' ⊣ Q.ι) (h : P = Q) (X : C) :
    adj.unit.app X ≫ (leftAdjointUniqOfEq adj adj' h).hom.app X = adj'.unit.app X := by
  subst h
  exact Adjunction.unit_leftAdjointUniq_hom_app adj adj' X

/-- The inverse of the isomorphism between two reflections onto equal properties sends the unit of
the second to the unit of the first. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_leftAdjointUniqOfEq_inv_app {Q : ObjectProperty C}
    {L' : C ⥤ Q.FullSubcategory} (adj : L ⊣ P.ι) (adj' : L' ⊣ Q.ι) (h : P = Q) (X : C) :
    adj'.unit.app X ≫ (leftAdjointUniqOfEq adj adj' h).inv.app X = adj.unit.app X := by
  rw [← unit_app_comp_leftAdjointUniqOfEq_hom_app adj adj' h, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id]

/-- **Recognition of reflections.** Let `η : 𝟭 C ⟶ G` be a natural transformation such that every
`G X` satisfies `P` and every map from `X` to an object satisfying `P` factors uniquely through
`η.app X`. Then `G`, with values in the objects satisfying `P`, is left adjoint to the inclusion of
`P`, with unit `η` (`CategoryTheory.ObjectProperty.adjunctionOfBijectiveComp_unit_app`). -/
noncomputable def adjunctionOfBijectiveComp {G : C ⥤ C} (η : 𝟭 C ⟶ G) (hG : ∀ X, P (G.obj X))
    (hη : ∀ X Y, P Y → Function.Bijective fun f : G.obj X ⟶ Y ↦ η.app X ≫ f) :
    P.lift G hG ⊣ P.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y := (fullyFaithfulι P).homEquiv.trans
        (Equiv.ofBijective _ (hη X Y.obj Y.property))
      homEquiv_naturality_left_symm {_ _ Y} f g := by
        rw [Equiv.symm_apply_eq]
        have h := (Equiv.ofBijective _ (hη _ _ Y.property)).apply_symm_apply g
        rw [Equiv.ofBijective_apply] at h
        simp only [Functor.FullyFaithful.homEquiv]
        simpa [h] using η.naturality_assoc f ((Equiv.ofBijective _ (hη _ _ Y.property)).symm g)
      homEquiv_naturality_right f g := by
        simp [Functor.FullyFaithful.homEquiv] }

/-- The unit of the adjunction recognized from a natural transformation `η` is `η`. -/
@[simp]
theorem adjunctionOfBijectiveComp_unit_app {G : C ⥤ C} (η : 𝟭 C ⟶ G) (hG : ∀ X, P (G.obj X))
    (hη : ∀ X Y, P Y → Function.Bijective fun f : G.obj X ⟶ Y ↦ η.app X ≫ f) (X : C) :
    (adjunctionOfBijectiveComp η hG hη).unit.app X = η.app X := by
  simp [adjunctionOfBijectiveComp, Functor.FullyFaithful.homEquiv]

end Unit

section Partial

variable {C : Type*} [Category* C] (P : ObjectProperty C) {X : C}

/-- The partial left adjoint of the inclusion of `P` is defined at `X` if and only if there is a
`P`-local morphism from `X` to an object satisfying `P`: every morphism from `X` to an object
satisfying `P` factors uniquely through it. -/
theorem leftAdjointObjIsDefined_ι_iff :
    P.ι.leftAdjointObjIsDefined X ↔ ∃ (Y : C) (f : X ⟶ Y), P Y ∧ P.isLocal f := by
  rw [Functor.leftAdjointObjIsDefined_iff]
  refine ⟨fun ⟨Y, ⟨h⟩⟩ ↦ ⟨Y.obj, h.homEquiv (𝟙 Y), Y.property, fun K hK ↦ ?_⟩,
    fun ⟨Y, f, hY, hf⟩ ↦ ⟨⟨Y, hY⟩, ⟨⟨fun {K} ↦ P.fullyFaithfulι.homEquiv.trans
      (hf.homEquiv K.obj K.property), fun a b ↦ ?_⟩⟩⟩⟩
  · have hg (g : Y.obj ⟶ K) : (h.homEquiv (𝟙 Y) : X ⟶ Y.obj) ≫ g =
        P.fullyFaithfulι.homEquiv.symm.trans (h.homEquiv (Y := ⟨K, hK⟩)) g :=
      (h.homEquiv_eq (homMk (Y := ⟨K, hK⟩) g)).symm
    simpa only [hg] using Equiv.bijective _
  · exact (Category.assoc f b.hom a.hom).symm

/-- The partial right adjoint of the inclusion of `P` is defined at `X` if and only if there is a
`P`-colocal morphism to `X` from an object satisfying `P`: every morphism to `X` from an object
satisfying `P` factors uniquely through it. -/
theorem rightAdjointObjIsDefined_ι_iff :
    P.ι.rightAdjointObjIsDefined X ↔ ∃ (Y : C) (f : Y ⟶ X), P Y ∧ P.isColocal f := by
  rw [Functor.rightAdjointObjIsDefined_iff, Functor.IsRepresentable.iff_exists_isRepresentedBy]
  -- The represented functor sends `g : K ⟶ Y` and `f` to `g.hom ≫ f`, and `g ↦ g.hom` is bijective.
  have hcolocal (Y : P.FullSubcategory) (f : Y.obj ⟶ X) :
      (P.ι.op ⋙ yoneda.obj X).IsRepresentedBy (X := Y) f ↔ P.isColocal f := by
    rw [Functor.isRepresentedBy_iff]
    exact ⟨fun h K hK ↦ (Function.Bijective.of_comp_iff _
        (P.fullyFaithfulι.map_bijective ⟨K, hK⟩ Y)).1 h,
      fun h K ↦ (Function.Bijective.of_comp_iff _
        (P.fullyFaithfulι.map_bijective K Y)).2 (h K.obj K.property)⟩
  exact ⟨fun ⟨Y, f, h⟩ ↦ ⟨Y.obj, f, Y.property, (hcolocal Y f).1 h⟩,
    fun ⟨Y, f, hY, h⟩ ↦ ⟨⟨Y, hY⟩, f, (hcolocal ⟨Y, hY⟩ f).2 h⟩⟩

/-- A nonempty full subcategory consisting entirely of terminal objects is reflective.
In particular this applies to a trivial right orthogonal, regardless of whether the
original subcategory admits decomposition triangles. -/
theorem isRightAdjoint_ι_of_isTerminal [P.Nonempty]
    (h : ∀ Y, P Y → IsTerminal Y) : P.ι.IsRightAdjoint := by
  rw [Functor.isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top, eq_top_iff]
  obtain ⟨Z, hZ⟩ := P.exists_prop_of_nonempty
  intro X _
  refine (P.leftAdjointObjIsDefined_ι_iff).2 ⟨Z, (h Z hZ).from X, hZ, fun Y hY ↦ ?_⟩
  let : ∀ W : C, Unique (W ⟶ Y) := isTerminalEquivUnique _ Y (h Y hY)
  exact Unique.bijective

end Partial

section Inf

variable {C : Type*} [Category* C] (P Q : ObjectProperty C) [Reflective P.ι] [Reflective Q.ι]
  (h : ∀ X, P X → P (Q.ι.obj ((reflector Q.ι).obj X)))

/-- If the reflection onto `Q` sends objects satisfying `P` to objects satisfying `P`, this is the
reflection onto `P ⊓ Q`: the reflection onto `Q` of the reflection onto `P`
(`CategoryTheory.ObjectProperty.infReflector_obj_obj`). It is left adjoint to the inclusion of
`P ⊓ Q` (`CategoryTheory.ObjectProperty.infReflectorAdjunction`). -/
@[expose] noncomputable def infReflector : C ⥤ (P ⊓ Q).FullSubcategory :=
  Adjunction.leftAdjointOfEquiv (G := (P ⊓ Q).ι)
    (F_obj := fun X ↦ ⟨Q.ι.obj ((reflector Q.ι).obj (P.ι.obj ((reflector P.ι).obj X))),
      h _ ((reflector P.ι).obj X).property, ((reflector Q.ι).obj _).property⟩)
    -- A map from the composite reflection to `N` corresponds to a map from the reflection onto
    -- `P`, and then to a map from `X`, by the universal properties of both reflections.
    (fun X N ↦ (fullyFaithfulι _).homEquiv.trans
      ((unitCompPartialBijective _ (Q.ι.obj_mem_essImage ⟨N.obj, N.property.2⟩)).symm.trans
        (unitCompPartialBijective X (P.ι.obj_mem_essImage ⟨N.obj, N.property.1⟩)).symm))
    (fun X N N' g f ↦ by
      simp only [Equiv.trans_apply]
      rw [unitCompPartialBijective_symm_apply, unitCompPartialBijective_symm_apply,
        unitCompPartialBijective_symm_apply, unitCompPartialBijective_symm_apply]
      simp only [Functor.FullyFaithful.homEquiv_apply, ι_map, FullSubcategory.comp_hom,
        Category.assoc])

/-- The reflection of `X` onto `P ⊓ Q` is the reflection onto `Q` of the reflection of `X` onto
`P`. -/
@[simp]
theorem infReflector_obj_obj (X : C) :
    ((infReflector P Q h).obj X).obj =
      Q.ι.obj ((reflector Q.ι).obj (P.ι.obj ((reflector P.ι).obj X))) :=
  rfl

/-- The reflection onto `P ⊓ Q` is left adjoint to the
inclusion of `P ⊓ Q`. -/
noncomputable def infReflectorAdjunction : infReflector P Q h ⊣ (P ⊓ Q).ι :=
  Adjunction.adjunctionOfEquivLeft _ _

/-- The unit of the reflection onto `P ⊓ Q` is the unit of the reflection onto `P` followed by the
unit of the reflection onto `Q`. -/
theorem infReflectorAdjunction_unit_app (X : C) :
    (infReflectorAdjunction P Q h).unit.app X = (reflectorAdjunction P.ι).unit.app X ≫
      (reflectorAdjunction Q.ι).unit.app (P.ι.obj ((reflector P.ι).obj X)) := by
  -- The unit is the image of the identity under the defining bijection of `infReflector`.
  simp only [infReflectorAdjunction, infReflector, Adjunction.adjunctionOfEquivLeft,
    Adjunction.mkOfHomEquiv_unit_app, Equiv.trans_apply]
  rw [unitCompPartialBijective_symm_apply, unitCompPartialBijective_symm_apply]
  simp only [Functor.FullyFaithful.homEquiv_apply, ι_map, FullSubcategory.id_hom]
  -- The trailing identity is stated on the object of `infReflector`, which is only
  -- definitionally the target of the second unit, so `Category.comp_id` cannot be rewritten.
  exact congrArg _ (Category.comp_id _)

include h in
/-- **Reflections onto an intersection.** If the reflection onto `Q` sends objects satisfying `P`
to objects satisfying `P`, then the inclusion of `P ⊓ Q` is a right adjoint. The reflection of `X`
onto `P ⊓ Q` is the reflection onto `Q` of the reflection of `X` onto `P`
(`CategoryTheory.ObjectProperty.infReflector`). -/
theorem isRightAdjoint_ι_inf : (P ⊓ Q).ι.IsRightAdjoint :=
  ⟨_, ⟨infReflectorAdjunction P Q h⟩⟩

include h in
/-- If the reflection onto `Q` sends objects satisfying `P` to objects satisfying `P`, then the
reflection onto `P` of the unit `X ⟶ ι(L X)` of the reflection onto `Q` is `Q`-local: every morphism
from the reflection of `X` onto `P` to an object satisfying `Q` factors uniquely through it. -/
theorem isLocal_reflector_map_unit_app (X : C) :
    Q.isLocal (P.ι.map ((reflector P.ι).map ((reflectorAdjunction Q.ι).unit.app X))) := by
  -- Both reflections preserve locality for the objects satisfying `P` and `Q`. So the reflection of
  -- the map onto `Q` is a local map between such objects, hence an isomorphism.
  have hPQ (Y : C) : (P ⊓ Q) (Q.ι.obj ((reflector Q.ι).obj (P.ι.obj ((reflector P.ι).obj Y)))) :=
    ⟨h _ ((reflector P.ι).obj Y).property, ((reflector Q.ι).obj _).property⟩
  exact (isLocal_iff_isIso_comp_ι_map (reflectorAdjunction Q.ι) _).2 <|
    ((P ⊓ Q).isLocal_iff_isIso _ (hPQ _) (hPQ _)).1 <|
      isLocal_ι_map_leftAdjoint_map (reflectorAdjunction Q.ι) inf_le_right <|
        isLocal_ι_map_leftAdjoint_map (reflectorAdjunction P.ι) inf_le_left
          fun _ hZ ↦ bijective_unit_app_comp _ X hZ.2

end Inf

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Adjunction

section Restrict

variable {C D : Type*} [Category* C] [Category* D] {P : ObjectProperty C} {Q : ObjectProperty D}
  {F : C ⥤ D} {G : D ⥤ C} {L : C ⥤ P.FullSubcategory} {L' : D ⥤ Q.FullSubcategory}
  (adj : F ⊣ G) (adjP : L ⊣ P.ι) (adjQ : L' ⊣ Q.ι) (h : ∀ Y, Q Y → P (G.obj Y))

/-- **Adjunctions between reflective subcategories.** Let `F ⊣ G` be an adjunction such that `G`
sends objects satisfying `Q` to objects satisfying `P`, and let `L'` be a reflection onto `Q`. Then
`F` followed by `L'`, on the objects satisfying `P`, is left adjoint to the restriction of `G`. -/
noncomputable def restrictReflective :
    P.ι ⋙ F ⋙ L' ⊣ P.lift (Q.ι ⋙ G) fun Y ↦ h Y.obj Y.property :=
  (adj.comp adjQ).restrictFullyFaithful P.fullyFaithfulι (Functor.FullyFaithful.id _)
    (Functor.rightUnitor _).symm (Iso.refl _)

/-- The unit of `restrictReflective` is the unit of `F ⊣ G` followed by the image under `G` of the
unit of the reflection onto `Q`. -/
@[simp]
theorem restrictReflective_unit_app_hom (X : P.FullSubcategory) :
    ((adj.restrictReflective adjQ h).unit.app X).hom =
      adj.unit.app X.obj ≫ G.map (adjQ.unit.app (F.obj X.obj)) := by
  simpa [restrictReflective] using (adj.comp adjQ).map_restrictFullyFaithful_unit_app
    P.fullyFaithfulι (Functor.FullyFaithful.id _) (L := P.ι ⋙ F ⋙ L')
    (R := P.lift (Q.ι ⋙ G) fun Y ↦ h Y.obj Y.property) (Functor.rightUnitor _).symm (Iso.refl _) X

/-- The counit of `restrictReflective` is the image under `L'` of the counit of `F ⊣ G`, followed
by the counit of the reflection onto `Q`. -/
@[simp]
theorem restrictReflective_counit_app (Y : Q.FullSubcategory) :
    (adj.restrictReflective adjQ h).counit.app Y =
      L'.map (adj.counit.app Y.obj) ≫ adjQ.counit.app Y := by
  simpa [restrictReflective] using (adj.comp adjQ).map_restrictFullyFaithful_counit_app
    P.fullyFaithfulι (Functor.FullyFaithful.id _) (L := P.ι ⋙ F ⋙ L')
    (R := P.lift (Q.ι ⋙ G) fun Y ↦ h Y.obj Y.property) (Functor.rightUnitor _).symm (Iso.refl _) Y

/-- Let `F ⊣ G` be an adjunction such that `G` sends objects satisfying `Q` to objects satisfying
`P`. Then `F` followed by the reflection `L'` onto `Q` takes the same value on `X` and on the
reflection of `X` onto `P`, naturally in `X`. -/
noncomputable def reflectorCompIso : F ⋙ L' ≅ L ⋙ P.ι ⋙ F ⋙ L' :=
  -- `F ⋙ L'` is left adjoint to a functor that factors through the objects satisfying `P`.
  haveI (X : C) : IsIso (L'.map (F.map (adjP.unit.app X))) :=
    adjP.isIso_map_unit_of_isLeftAdjoint_comp
      ((adj.comp adjQ).ofNatIsoRight (P.liftCompιIso (Q.ι ⋙ G) fun Y ↦ h Y.obj Y.property).symm)
  NatIso.ofComponents (fun X ↦ asIso (L'.map (F.map (adjP.unit.app X)))) fun f ↦ by
    simp only [Functor.comp_map, asIso_hom, ← Functor.map_comp]
    exact congrArg (fun g ↦ L'.map (F.map g)) (adjP.unit.naturality f)

/-- The comparison `reflectorCompIso` is the image of the unit of the reflection onto `P`. -/
@[simp]
theorem reflectorCompIso_hom_app (X : C) :
    (adj.reflectorCompIso adjP adjQ h).hom.app X = L'.map (F.map (adjP.unit.app X)) :=
  (rfl)

end Restrict

variable {C : Type*} [Category* C] {P : ObjectProperty C} {L : C ⥤ P.FullSubcategory} {X Y : C}

/-- **Recognizing a reflection.** A `P`-local morphism `f : X ⟶ Y` to an object `Y` satisfying `P`
identifies the reflection of `X` with `Y`: the unit is another such morphism
(`CategoryTheory.ObjectProperty.isoOfIsLocal`). -/
noncomputable def isoOfIsLocal (adj : L ⊣ P.ι) (f : X ⟶ Y) (hf : P.isLocal f) (hY : P Y) :
    P.ι.obj (L.obj X) ≅ Y :=
  ObjectProperty.isoOfIsLocal (fun _ hZ ↦ ObjectProperty.bijective_unit_app_comp adj X hZ) hf
    (L.obj X).property hY

/-- The identification of the reflection of `X` with `Y` along `f : X ⟶ Y` sends the unit to
`f`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_isoOfIsLocal_hom (adj : L ⊣ P.ι) (f : X ⟶ Y) (hf : P.isLocal f) (hY : P Y) :
    adj.unit.app X ≫ (isoOfIsLocal adj f hf hY).hom = f := by
  rw [isoOfIsLocal]
  -- Not a rewrite: the source of the unit is stated as `(𝟭 C).obj X`, which is `X` by definition.
  exact ObjectProperty.comp_isoOfIsLocal_hom _ hf _ hY

/-- The inverse of the identification of the reflection of `X` with `Y` along `f : X ⟶ Y` sends
`f` to the unit. -/
@[reassoc (attr := simp)]
theorem comp_isoOfIsLocal_inv (adj : L ⊣ P.ι) (f : X ⟶ Y) (hf : P.isLocal f) (hY : P Y) :
    f ≫ (isoOfIsLocal adj f hf hY).inv = adj.unit.app X :=
  (Iso.comp_inv_eq _).2 (unit_app_comp_isoOfIsLocal_hom adj f hf hY).symm

/-- The identification of the reflection along a local morphism is natural: a commutative square
between local morphisms `f` and `f'` to objects satisfying `P` induces one between the
identifications. -/
@[reassoc]
theorem map_comp_isoOfIsLocal_hom (adj : L ⊣ P.ι) {X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : P.isLocal f) (hY : P Y) (hf' : P.isLocal f') (hY' : P Y') {u : X ⟶ X'} {v : Y ⟶ Y'}
    (h : f ≫ v = u ≫ f') :
    P.ι.map (L.map u) ≫ (isoOfIsLocal adj f' hf' hY').hom =
      (isoOfIsLocal adj f hf hY).hom ≫ v := by
  rw [isoOfIsLocal, isoOfIsLocal]
  -- Not a rewrite: the source of the unit is stated as `(𝟭 C).obj X`, which is `X` by definition.
  exact ObjectProperty.isoOfIsLocal_hom_naturality _ hf _ hY _ hf' _ hY' (adj.unit_naturality u) h

end CategoryTheory.Adjunction
