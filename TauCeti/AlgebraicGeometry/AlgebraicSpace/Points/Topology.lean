/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Topology.Category.TopCat.ULift
public import Mathlib.Topology.Maps.OpenQuotient

/-!
# The topological space of an algebraic space

The set of points `|F| = Spaces.pointSet F` of an algebraic space carries a topology for which every
étale atlas `h_U ⟶ F` induces a quotient map `U → |F|` (Stacks, Lemma 66.4.6 (03BX) and
Definition 66.4.7 (03BY)). Here it is defined without choosing an atlas: a subset of `|F|` is open
if its inverse image under `U → |F|` is open for every morphism `h_U ⟶ F` from a scheme. An étale
atlas then induces an open quotient map, so the topology is the quotient topology of any one
atlas, and any two atlases give the same topology.

The definition makes sense for every presheaf `F` on schemes, and `|F|` is functorial in `F`. For
the functor of points of a scheme `X` it recovers the topological space of `X`.

## Main definitions

* `TauCeti.AlgebraicGeometry.Spaces.points`: the functor sending a presheaf on schemes `F` to the
  topological space `|F|`, with `Spaces.AlgSpace.points` its restriction to algebraic spaces.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.homeomorphOfScheme`: for a scheme `X`, the
  homeomorphism `X ≃ₜ |h_X|`.
* `TauCeti.AlgebraicGeometry.Spaces.pointsYonedaIso`: the homeomorphisms `X ≃ₜ |h_X|` are natural
  in `X`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.pointSet.continuous_iff`: a function on `|F|` is continuous if
  and only if its composite with `U → |F|` is continuous for every morphism `h_U ⟶ F`.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.isHomeomorph_map_of_isIso`: an isomorphism of
  presheaves induces a homeomorphism on points.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.isOpenMap_map_of_forall_pullback_snd` and
  `TauCeti.AlgebraicGeometry.Spaces.pointSet.isClosedMap_map_of_forall_pullback_snd`: being open or
  closed on points is implied by the same for the base changes to schemes.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.isOpenMap_map`: a morphism whose base changes to
  schemes are universally open, for instance étale, is open on points.
* `TauCeti.AlgebraicGeometry.Spaces.pointSet.isOpenEmbedding_map`: a representable open immersion
  is an open embedding on points.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.isOpenQuotientMap`: an étale atlas induces an open
  quotient map on points.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.topologicalSpace_eq_coinduced`: the topology of
  `|F|` is the quotient topology of any étale atlas.

## References

* [Stacks Project, Lemma 66.4.6](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Definition 66.4.7](https://stacks.math.columbia.edu/tag/03BY)
-/

public noncomputable section

open CategoryTheory Limits Opposite Topology

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

namespace pointSet

variable {F G : SchemePresheaf.{u}} {U : Scheme.{u}}

/-- The topology on the points of `F`: a set is open if its inverse image in every scheme `U` with a
morphism `h_U ⟶ F` is open. By `EtaleAtlas.topologicalSpace_eq_coinduced`, for an algebraic space
this is the quotient topology of any étale atlas (Stacks, Definition 66.4.7 (03BY)). -/
instance instTopologicalSpacePointSet (F : SchemePresheaf.{u}) : TopologicalSpace (pointSet F) :=
  ⨆ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), .coinduced (ofHom a) inferInstance

theorem isOpen_iff {W : Set (pointSet F)} :
    IsOpen W ↔ ∀ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), IsOpen (ofHom a ⁻¹' W) := by
  unfold instTopologicalSpacePointSet
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- A set of points of `F` is closed if and only if its inverse image in every scheme `U` with a
morphism `h_U ⟶ F` is closed. -/
theorem isClosed_iff {W : Set (pointSet F)} :
    IsClosed W ↔ ∀ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), IsClosed (ofHom a ⁻¹' W) := by
  simp only [← isOpen_compl_iff, isOpen_iff, Set.preimage_compl]

@[continuity, fun_prop]
theorem continuous_ofHom (a : yoneda.obj U ⟶ F) : Continuous (ofHom a) :=
  continuous_def.2 fun _ hW ↦ isOpen_iff.1 hW U a

/-- A function on `|F|` is continuous if and only if its composite with `U → |F|` is continuous for
every morphism `h_U ⟶ F` from a scheme. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : pointSet F → X} :
    Continuous f ↔ ∀ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), Continuous (f ∘ ofHom a) :=
  ⟨fun hf _ a ↦ hf.comp (continuous_ofHom a), fun hf ↦ continuous_def.2 fun _ hW ↦
    isOpen_iff.2 fun U a ↦ hW.preimage (hf U a)⟩

@[continuity, fun_prop]
theorem continuous_map (f : F ⟶ G) : Continuous (map f) :=
  continuous_iff.2 fun _ a ↦ by
    simpa only [Function.comp_def, map_ofHom] using continuous_ofHom (a ≫ f)

end pointSet

/-- The topological space of points `|F|`, as a functor on presheaves on schemes. For an algebraic
space `F` the topology is the quotient topology of any étale atlas (Stacks, Definition 66.4.7
(03BY)). -/
def points : SchemePresheaf.{u} ⥤ TopCat.{u + 1} where
  obj F := .of (pointSet F)
  map f := TopCat.ofHom ⟨pointSet.map f, pointSet.continuous_map f⟩
  map_comp f g := by
    ext p
    exact congrFun (pointSet.map_comp f g) p

namespace pointSet

variable {F G : SchemePresheaf.{u}} {U : Scheme.{u}}

/-- An isomorphism of presheaves on schemes induces a homeomorphism on points. -/
theorem isHomeomorph_map_of_isIso (f : F ⟶ G) [IsIso f] : IsHomeomorph (map f) :=
  (TopCat.isIso_iff_isHomeomorph (points.map f)).1 inferInstance

/-- The topological space of a scheme `X` is that of its functor of points (Stacks, Lemma 66.4.2
(03BV) and Lemma 66.4.6 (03BX)). -/
def homeomorphOfScheme (X : Scheme.{u}) : X ≃ₜ pointSet (yoneda.obj X) :=
  (Equiv.ofBijective _ (ofHom_id_bijective X)).toHomeomorphOfContinuousOpen
    (continuous_ofHom _) fun W hW ↦ isOpen_iff.2 fun T a ↦ by
      obtain ⟨g, rfl⟩ := yoneda.map_surjective a
      convert hW.preimage g.continuous
      ext t
      simp

@[simp]
theorem homeomorphOfScheme_apply {X : Scheme.{u}} (x : X) :
    homeomorphOfScheme X x = ofHom (𝟙 (yoneda.obj X)) x :=
  (rfl)

@[simp]
theorem homeomorphOfScheme_symm_ofHom_id {X : Scheme.{u}} (x : X) :
    (homeomorphOfScheme X).symm (ofHom (𝟙 (yoneda.obj X)) x) = x :=
  (homeomorphOfScheme X).symm_apply_apply x

theorem map_yoneda_map_homeomorphOfScheme {X Y : Scheme.{u}} (g : X ⟶ Y) (x : X) :
    map (yoneda.map g) (homeomorphOfScheme X x) = homeomorphOfScheme Y (g x) := by
  simp

theorem map_comp_homeomorphOfScheme (a : yoneda.obj U ⟶ F) :
    map a ∘ homeomorphOfScheme U = ofHom a := by
  ext u
  simp

/-- The map on points induced by a morphism of schemes `g` is `g`, up to the identifications of the
points of schemes with those of their functors of points. -/
theorem map_yoneda_map_eq {X Y : Scheme.{u}} (g : X ⟶ Y) :
    map (yoneda.map g) = homeomorphOfScheme Y ∘ g ∘ (homeomorphOfScheme X).symm := by
  ext p
  obtain ⟨x, rfl⟩ := (homeomorphOfScheme X).surjective p
  rw [map_yoneda_map_homeomorphOfScheme, Function.comp_apply, Function.comp_apply,
    Homeomorph.symm_apply_apply]

/-- A morphism of schemes is closed exactly when it is closed on the points of the functors of
points. -/
@[simp]
theorem isClosedMap_map_yoneda_map_iff {X Y : Scheme.{u}} {g : X ⟶ Y} :
    IsClosedMap (map (yoneda.map g)) ↔ IsClosedMap g := by
  rw [map_yoneda_map_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ (homeomorphOfScheme Y).isClosedMap.comp
    (h.comp (homeomorphOfScheme X).symm.isClosedMap)⟩
  convert (homeomorphOfScheme Y).symm.isClosedMap.comp
    (h.comp (homeomorphOfScheme X).isClosedMap) using 1
  ext x
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]

/-- A morphism of schemes is open exactly when it is open on the points of the functors of
points. -/
@[simp]
theorem isOpenMap_map_yoneda_map_iff {X Y : Scheme.{u}} {g : X ⟶ Y} :
    IsOpenMap (map (yoneda.map g)) ↔ IsOpenMap g := by
  rw [map_yoneda_map_eq, Homeomorph.comp_isOpenMap_iff, Homeomorph.comp_isOpenMap_iff']

/-- A morphism of schemes which is a topological quotient map induces one on the points of the
functors of points. -/
theorem isQuotientMap_map_yoneda_map {X Y : Scheme.{u}} {g : X ⟶ Y} (hg : IsQuotientMap g) :
    IsQuotientMap (map (yoneda.map g)) := by
  rw [map_yoneda_map_eq]
  exact (homeomorphOfScheme Y).isQuotientMap.comp
    (hg.comp (homeomorphOfScheme X).symm.isQuotientMap)

/-- The points of the functor of points of a scheme `X` form a compact space exactly when `X` is
quasi-compact. -/
@[simp]
theorem compactSpace_yoneda_obj_iff {X : Scheme.{u}} :
    CompactSpace (pointSet (yoneda.obj X)) ↔ CompactSpace X :=
  ⟨fun _ ↦ (homeomorphOfScheme X).symm.compactSpace, fun _ ↦ (homeomorphOfScheme X).compactSpace⟩

instance compactSpace_yoneda_obj (X : Scheme.{u}) [CompactSpace X] :
    CompactSpace (pointSet (yoneda.obj X)) :=
  compactSpace_yoneda_obj_iff.2 ‹_›

/-- A morphism `f : F ⟶ G` is closed on points if all its base changes to schemes are. -/
theorem isClosedMap_map_of_forall_pullback_snd {f : F ⟶ G}
    (h : ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ G), IsClosedMap (map (pullback.snd f t))) :
    IsClosedMap (map f) := fun W hW ↦ isClosed_iff.2 fun T t ↦ by
  -- The inverse image in `T` of the image of `W` is the image of the inverse image of `W` in
  -- `F ×_G T`.
  rw [← map_comp_homeomorphOfScheme, Set.preimage_comp,
    preimage_map_image_map (.of_hasPullback f t)]
  exact (h t _ (hW.preimage (continuous_map _))).preimage (homeomorphOfScheme T).continuous

/-- A morphism `f : F ⟶ G` is open on points if all its base changes to schemes are. -/
theorem isOpenMap_map_of_forall_pullback_snd {f : F ⟶ G}
    (h : ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ G), IsOpenMap (map (pullback.snd f t))) :
    IsOpenMap (map f) := fun W hW ↦ isOpen_iff.2 fun T t ↦ by
  -- The inverse image in `T` of the image of `W` is the image of the inverse image of `W` in
  -- `F ×_G T`.
  rw [← map_comp_homeomorphOfScheme, Set.preimage_comp,
    preimage_map_image_map (.of_hasPullback f t)]
  exact (h t _ (hW.preimage (continuous_map _))).preimage (homeomorphOfScheme T).continuous

/-- A morphism `f : F ⟶ G` representable by schemes whose base changes are universally open is open
on points. -/
theorem isOpenMap_map {f : F ⟶ G} (hf : MorphismProperty.presheaf @UniversallyOpen f) :
    IsOpenMap (map f) := isOpenMap_map_of_forall_pullback_snd fun T t ↦ by
  have := hf.property_snd t
  rw [← (hf.rep.isPullback t).isoPullback_inv_snd, map_comp]
  exact (isOpenMap_map_yoneda_map_iff.2 (hf.rep.snd t).isOpenMap).comp
    (isHomeomorph_map_of_isIso _).isOpenMap

/-- A morphism `a : h_U ⟶ F` whose base changes to schemes are universally open, for instance étale,
induces an open map `U → |F|`. -/
theorem isOpenMap_ofHom {a : yoneda.obj U ⟶ F}
    (ha : MorphismProperty.presheaf @UniversallyOpen a) : IsOpenMap (ofHom a) := by
  rw [← map_comp_homeomorphOfScheme]
  exact (isOpenMap_map ha).comp (homeomorphOfScheme U).isOpenMap

/-- A morphism `a : h_U ⟶ F` whose base changes to schemes are universally open and surjective, for
instance a smooth or étale atlas, induces an open quotient map `U → |F|`. -/
theorem isOpenQuotientMap_ofHom {a : yoneda.obj U ⟶ F}
    (ha : MorphismProperty.presheaf @UniversallyOpen a)
    (ha' : MorphismProperty.presheaf @Surjective a) : IsOpenQuotientMap (ofHom a) :=
  ⟨ofHom_surjective ha', continuous_ofHom a, isOpenMap_ofHom ha⟩

/-- A morphism representable by open immersions of schemes induces an open embedding on points. -/
theorem isOpenEmbedding_map {f : F ⟶ G} (hf : MorphismProperty.presheaf @IsOpenImmersion f) :
    IsOpenEmbedding (map f) :=
  have := hf.mono_of_le IsOpenImmersion.le_monomorphisms
  have hle : @IsOpenImmersion.{u} ≤ @UniversallyOpen := fun _ _ g hg ↦
    have : IsOpenImmersion g := hg
    inferInstance
  .of_continuous_injective_isOpenMap (continuous_map f) (map_injective f)
    (isOpenMap_map (MorphismProperty.relative_monotone hle _ hf))

end pointSet

namespace EtaleAtlas

variable {F : SchemePresheaf.{u}} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}

/-- **An étale atlas induces an open quotient map `U → |F|`** (Stacks, Lemma 66.4.4 (03H5) and
Lemma 66.4.6 (03BX)). -/
theorem isOpenQuotientMap (ha : EtaleAtlas a) : IsOpenQuotientMap (pointSet.ofHom a) :=
  have hle : @Etale.{u} ≤ @UniversallyOpen := fun _ _ g hg ↦
    have : Etale g := hg
    inferInstance
  pointSet.isOpenQuotientMap_ofHom (MorphismProperty.relative_monotone hle _ ha.etale)
    ha.surjective

/-- The topology of `|F|` is the quotient topology of any étale atlas `h_U ⟶ F`. In particular the
quotient topologies of two atlases agree. -/
theorem topologicalSpace_eq_coinduced (ha : EtaleAtlas a) :
    pointSet.instTopologicalSpacePointSet F = .coinduced (pointSet.ofHom a) inferInstance :=
  ha.isOpenQuotientMap.isQuotientMap.eq_coinduced

/-- A set of points of `F` is open exactly when its inverse image in one étale atlas is. -/
theorem isOpen_iff (ha : EtaleAtlas a) {W : Set (pointSet F)} :
    IsOpen W ↔ IsOpen (pointSet.ofHom a ⁻¹' W) :=
  ha.isOpenQuotientMap.isQuotientMap.isOpen_preimage.symm

end EtaleAtlas

/-- The points of `F`, with their topology, are those of `points.obj F`. -/
def pointsHomeomorph (F : SchemePresheaf.{u}) : points.obj F ≃ₜ pointSet F :=
  .refl _

@[simp]
theorem pointsHomeomorph_map {F G : SchemePresheaf.{u}} (f : F ⟶ G) (p : points.obj F) :
    pointsHomeomorph G (points.map f p) = pointSet.map f (pointsHomeomorph F p) :=
  (rfl)

/-- The topological space of points of an algebraic space, as a functor on algebraic spaces. -/
abbrev AlgSpace.points : AlgSpace.{u} ⥤ TopCat.{u + 1} :=
  AlgSpace.toPresheaf ⋙ Spaces.points

/-- The topological space of the functor of points of a scheme `X` is that of `X`, naturally in `X`,
after lifting the latter to `Type (u + 1)`. -/
def pointsYonedaIso : yoneda ⋙ points ≅ Scheme.forgetToTop.{u} ⋙ TopCat.uliftFunctor.{u + 1} :=
  NatIso.ofComponents (fun X ↦ TopCat.isoOfHomeo
    (((pointsHomeomorph (yoneda.obj X)).trans (pointSet.homeomorphOfScheme X).symm).trans
      (TopCat.uliftFunctorObjHomeo (Scheme.forgetToTop.obj X)))) fun {X Y} g ↦ by
    ext p
    have h : (pointSet.homeomorphOfScheme Y).symm
        (pointsHomeomorph _ (points.map (yoneda.map g) p)) =
          g ((pointSet.homeomorphOfScheme X).symm (pointsHomeomorph _ p)) := by
      rw [pointsHomeomorph_map, Homeomorph.symm_apply_eq,
        ← pointSet.map_yoneda_map_homeomorphOfScheme, Homeomorph.apply_symm_apply]
    exact (congrArg (TopCat.uliftFunctorObjHomeo (Scheme.forgetToTop.obj Y)) h).trans
      (TopCat.uliftFunctorObjHomeo_naturality_apply (Scheme.forgetToTop.map g) _).symm

/-- On points, `pointsYonedaIso` is the inverse of `X ≃ₜ |h_X|`, up to the lift of universes. The
source and target are written in the form to which `simp` reduces those of the component. -/
@[simp]
theorem pointsYonedaIso_hom_app_apply (X : Scheme.{u}) (p : points.obj (yoneda.obj X)) :
    ConcreteCategory.hom (X := points.obj (yoneda.obj X))
      (Y := TopCat.uliftFunctor.{u + 1}.obj (Scheme.forgetToTop.obj X))
      (pointsYonedaIso.hom.app X) p = TopCat.uliftFunctorObjHomeo (Scheme.forgetToTop.obj X)
        ((pointSet.homeomorphOfScheme X).symm (pointsHomeomorph _ p)) :=
  (rfl)

/-- On points, the inverse of `pointsYonedaIso` is `X ≃ₜ |h_X|`, up to the lift of universes. The
source and target are written in the form to which `simp` reduces those of the component. -/
@[simp]
theorem pointsYonedaIso_inv_app_apply (X : Scheme.{u})
    (x : TopCat.uliftFunctor.{u + 1}.obj (Scheme.forgetToTop.obj X)) :
    ConcreteCategory.hom (X := TopCat.uliftFunctor.{u + 1}.obj (Scheme.forgetToTop.obj X))
      (Y := points.obj (yoneda.obj X)) (pointsYonedaIso.inv.app X) x =
        (pointsHomeomorph (yoneda.obj X)).symm (pointSet.homeomorphOfScheme X
          ((TopCat.uliftFunctorObjHomeo (Scheme.forgetToTop.obj X)).symm x)) :=
  (rfl)

end TauCeti.AlgebraicGeometry.Spaces
