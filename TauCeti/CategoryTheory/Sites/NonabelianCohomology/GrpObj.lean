/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Sites.Canonical
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.CategoryTheory.Sites.Canonical
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Map
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Cocycle
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Torsors under a group object of a site

Let `(C, J)` be a site, where `C` is cartesian monoidal, and let `G` be a group object of `C`, for
instance a group scheme over a base scheme `S` in `Over S` with the fppf topology. If `J` is
subcanonical, the functor of points `T ↦ (T ⟶ G)` is a sheaf of groups on `C`, the sheaf of points
`h_G`. This file compares the torsors of `C` itself with the torsors under `h_G` in the sense of
`CategoryTheory.Sheaf.Torsor`. The topology is assumed subcanonical wherever `h_G` occurs.

An object `X` of `C` with an action of `G` is a `G`-torsor for `J`, `J.IsTorsor G X`, when the
morphism `(g, x) ↦ (g • x, x)` from `G ⊗ X` to `X ⊗ X` is an isomorphism and `X` has sections
locally for `J`. Its functor of points is then a torsor under `h_G`, `IsTorsor.toTorsor`, and this
assignment is fully faithful: morphisms of torsors of sheaves are exactly the equivariant
morphisms in `C`. Consequently the classes in `NonabelianH1 h_G` detect isomorphism of torsors of
`C`, the class of `X` is the base point exactly when `X` has a global section, and an equivariant
morphism of torsors is an isomorphism in `C`. The `G`-torsors of `C` form a full subcategory of
the `G`-module objects, and the functor of points `toTorsorFunctor` from it is fully faithful.
Conversely, a torsor `P` under `h_G` whose underlying sheaf is represented by an object `X` comes
from a `G`-torsor structure on `X`: the action of `G` on `X` corresponds by the Yoneda lemma to the
action on `P`, and `P` is isomorphic to the torsor of points of `X`. So the essential image of the
functor of points consists of the torsors whose underlying sheaf is representable.

The sheaf of points `uliftYonedaGrp` is taken with values in groups of a universe `max v w` for an
arbitrary `w`, so that its torsors can be sheafified in a large site such as the big fppf site of a
scheme; this is what the functoriality `NonabelianH1.map` along homomorphisms requires. The sheaf
of points `yonedaAddGrpObjToGrp` of an additive group object, written multiplicatively, is not
lifted: it takes values in `GrpCat.{v}`, and is meant for quotient and classifying stacks of
additive group objects.

## Main declarations

* `CategoryTheory.GrothendieckTopology.uliftYonedaGrp`: the functor sending a group object to its
  sheaf of points, whose underlying sheaf of sets is represented by the group object
  (`uliftYonedaGrpObjRepresentableBy`). Its sections over `U`, and those of its restriction to
  the slice over `T` (`uliftYonedaGrpOverObjEquiv`), are the morphisms `U ⟶ G`.
* `CategoryTheory.GrothendieckTopology.uliftYonedaGrpObjIsoYonedaGrp`: the isomorphism from the
  underlying presheaf of groups of the lifted sheaf of points to the presheaf of points without
  the universe lift.
* `CategoryTheory.GrothendieckTopology.yonedaAddGrpObjToGrp`: the sheaf of groups of points of an
  additive group object, written multiplicatively and valued in `GrpCat.{v}` without a universe
  lift, with sections the morphisms into it (`yonedaAddGrpObjToGrpObjEquiv`).
* `CategoryTheory.GrothendieckTopology.uliftYonedaGrpMap`: a continuous monoidal functor `F` maps
  the sheaf of points of `G` to the direct image of the sheaf of points of `F G`.
* `CategoryTheory.GrothendieckTopology.isMulCommutative_uliftYonedaGrp_obj_obj`: the sheaf of
  points of a commutative group object has commutative groups of sections.
* `CategoryTheory.GrothendieckTopology.uliftYonedaMulActionSheaf`: the sheaf of points of an
  object with an action of `G`, with the action of the sheaf of points of `G`, represented by the
  object (`uliftYonedaMulActionSheafRepresentableBy`).
* `CategoryTheory.GrothendieckTopology.IsTorsor`: a torsor of `C` under a group object.
* `CategoryTheory.GrothendieckTopology.IsTorsor.of_tensorHom_comp_smul`: transport of torsors along
  compatible isomorphisms of the group object and of the torsor. In particular a torsor under `G` is
  one under every group object isomorphic to `G` (`IsTorsor.exists_modObj_of_iso`).
* `CategoryTheory.GrothendieckTopology.IsTorsor.ofArrows_hom_mem`: the structure morphism of a
  torsor over `S` is a covering.
* `CategoryTheory.GrothendieckTopology.IsTorsor.toTorsor`: its functor of points, a torsor under
  the sheaf of points.
* `CategoryTheory.GrothendieckTopology.IsTorsor.toTorsorSectionEquiv`: its sections are the
  morphisms into the torsor, and `IsTorsor.toTorsorMulActionSheafSectionEquiv` identifies them
  equivariantly with the sections of `uliftYonedaMulActionSheaf`.
* `CategoryTheory.GrothendieckTopology.IsTorsor.toTorsorMulActionSheafHomEquiv`: the equivariant
  morphisms from a torsor of points to the sheaf of points of an object with an action of `G` are
  the equivariant morphisms in `C`.
* `CategoryTheory.GrothendieckTopology.IsTorsor.toTorsorHomEquiv`: morphisms of these sheaf
  torsors are the equivariant morphisms.
* `CategoryTheory.GrothendieckTopology.IsTorsor.isIso_of_isModHom`: equivariant morphisms of
  torsors are isomorphisms.
* `CategoryTheory.GrothendieckTopology.IsTorsor.mk_toTorsor_eq_one_iff`: a torsor is trivial if
  and only if it has a global section.
* `CategoryTheory.GrothendieckTopology.IsTorsor.mk_toTorsor_eq_mk_toTorsor_iff`: two torsors have
  the same class if and only if there is an equivariant morphism between them.
* `CategoryTheory.GrothendieckTopology.IsTorsor.oneCocycle`: the cocycle of a family of points
  `x i : U i ⟶ X` of a torsor `X`. By `IsTorsor.oneCocycle_def` it is the cocycle of the
  corresponding sections of the sheaf torsor. The identity of `X` is its tautological point, and
  the cocycles of all points are pullbacks of that of the tautological point
  (`IsTorsor.oneCocycle_ev_eq_oneCocycle_id_ev`).
* `CategoryTheory.Grp.tautologicalCocycle`: the cocycle of the identity point of a pseudo-torsor,
  with values in the presheaf of points without the universe lift. It needs no topology. A global
  point makes the trivial cocycle cohomologous to it
  (`CategoryTheory.Grp.oneCohomologyRelation_one_tautologicalCocycle`). For a torsor on a
  subcanonical site it is the image of the cocycle of the point `𝟙 X`
  (`IsTorsor.tautologicalCocycle_eq_map_oneCocycle`).
* `CategoryTheory.GrothendieckTopology.IsTorsor.map_mk_toTorsor_eq_mk_toTorsor_iff`: the map on
  torsor classes induced by a homomorphism `φ` of group objects, computed by `φ`-equivariant
  morphisms.
* `CategoryTheory.GrothendieckTopology.isTorsor_self`: a group object is a torsor under itself,
  with the trivial class (`mk_toTorsor_isTorsor_self`); a torsor is equivariantly isomorphic to it
  if and only if it has a global section (`IsTorsor.exists_iso_isModHom_iff`).
* `CategoryTheory.GrothendieckTopology.subsingleton_nonabelianH1_of_isTerminal`: the trivial group
  object has a single torsor class.
* `CategoryTheory.GrothendieckTopology.toTorsorFunctor`: the functor of points from the category
  of `G`-torsors of `C` to the category of torsors under the sheaf of points, fully faithful by
  `fullyFaithfulToTorsorFunctor`.
* `CategoryTheory.Sheaf.Torsor.modObjOfRepresentableBy`, `Sheaf.Torsor.isTorsor_of_representableBy`
  and `Sheaf.Torsor.toTorsorIsoOfRepresentableBy`: an object representing a torsor under the sheaf
  of points is a `G`-torsor whose torsor of points is the given torsor.
* `CategoryTheory.Sheaf.Torsor.toTorsorFunctor_essImage_iff`: a torsor under the sheaf of points
  lies in the essential image of the functor of points if and only if its underlying sheaf is
  representable.

## References

* [The Stacks project, Section 21.4 (03AG)](https://stacks.math.columbia.edu/tag/03AG).
* [The Stacks project, Definition 78.9.3 (04TY)](https://stacks.math.columbia.edu/tag/04TY).
* B. Poonen, *Rational points on varieties*, Section 5.12 and Section 6.5.
-/

public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe t w v v' u u'

namespace CategoryTheory.Grp

open TauCeti.ModObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (G : Grp C) (X : C)
  [ModObj G.X X] [IsIso (ModObj.leftSMul G.X X)]

/-- The cocycle of the tautological point `𝟙 X` of a pseudo-torsor `X` under a group object `G`,
with values in the presheaf of points `yonedaGrp.obj G`. Its value on `a b : T ⟶ X` is the point of
`G` taking `b` to `a` (`CategoryTheory.Grp.tautologicalCocycle_ev_smul`,
`CategoryTheory.Grp.eq_tautologicalCocycle_ev_iff`). For a torsor on a subcanonical site it is the
image of the cocycle `IsTorsor.oneCocycle` of the point `𝟙 X`
(`CategoryTheory.GrothendieckTopology.IsTorsor.tautologicalCocycle_eq_map_oneCocycle`). -/
noncomputable def tautologicalCocycle :
    PresheafOfGroups.OneCocycle (yonedaGrp.obj G) fun _ : Unit ↦ X where
  -- In `yonedaGrp.obj G`, restriction along `φ` is composition with `φ` and multiplication is that
  -- of `T ⟶ G.X`, both by definition.
  ev _ _ _ a b := lift b a ≫ diff G.X X
  ev_precomp _ _ _ _ φ a b := comp_lift_assoc φ b a (diff G.X X)
  ev_trans _ _ _ _ a b c := lift_diff_mul_lift_diff G.X c b a

variable {X}

/-- The tautological cocycle is given by the difference morphism `TauCeti.ModObj.diff` of the
pseudo-torsor `X`. -/
lemma tautologicalCocycle_ev {T : C} (a b : T ⟶ X) :
    (tautologicalCocycle G X).ev () () a b = lift b a ≫ diff G.X X :=
  (rfl)

/-- A point `g : T ⟶ G` is the value of the tautological cocycle on `a b : T ⟶ X` if and only if it
takes `b` to `a`. -/
lemma eq_tautologicalCocycle_ev_iff {T : C} {a b : T ⟶ X} {g : T ⟶ G.X} :
    g = (tautologicalCocycle G X).ev () () a b ↔ g • b = a := by
  rw [tautologicalCocycle_ev, eq_lift_diff_iff]

/-- The value of the tautological cocycle on `a b : T ⟶ X` takes `b` to `a`. -/
-- The type `T ⟶ G.X` of the acting point is given explicitly, since the action on `T ⟶ X` is not
-- found for the type `(yonedaGrp.obj G).obj (op T)` of the values of the cocycle.
@[simp]
lemma tautologicalCocycle_ev_smul {T : C} (a b : T ⟶ X) :
    HSMul.hSMul (α := T ⟶ G.X) ((tautologicalCocycle G X).ev () () a b) b = a :=
  (eq_tautologicalCocycle_ev_iff G).1 rfl

/-- A global point `x` of a pseudo-torsor makes the trivial cocycle cohomologous to the tautological
cocycle, through the difference `TauCeti.ModObj.diff` between `x` and the tautological
point. -/
lemma oneCohomologyRelation_one_tautologicalCocycle (x : 𝟙_ C ⟶ X) :
    PresheafOfGroups.OneCohomologyRelation
      (1 : PresheafOfGroups.OneCocycle (yonedaGrp.obj G) fun _ : Unit ↦ X).toOneCochain
      (tautologicalCocycle G X).toOneCochain
      fun _ ↦ lift (toUnit X ≫ x) (𝟙 X) ≫ diff G.X X :=
  fun _ _ T a b ↦ by
    -- The trivial cocycle has value `1`, and restriction in `yonedaGrp.obj G` along `a` is
    -- composition with `a`, both by definition.
    let d := lift (toUnit X ≫ x) (𝟙 X) ≫ diff G.X X
    -- The value on `a` and `b` is the difference from `b` to `a` (`tautologicalCocycle_ev`).
    change (a ≫ d) * 1 = (lift b a ≫ diff G.X X) * (b ≫ d)
    simp only [d, mul_one, comp_lift_assoc, comp_toUnit_assoc, Category.comp_id]
    exact (lift_diff_mul_lift_diff G.X (toUnit T ≫ x) b a).symm

end CategoryTheory.Grp

namespace CategoryTheory

namespace GrothendieckTopology

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (J : GrothendieckTopology C) [J.Subcanonical]

/-- The presheaf of groups of points of a group object of a subcanonical site is a sheaf: its
underlying presheaf of sets is representable. -/
theorem isSheaf_yonedaGrp_obj_comp_uliftFunctor (G : Grp C) :
    Presheaf.IsSheaf J (yonedaGrp.obj G ⋙ GrpCat.uliftFunctor.{w, v}) :=
  Presheaf.isSheaf_of_isSheaf_comp J _ (forget GrpCat.{max v w})
    (J.uliftYoneda.{w}.obj G.X).property

/-- The sheaf of points of a group object `G` of a subcanonical site: the sheaf of groups
`T ↦ (T ⟶ G)`, lifted to the universe `max v w`.

Use `uliftYonedaGrpObjEquiv` to identify its sections with morphisms into `G`. -/
noncomputable def uliftYonedaGrp : Grp C ⥤ Sheaf J GrpCat.{max v w} :=
  ObjectProperty.lift _
    (yonedaGrp ⋙ (Functor.whiskeringRight _ _ _).obj GrpCat.uliftFunctor.{w, v})
    (isSheaf_yonedaGrp_obj_comp_uliftFunctor J)

variable {J}

/-- The group of sections of the sheaf of points of `G` over `T` is the group of morphisms
`T ⟶ G`. -/
noncomputable def uliftYonedaGrpObjEquiv (G : Grp C) (T : Cᵒᵖ) :
    (J.uliftYonedaGrp.{w}.obj G).obj.obj T ≃* (unop T ⟶ G.X) :=
  MulEquiv.ulift

/-- The groups of sections of the sheaf of points of a commutative group object are commutative. -/
instance isMulCommutative_uliftYonedaGrp_obj_obj [BraidedCategory C] (G : Grp C)
    [IsCommMonObj G.X] (T : Cᵒᵖ) : IsMulCommutative ((J.uliftYonedaGrp.{w}.obj G).obj.obj T) :=
  ⟨⟨fun a b ↦ (uliftYonedaGrpObjEquiv G T).injective (by
    rw [map_mul, map_mul]
    exact mul_comm _ _)⟩⟩

/-- Restriction of sections of the sheaf of points is precomposition. -/
@[simp]
lemma uliftYonedaGrpObjEquiv_map (G : Grp C) {T T' : Cᵒᵖ} (f : T ⟶ T')
    (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj T) :
    uliftYonedaGrpObjEquiv G T' ((J.uliftYonedaGrp.{w}.obj G).obj.map f g) =
      f.unop ≫ uliftYonedaGrpObjEquiv G T g :=
  (rfl)

/-- A homomorphism of group objects acts on sections of the sheaves of points by
postcomposition. -/
@[simp]
lemma uliftYonedaGrpObjEquiv_map_hom_app {G H : Grp C} (φ : G ⟶ H) (T : Cᵒᵖ)
    (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj T) :
    uliftYonedaGrpObjEquiv H T ((J.uliftYonedaGrp.{w}.map φ).hom.app T g) =
      uliftYonedaGrpObjEquiv G T g ≫ φ.hom.hom :=
  (rfl)

variable (J) in
/-- For the sheaf of points of a group object `G`, taken in the universe of the morphisms of `C`,
the underlying presheaf of groups is isomorphic to `yonedaGrp.obj G`. On sections the isomorphism is
`uliftYonedaGrpObjEquiv`. This is `uliftYonedaIsoYoneda` for group objects. -/
noncomputable def uliftYonedaGrpObjIsoYonedaGrp (G : Grp C) :
    (J.uliftYonedaGrp.{v}.obj G).obj ≅ yonedaGrp.obj G :=
  NatIso.ofComponents (fun T ↦ (uliftYonedaGrpObjEquiv (J := J) G T).toGrpIso) fun f ↦ by
    ext g
    -- The components are `uliftYonedaGrpObjEquiv`, and restriction in `yonedaGrp.obj G` is
    -- precomposition, both by definition.
    exact uliftYonedaGrpObjEquiv_map G f g

variable (J) in
/-- The comparison sends a lifted point of `G` to the corresponding morphism to `G.X`. -/
@[simp]
lemma uliftYonedaGrpObjIsoYonedaGrp_hom_app_apply (G : Grp C) (T : Cᵒᵖ)
    (g : (J.uliftYonedaGrp.{v}.obj G).obj.obj T) :
    (J.uliftYonedaGrpObjIsoYonedaGrp G).hom.app T g = uliftYonedaGrpObjEquiv G T g :=
  (rfl)

variable (J) in
/-- On sections the inverse comparison lifts a morphism to `G.X` to a point of the sheaf. -/
@[simp]
lemma uliftYonedaGrpObjIsoYonedaGrp_inv_app_apply (G : Grp C) (T : Cᵒᵖ)
    (g : (yonedaGrp.obj G).obj T) :
    (J.uliftYonedaGrpObjIsoYonedaGrp G).inv.app T g = (uliftYonedaGrpObjEquiv G T).symm g :=
  (rfl)

variable (J) in
/-- The isomorphism `uliftYonedaGrpObjIsoYonedaGrp` is natural in the group object. -/
@[reassoc (attr := simp)]
lemma uliftYonedaGrpObjIsoYonedaGrp_hom_naturality {G H : Grp C} (φ : G ⟶ H) :
    (J.uliftYonedaGrp.{v}.map φ).hom ≫ (J.uliftYonedaGrpObjIsoYonedaGrp H).hom =
      (J.uliftYonedaGrpObjIsoYonedaGrp G).hom ≫ yonedaGrp.map φ := by
  ext T g
  -- The components are `uliftYonedaGrpObjEquiv` (`uliftYonedaGrpObjIsoYonedaGrp_hom_app_apply`),
  -- and `yonedaGrp.map φ` is composition with `φ`, both by definition.
  exact uliftYonedaGrpObjEquiv_map_hom_app φ T g

section Functor

open scoped CategoryTheory.Obj

variable {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D] (K : GrothendieckTopology D)
  [K.Subcanonical] (F : C ⥤ D) [F.Monoidal] [F.IsContinuous J K]

variable (J) in
/-- A monoidal functor `F` that is continuous for subcanonical topologies `J` and `K` sends the
points of a group object `G` to points of `F G`. This is the resulting homomorphism of sheaves of
groups `h_G ⟶ F_* h_{F G}`, given on sections by `x ↦ F.map x`. The morphisms of the two sites may
lie in different universes `v` and `v'`, so both sheaves of points are lifted to `max w v v'`. -/
noncomputable def uliftYonedaGrpMap (G : Grp C) :
    J.uliftYonedaGrp.{max w v'}.obj G ⟶
      (F.sheafPushforwardContinuous GrpCat.{max w v v'} J K).obj
        (K.uliftYonedaGrp.{max w v}.obj (F.mapGrp.obj G)) :=
  ObjectProperty.homMk
    -- By definition of `Functor.mapGrp`, the group object `(F.mapGrp.obj G).X` is `F.obj G.X` with
    -- the group structure used by `F.homMonoidHom`, so the two homomorphisms compose.
    { app T := GrpCat.ofHom (((uliftYonedaGrpObjEquiv (J := K) (F.mapGrp.obj G)
          (op (F.obj T.unop))).symm.toMonoidHom.comp F.homMonoidHom).comp
        (uliftYonedaGrpObjEquiv G T).toMonoidHom)
      -- Restriction is precomposition with `f.unop` in `h_G` and with `F.map f.unop` in
      -- `F_* h_{F G}`, both by definition.
      naturality T T' f := GrpCat.hom_ext (MonoidHom.ext fun x ↦
        (uliftYonedaGrpObjEquiv (J := K) (F.mapGrp.obj G) (op (F.obj T'.unop))).injective
          (F.map_comp f.unop (uliftYonedaGrpObjEquiv G T x))) }

variable (J) in
/-- On sections, `uliftYonedaGrpMap` is the action of `F` on morphisms. -/
@[simp]
lemma uliftYonedaGrpObjEquiv_uliftYonedaGrpMap_hom_app (G : Grp C) (T : Cᵒᵖ)
    (x : (J.uliftYonedaGrp.{max w v'}.obj G).obj.obj T) :
    uliftYonedaGrpObjEquiv (J := K) (F.mapGrp.obj G) (op (F.obj T.unop))
      ((uliftYonedaGrpMap.{w} J K F G).hom.app T x) = F.map (uliftYonedaGrpObjEquiv G T x) :=
  (rfl)

variable (J) in
/-- The homomorphisms `uliftYonedaGrpMap` are natural in the group object. -/
@[reassoc (attr := simp)]
lemma uliftYonedaGrpMap_naturality {G H : Grp C} (φ : G ⟶ H) :
    J.uliftYonedaGrp.{max w v'}.map φ ≫ uliftYonedaGrpMap.{w} J K F H =
      uliftYonedaGrpMap.{w} J K F G ≫ (F.sheafPushforwardContinuous GrpCat.{max w v v'} J K).map
        (K.uliftYonedaGrp.{max w v}.map (F.mapGrp.map φ)) := by
  ext T x
  -- By definition, the left side sends `x` to `F.map (x ≫ φ)` and the right side sends it to
  -- `F.map x ≫ F.map φ`: see `uliftYonedaGrpObjEquiv_map_hom_app` and
  -- `uliftYonedaGrpObjEquiv_uliftYonedaGrpMap_hom_app`. Rewriting with these lemmas fails, since
  -- the sections of the direct image over `T` agree with those over `F.obj T.unop` only by
  -- unfolding.
  exact (uliftYonedaGrpObjEquiv (J := K) (F.mapGrp.obj H) (op (F.obj T.unop))).injective
    (F.map_comp (uliftYonedaGrpObjEquiv G T x) φ.hom.hom)

end Functor

/-- The group of sections over `U` of the restriction `(J.uliftYonedaGrp.obj G).over T` of the
sheaf of points of `G` to the slice over `T` is the group of morphisms `U.left ⟶ G`. -/
noncomputable def uliftYonedaGrpOverObjEquiv (G : Grp C) {T : C} (U : (Over T)ᵒᵖ) :
    ((J.uliftYonedaGrp.{w}.obj G).over T).obj.obj U ≃* (U.unop.left ⟶ G.X) :=
  uliftYonedaGrpObjEquiv (J := J) G (op U.unop.left)

/-- Restriction of sections of the sheaf of points of `G` on the slice over `T` is
precomposition. It is a pre-simp lemma (`↓`): otherwise `simp` first rewrites the restriction
in the slice into a restriction in `C` (`Functor.sheafPushforwardContinuous_obj_obj_map`), and the
result no longer matches this lemma. -/
@[simp↓]
lemma uliftYonedaGrpOverObjEquiv_map (G : Grp C) {T : C} {U U' : (Over T)ᵒᵖ} (f : U ⟶ U')
    (g : ((J.uliftYonedaGrp.{w}.obj G).over T).obj.obj U) :
    uliftYonedaGrpOverObjEquiv G U' (((J.uliftYonedaGrp.{w}.obj G).over T).obj.map f g) =
      f.unop.left ≫ uliftYonedaGrpOverObjEquiv G U g :=
  (rfl)

/-- The underlying presheaf of sets of the sheaf of points of `G` is represented by `G`. -/
noncomputable def uliftYonedaGrpObjRepresentableBy (G : Grp C) :
    ((J.uliftYonedaGrp.{w}.obj G).obj ⋙ forget GrpCat).RepresentableBy G.X where
  homEquiv {T} := (uliftYonedaGrpObjEquiv (J := J) G (op T)).symm.toEquiv
  homEquiv_comp _ _ := (rfl)

/-- The representation `uliftYonedaGrpObjRepresentableBy` sends a morphism `T ⟶ G` to the
corresponding section of the sheaf of points. -/
lemma uliftYonedaGrpObjRepresentableBy_homEquiv (G : Grp C) {T : C} (g : T ⟶ G.X) :
    (uliftYonedaGrpObjRepresentableBy.{w} (J := J) G).homEquiv g =
      (uliftYonedaGrpObjEquiv.{w} (J := J) G (op T)).symm g :=
  (rfl)

section AddGrpObj

open scoped AddMonObj

variable (J) in
/-- The sheaf of groups of points `T ↦ Multiplicative (T ⟶ E)` of an additive group object `E` of
a subcanonical site: the presheaf of additive groups `yonedaAddGrpObj E`, written
multiplicatively. It is a sheaf since its underlying presheaf of sets is represented by `E`. Unlike
`uliftYonedaGrp`, it is not lifted to a larger universe: it takes values in `GrpCat.{v}`.

Use `yonedaAddGrpObjToGrpObjEquiv` to identify its sections with morphisms into `E`. -/
def yonedaAddGrpObjToGrp (E : C) [AddGrpObj E] : Sheaf J GrpCat.{v} where
  obj := yonedaAddGrpObj E ⋙ AddGrpCat.toGrp
  property := Presheaf.isSheaf_of_isSheaf_comp J _ (forget GrpCat.{v})
    ((isSheaf_iff_isSheaf_of_type J _).2
      (Subcanonical.isSheaf_of_isRepresentable (_root_.CategoryTheory.yoneda.obj E)))

variable (J) in
/-- The underlying presheaf of groups of the sheaf of points of an additive group object `E` is the
presheaf of additive groups `yonedaAddGrpObj E`, written multiplicatively. -/
lemma yonedaAddGrpObjToGrp_obj (E : C) [AddGrpObj E] :
    (J.yonedaAddGrpObjToGrp E).obj = yonedaAddGrpObj E ⋙ AddGrpCat.toGrp :=
  (rfl)

/-- The group of sections over `T` of the sheaf of points of an additive group object `E` is the
group of morphisms `T ⟶ E`, written multiplicatively. -/
def yonedaAddGrpObjToGrpObjEquiv (E : C) [AddGrpObj E] (T : Cᵒᵖ) :
    (J.yonedaAddGrpObjToGrp E).obj.obj T ≃* Multiplicative (unop T ⟶ E) :=
  MulEquiv.refl _

/-- Restriction of sections of the sheaf of points of an additive group object `E` along
`f : T ⟶ T'` is precomposition with `f.unop`. -/
@[simp]
lemma yonedaAddGrpObjToGrpObjEquiv_map (E : C) [AddGrpObj E] {T T' : Cᵒᵖ} (f : T ⟶ T')
    (g : (J.yonedaAddGrpObjToGrp E).obj.obj T) :
    yonedaAddGrpObjToGrpObjEquiv E T' ((J.yonedaAddGrpObjToGrp E).obj.map f g) =
      Multiplicative.ofAdd (f.unop ≫ Multiplicative.toAdd (yonedaAddGrpObjToGrpObjEquiv E T g)) :=
  (rfl)

/-- The section of the sheaf of points of an additive group object `E` given by `f.unop ≫ x` is the
restriction along `f : T ⟶ T'` of the section given by `x`. -/
@[simp]
lemma yonedaAddGrpObjToGrpObjEquiv_symm_map (E : C) [AddGrpObj E] {T T' : Cᵒᵖ} (f : T ⟶ T')
    (x : Multiplicative (unop T ⟶ E)) :
    (J.yonedaAddGrpObjToGrp E).obj.map f ((yonedaAddGrpObjToGrpObjEquiv E T).symm x) =
      (yonedaAddGrpObjToGrpObjEquiv E T').symm (.ofAdd (f.unop ≫ x.toAdd)) :=
  (rfl)

end AddGrpObj

variable (J) in
/-- The sheaf of points of an object `X` with an action of a group object `G`, with the action of
the sheaf of points of `G`: a point `g : T ⟶ G` acts on a point `x : T ⟶ X` by `g • x`. Its
contracted products with torsors under the sheaf of points of `G` twist `X` by these torsors.

Use `uliftYonedaMulActionSheafSectionEquiv` to identify its sections with morphisms into `X`,
`uliftYonedaMulActionSheafSectionEquiv_map` and `uliftYonedaMulActionSheafSectionEquiv_smul` for
restriction and the action, and `uliftYonedaMulActionSheafRepresentableBy` for its
representation by `X`. -/
noncomputable def uliftYonedaMulActionSheaf (G : Grp C) (X : C) [ModObj G.X X] :
    Sheaf.MulActionSheaf (J.uliftYonedaGrp.{w}.obj G) where
  sheaf := J.uliftYoneda.{w}.obj X
  mulAction T :=
    { smul g x := ULift.up (uliftYonedaGrpObjEquiv G T g • (ULift.down (α := unop T ⟶ X) x))
      one_smul x := congrArg ULift.up (one_smul _ (ULift.down (α := unop T ⟶ X) x))
      mul_smul g g' x := congrArg ULift.up (mul_smul (uliftYonedaGrpObjEquiv G T g)
        (uliftYonedaGrpObjEquiv G T g') (ULift.down (α := unop T ⟶ X) x)) }
  map_smul T _ f _ x :=
    congrArg ULift.up (ModObj.comp_smul f.unop _ (ULift.down (α := unop T ⟶ X) x))

section uliftYonedaMulActionSheaf

variable (G : Grp C) (X : C) [ModObj G.X X]

/-- The sections over `T` of the sheaf of points of `X` are the morphisms `T ⟶ X`. -/
noncomputable def uliftYonedaMulActionSheafSectionEquiv (T : Cᵒᵖ) :
    (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.obj T ≃ (unop T ⟶ X) :=
  Equiv.ulift

/-- Restriction of sections of the sheaf of points of `X` is precomposition. -/
@[simp]
lemma uliftYonedaMulActionSheafSectionEquiv_map {T T' : Cᵒᵖ} (f : T ⟶ T')
    (x : (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.obj T) :
    uliftYonedaMulActionSheafSectionEquiv G X T'
        ((J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.map f x) =
      f.unop ≫ uliftYonedaMulActionSheafSectionEquiv G X T x :=
  (rfl)

/-- A point `g : T ⟶ G` acts on a point `x : T ⟶ X` of the sheaf of points of `X` by the action
of `G` on `X`. -/
@[simp]
lemma uliftYonedaMulActionSheafSectionEquiv_smul {T : Cᵒᵖ}
    (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj T)
    (x : (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.obj T) :
    uliftYonedaMulActionSheafSectionEquiv G X T (g • x) =
      uliftYonedaGrpObjEquiv G T g • uliftYonedaMulActionSheafSectionEquiv G X T x :=
  (rfl)

/-- The underlying sheaf of sets of the sheaf of points of `X` is represented by `X`. -/
noncomputable def uliftYonedaMulActionSheafRepresentableBy :
    (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.RepresentableBy X where
  homEquiv {T} := (uliftYonedaMulActionSheafSectionEquiv G X (op T)).symm
  homEquiv_comp _ _ := (rfl)

/-- The representation `uliftYonedaMulActionSheafRepresentableBy` sends a morphism `T ⟶ X` to the
corresponding section. -/
lemma uliftYonedaMulActionSheafRepresentableBy_homEquiv {T : C} (x : T ⟶ X) :
    (uliftYonedaMulActionSheafRepresentableBy.{w} (J := J) G X).homEquiv x =
      (uliftYonedaMulActionSheafSectionEquiv G X (op T)).symm x :=
  (rfl)

end uliftYonedaMulActionSheaf

/-- For the trivial group object, a terminal object of `C`, every torsor under its sheaf of points
is trivial: the torsor classes form a point. -/
lemma subsingleton_nonabelianH1_of_isTerminal {G : Grp C} (hG : Limits.IsTerminal G.X) :
    Subsingleton (Sheaf.NonabelianH1 (J.uliftYonedaGrp.{w}.obj G)) :=
  have (T : Cᵒᵖ) : Subsingleton ((J.uliftYonedaGrp.{w}.obj G).obj.obj T) :=
    ⟨fun _ _ ↦ (uliftYonedaGrpObjEquiv G T).injective (hG.hom_ext _ _)⟩
  inferInstance

variable (J) in
/-- An object `X` of `C` with an action of a group object `G` is a `G`-torsor for the topology
`J` if the morphism `(g, x) ↦ (g • x, x)` from `G ⊗ X` to `X ⊗ X` is an isomorphism and `X` has
sections locally for `J` (Stacks, Definition 78.9.3 (04TY)). -/
structure IsTorsor (G : Grp C) (X : C) [ModObj G.X X] : Prop where
  /-- The action is simply transitive on points with values in every object. -/
  isIso_leftSMul : IsIso (ModObj.leftSMul G.X X)
  /-- The objects over which `X` has a point cover the site. -/
  coversTop : J.CoversTop fun T : {T : C // Nonempty (T ⟶ X)} ↦ T.val

namespace IsTorsor

variable {G : Grp C} {X Y : C} [ModObj G.X X] [ModObj G.X Y]

omit [J.Subcanonical] in
/-- On a torsor, any point is carried to any other point by a unique point of `G`. -/
lemma existsUnique_smul_eq (h : J.IsTorsor G X) {T : C} (x y : T ⟶ X) :
    ∃! g : T ⟶ G.X, g • x = y :=
  (ModObj.isIso_leftSMul_iff (M := G.X) (X := X)).1 h.isIso_leftSMul T x y

omit [J.Subcanonical] in
/-- **Transport of torsors.** Let `e : G ≅ G'` be an isomorphism in `C` and `f : X ≅ Y` an
isomorphism which carries the action of `G` on `X` to the action of `G'` on `Y`. If `X` is a torsor
under `G`, then `Y` is a torsor under `G'`. -/
theorem of_tensorHom_comp_smul {G' : Grp C} {Y : C} [ModObj G'.X Y] (h : J.IsTorsor G X)
    (e : G.X ≅ G'.X) (f : X ≅ Y) (hf : (e.hom ⊗ₘ f.hom) ≫ ModObj.smul (M := G'.X) (X := Y) =
      ModObj.smul (M := G.X) (X := X) ≫ f.hom) : J.IsTorsor G' Y where
  isIso_leftSMul := (TauCeti.isIso_leftSMul_iff_of_tensorHom_comp_smul e f hf).1 h.isIso_leftSMul
  coversTop Z := J.superset_covering (Sieve.ofObjects_mono (Set.range_subset_iff.2
    fun ⟨T, ⟨x⟩⟩ ↦ ⟨⟨T, ⟨x ≫ f.hom⟩⟩, rfl⟩)) (h.coversTop Z)

omit [J.Subcanonical] in
/-- A torsor under `G` is a torsor under every group object `G'` isomorphic to `G`, for the action
of `G'` through the isomorphism. -/
theorem exists_modObj_of_iso {G' : Grp C} (h : J.IsTorsor G X) (e : G ≅ G') :
    ∃ _ : ModObj G'.X X, (∀ {T : C} (g : T ⟶ G.X) (x : T ⟶ X), (g ≫ e.hom.hom.hom) • x = g • x) ∧
      J.IsTorsor G' X := by
  let i : G.X ≅ G'.X := (Grp.forget C).mapIso e
  -- `i.hom` is the morphism underlying the homomorphism `e.hom`
  have : IsMonHom i.hom := inferInstanceAs (IsMonHom e.hom.hom.hom)
  let : ModObj G'.X X := .ofIso i (.refl X)
  have hi : (i.hom ⊗ₘ (Iso.refl X).hom) ≫ ModObj.smul (M := G'.X) (X := X) =
      ModObj.smul (M := G.X) (X := X) ≫ (Iso.refl X).hom := by simp [ModObj.ofIso_smul]
  refine ⟨‹_›, fun g x ↦ ?_, h.of_tensorHom_comp_smul i (.refl X) hi⟩
  rw [Iso.refl_hom, Category.comp_id] at hi
  rw [Hom.smul_def, Hom.smul_def, ← hi, lift_map_assoc, Category.comp_id]
  -- `e.hom.hom.hom` is `i.hom`
  rfl

omit [CartesianMonoidalCategory C] [J.Subcanonical] in
/-- The structure morphism of a torsor over `S`, for the topology on `Over S` induced by `J`, is a
covering for `J`. -/
lemma ofArrows_hom_mem {S : C} [CartesianMonoidalCategory (Over S)] {G : Grp (Over S)}
    {P : Over S} [ModObj G.X P] (h : (J.over S).IsTorsor G P) :
    Sieve.ofArrows _ (fun _ : Unit ↦ P.hom) ∈ J S := by
  rw [Sieve.ofArrows, Presieve.ofArrows_of_unique]
  exact (J.coversTop_over_iff P).1 h.coversTop

/-- The functor of points of a torsor `X` under `G`, a torsor under the sheaf of points of `G`:
the sections over `T` are the morphisms `T ⟶ X`, on which `T ⟶ G` acts through the action of
`G` on `X`.

Use `toTorsorSectionEquiv` to identify its sections with morphisms into `X`, and
`toTorsorSectionEquiv_map` and `toTorsorSectionEquiv_smul` (or `toTorsorSectionEquiv_symm_map` and
`toTorsorSectionEquiv_symm_smul`) for restriction and the action. -/
noncomputable def toTorsor (h : J.IsTorsor G X) :
    Sheaf.Torsor (J.uliftYonedaGrp.{w}.obj G) where
  sheaf := J.uliftYoneda.{w}.obj X
  mulAction := (J.uliftYonedaMulActionSheaf.{w} G X).mulAction
  map_smul := (J.uliftYonedaMulActionSheaf.{w} G X).map_smul
  coversTop Z := J.superset_covering (by
    rintro T a ⟨⟨T', ⟨x⟩⟩, ⟨b⟩⟩
    exact ⟨⟨T', ⟨ULift.up x⟩⟩, ⟨b⟩⟩) (h.coversTop Z)
  bijective T := by
    refine ⟨fun ⟨g, x⟩ ⟨g', x'⟩ hgx ↦ ?_, fun ⟨y, x⟩ ↦ ?_⟩
    · obtain ⟨hg, rfl⟩ := Prod.ext_iff.1 hgx
      refine Prod.ext ((uliftYonedaGrpObjEquiv G T).injective ?_) rfl
      exact (h.existsUnique_smul_eq x.down _).unique rfl (congrArg ULift.down hg).symm
    · obtain ⟨g, hg, -⟩ := h.existsUnique_smul_eq x.down y.down
      exact ⟨((uliftYonedaGrpObjEquiv G T).symm g, x), Prod.ext (congrArg ULift.up
        (by rwa [MulEquiv.apply_symm_apply])) rfl⟩

variable (h : J.IsTorsor G X)

/-- The underlying sheaf of the torsor of points of `X` is the sheaf represented by `X`. -/
lemma toTorsor_sheaf : h.toTorsor.sheaf = J.uliftYoneda.{w}.obj X :=
  (rfl)

/-- The sections over `T` of the torsor of points of `X` are the morphisms `T ⟶ X`. -/
noncomputable def toTorsorSectionEquiv (T : Cᵒᵖ) :
    (toTorsor.{w} h).sheaf.obj.obj T ≃ (unop T ⟶ X) :=
  uliftYonedaMulActionSheafSectionEquiv G X T

/-- Restriction of sections of the torsor of points is precomposition. -/
@[simp]
lemma toTorsorSectionEquiv_map {T T' : Cᵒᵖ} (f : T ⟶ T') (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h.toTorsorSectionEquiv T' ((toTorsor.{w} h).sheaf.obj.map f x) =
      f.unop ≫ h.toTorsorSectionEquiv T x :=
  uliftYonedaMulActionSheafSectionEquiv_map G X f x

/-- A point `g : T ⟶ G` acts on a point `x : T ⟶ X` by the action of `G` on `X`. -/
@[simp]
lemma toTorsorSectionEquiv_smul {T : Cᵒᵖ} (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj T)
    (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h.toTorsorSectionEquiv T (g • x) = uliftYonedaGrpObjEquiv G T g • h.toTorsorSectionEquiv T x :=
  uliftYonedaMulActionSheafSectionEquiv_smul G X g x

/-- The section of the torsor of points given by `f ≫ x` is the restriction along `f` of the
section given by `x`. -/
@[simp]
lemma toTorsorSectionEquiv_symm_map {T T' : Cᵒᵖ} (f : T ⟶ T') (x : unop T ⟶ X) :
    (toTorsor.{w} h).sheaf.obj.map f ((h.toTorsorSectionEquiv T).symm x) =
      (h.toTorsorSectionEquiv T').symm (f.unop ≫ x) :=
  (h.toTorsorSectionEquiv T').injective (by
    rw [toTorsorSectionEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- The section of the torsor of points given by `g • x`, for points `g : T ⟶ G` and `x : T ⟶ X`,
is the action of the section of the sheaf of points of `G` given by `g` on the section given by
`x`. -/
@[simp]
lemma toTorsorSectionEquiv_symm_smul {T : Cᵒᵖ} (g : unop T ⟶ G.X) (x : unop T ⟶ X) :
    (toTorsorSectionEquiv.{w} h T).symm (g • x) =
      (uliftYonedaGrpObjEquiv (J := J) G T).symm g • (h.toTorsorSectionEquiv T).symm x :=
  (h.toTorsorSectionEquiv T).injective (by
    rw [toTorsorSectionEquiv_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      MulEquiv.apply_symm_apply])

/-- The sections over `T` of the torsor of points of `X` are those of the sheaf of points of `X`
with its action; on morphisms into `X` this is the identity. It commutes with restriction
(`toTorsorMulActionSheafSectionEquiv_map`) and with the action
(`toTorsorMulActionSheafSectionEquiv_smul`). -/
noncomputable def toTorsorMulActionSheafSectionEquiv (T : Cᵒᵖ) :
    (toTorsor.{w} h).sheaf.obj.obj T ≃ (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.obj T :=
  (h.toTorsorSectionEquiv T).trans (uliftYonedaMulActionSheafSectionEquiv G X T).symm

/-- The identification `toTorsorMulActionSheafSectionEquiv` sends the section of the torsor of
points given by a morphism `x : T ⟶ X` to the section of the sheaf of points given by `x`. -/
@[simp]
lemma toTorsorMulActionSheafSectionEquiv_toTorsorSectionEquiv_symm {T : Cᵒᵖ} (x : unop T ⟶ X) :
    h.toTorsorMulActionSheafSectionEquiv T ((h.toTorsorSectionEquiv T).symm x) =
      (uliftYonedaMulActionSheafSectionEquiv G X T).symm x := by
  rw [toTorsorMulActionSheafSectionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- The identification `toTorsorMulActionSheafSectionEquiv` commutes with restriction. -/
@[simp]
lemma toTorsorMulActionSheafSectionEquiv_map {T T' : Cᵒᵖ} (f : T ⟶ T')
    (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h.toTorsorMulActionSheafSectionEquiv T' ((toTorsor.{w} h).sheaf.obj.map f x) =
      (J.uliftYonedaMulActionSheaf.{w} G X).sheaf.obj.map f
        (h.toTorsorMulActionSheafSectionEquiv T x) := by
  apply (uliftYonedaMulActionSheafSectionEquiv G X T').injective
  simp only [toTorsorMulActionSheafSectionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    uliftYonedaMulActionSheafSectionEquiv_map, toTorsorSectionEquiv_map]

/-- The identification `toTorsorMulActionSheafSectionEquiv` commutes with the action of the sheaf
of points of `G`. -/
@[simp]
lemma toTorsorMulActionSheafSectionEquiv_smul {T : Cᵒᵖ}
    (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj T) (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h.toTorsorMulActionSheafSectionEquiv T (g • x) =
      g • h.toTorsorMulActionSheafSectionEquiv T x := by
  apply (uliftYonedaMulActionSheafSectionEquiv G X T).injective
  simp only [toTorsorMulActionSheafSectionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    uliftYonedaMulActionSheafSectionEquiv_smul, toTorsorSectionEquiv_smul]

/-- The equivariant morphisms from the torsor of points of `X` to the sheaf of points of an object
`Y` with an action of `G` are the `G`-equivariant morphisms `X ⟶ Y`. -/
noncomputable def toTorsorMulActionSheafHomEquiv :
    {F : (toTorsor.{w} h).sheaf ⟶ (J.uliftYonedaMulActionSheaf.{w} G Y).sheaf //
      ∀ (U : Cᵒᵖ) (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj U) (x : h.toTorsor.sheaf.obj.obj U),
        F.hom.app U (g • x) = g • F.hom.app U x} ≃ {f : X ⟶ Y // IsModHom G.X f} where
  toFun F := ⟨J.fullyFaithfulUliftYoneda.preimage F.val, (TauCeti.isModHom_iff_map_smul _).2
    fun T g x ↦ (down_hom_app_up_eq_comp_preimage F.val (g • x)).symm.trans <|
      (congrArg ULift.down
        (F.property (op T) ((uliftYonedaGrpObjEquiv G (op T)).symm g) (ULift.up x))).trans
          (congrArg (g • ·) (down_hom_app_up_eq_comp_preimage F.val x))⟩
  invFun f :=
    haveI := f.property
    ⟨J.uliftYoneda.map f.val, fun _ _ x ↦ congrArg ULift.up (IsModHom.map_smul f.val _ x.down)⟩
  left_inv F := Subtype.ext (J.fullyFaithfulUliftYoneda.map_preimage F.val)
  right_inv f := Subtype.ext (J.fullyFaithfulUliftYoneda.{w}.preimage_map f.val)

/-- The equivariant morphism of sheaves of points coming from an equivariant morphism `f` acts on
sections by composition with `f`. -/
@[simp]
lemma uliftYonedaMulActionSheafSectionEquiv_toTorsorMulActionSheafHomEquiv_symm_apply
    (f : {f : X ⟶ Y // IsModHom G.X f}) {T : Cᵒᵖ} (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    uliftYonedaMulActionSheafSectionEquiv G Y T
        (((toTorsorMulActionSheafHomEquiv.{w} h).symm f).val.hom.app T x) =
      h.toTorsorSectionEquiv T x ≫ f.val :=
  (rfl)

/-- An equivariant morphism `F` of sheaves of points acts on sections by composition with the
equivariant morphism `toTorsorMulActionSheafHomEquiv h F` it comes from. -/
lemma uliftYonedaMulActionSheafSectionEquiv_val_hom_app
    (F : {F : (toTorsor.{w} h).sheaf ⟶ (J.uliftYonedaMulActionSheaf.{w} G Y).sheaf //
      ∀ (U : Cᵒᵖ) (g : (J.uliftYonedaGrp.{w}.obj G).obj.obj U) (x : h.toTorsor.sheaf.obj.obj U),
        F.hom.app U (g • x) = g • F.hom.app U x}) {T : Cᵒᵖ}
    (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    uliftYonedaMulActionSheafSectionEquiv G Y T (F.val.hom.app T x) =
      h.toTorsorSectionEquiv T x ≫ (toTorsorMulActionSheafHomEquiv h F).val := by
  rw [← uliftYonedaMulActionSheafSectionEquiv_toTorsorMulActionSheafHomEquiv_symm_apply,
    Equiv.symm_apply_apply]

variable (h' : J.IsTorsor G Y)

/-- Morphisms between the torsors of points of two torsors `X` and `Y` under `G` are the
`G`-equivariant morphisms `X ⟶ Y`. -/
noncomputable def toTorsorHomEquiv :
    (toTorsor.{w} h ⟶ h'.toTorsor) ≃ {f : X ⟶ Y // IsModHom G.X f} where
  toFun F := (toTorsorMulActionSheafHomEquiv.{w} h) ⟨F.hom, F.map_smul⟩
  invFun f := ⟨((toTorsorMulActionSheafHomEquiv.{w} h).symm f).val,
    ((toTorsorMulActionSheafHomEquiv.{w} h).symm f).property⟩
  left_inv F := by
    ext1
    exact congrArg Subtype.val
      ((toTorsorMulActionSheafHomEquiv.{w} h).symm_apply_apply ⟨F.hom, F.map_smul⟩)
  right_inv f := (toTorsorMulActionSheafHomEquiv.{w} h).apply_symm_apply f

/-- The morphism of torsors of points coming from an equivariant morphism `f` acts on sections
by composition with `f`. -/
@[simp]
lemma toTorsorSectionEquiv_toTorsorHomEquiv_symm_apply (f : {f : X ⟶ Y // IsModHom G.X f})
    {T : Cᵒᵖ} (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h'.toTorsorSectionEquiv T (((toTorsorHomEquiv.{w} h h').symm f).hom.hom.app T x) =
      h.toTorsorSectionEquiv T x ≫ f.val :=
  (rfl)

/-- A morphism `F` of torsors of points acts on sections by composition with the equivariant
morphism `toTorsorHomEquiv h h' F` it comes from. -/
lemma toTorsorSectionEquiv_hom_app (F : toTorsor.{w} h ⟶ h'.toTorsor) {T : Cᵒᵖ}
    (x : (toTorsor.{w} h).sheaf.obj.obj T) :
    h'.toTorsorSectionEquiv T (F.hom.hom.app T x) =
      h.toTorsorSectionEquiv T x ≫ (toTorsorHomEquiv h h' F).val :=
  -- By definition `h'.toTorsorSectionEquiv` is `uliftYonedaMulActionSheafSectionEquiv G Y`, and
  -- `toTorsorHomEquiv` is `toTorsorMulActionSheafHomEquiv` on the underlying morphism of sheaves.
  uliftYonedaMulActionSheafSectionEquiv_val_hom_app h ⟨F.hom, F.map_smul⟩ x

/-- A `G`-equivariant morphism of torsors under `G` is an isomorphism. -/
lemma isIso_of_isModHom (h : J.IsTorsor G X) (h' : J.IsTorsor G Y) (f : X ⟶ Y)
    [IsModHom G.X f] : IsIso f := by
  have : IsIso (J.uliftYoneda.{0}.map f) :=
    Sheaf.Torsor.isIso_hom ((toTorsorHomEquiv.{0} h h').symm ⟨f, ‹_›⟩)
  exact isIso_of_fully_faithful J.uliftYoneda.{0} f

/-- Two torsors under `G` have the same class if and only if there is a `G`-equivariant
morphism between them, which is then an isomorphism by `isIso_of_isModHom`. -/
lemma mk_toTorsor_eq_mk_toTorsor_iff :
    Sheaf.NonabelianH1.mk (toTorsor.{w} h) = Sheaf.NonabelianH1.mk h'.toTorsor ↔
      ∃ f : X ⟶ Y, IsModHom G.X f := by
  rw [Sheaf.NonabelianH1.mk_eq_mk_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨_, (toTorsorHomEquiv h h' e.hom).property⟩,
    fun ⟨f, hf⟩ ↦ ⟨asIso ((toTorsorHomEquiv h h').symm ⟨f, hf⟩)⟩⟩

/-- A torsor under `G` has the trivial class if and only if it has a global section
(Stacks, Lemma 21.4.2 (03AI)). -/
lemma mk_toTorsor_eq_one_iff :
    Sheaf.NonabelianH1.mk (toTorsor.{w} h) = 1 ↔ Nonempty (𝟙_ C ⟶ X) :=
  (Sheaf.NonabelianH1.mk_eq_one_iff _).trans
    (J.nonempty_sections_uliftYoneda_obj_iff isTerminalTensorUnit)

section Cocycle

variable {I : Type t} {U : I → C} (x : ∀ i, U i ⟶ X)

/-- The cocycle of points `x i : U i ⟶ X` of a torsor `X` under `G`. Its value on `a : T ⟶ U i` and
`b : T ⟶ U j` is the point of `G` taking `b ≫ x j` to `a ≫ x i` (`oneCocycle_ev_smul`,
`eq_oneCocycle_ev_iff`). For the single point `𝟙 X`, the tautological point of `X`, this is a
cocycle on `X` itself. -/
noncomputable def oneCocycle :
    PresheafOfGroups.OneCocycle (J.uliftYonedaGrp.{w}.obj G).obj U :=
  h.toTorsor.oneCocycle fun i ↦ (h.toTorsorSectionEquiv (op (U i))).symm (x i)

/-- The cocycle of the points `x i` of `X` is the cocycle of the corresponding sections of the
sheaf torsor `h.toTorsor`. -/
lemma oneCocycle_def :
    oneCocycle.{t, w} h x =
      h.toTorsor.oneCocycle fun i ↦ (h.toTorsorSectionEquiv (op (U i))).symm (x i) :=
  (rfl)

/-- A point `g : T ⟶ G` is the value of the cocycle of the points `x i` on `a : T ⟶ U i` and
`b : T ⟶ U j` if and only if it takes `b ≫ x j` to `a ≫ x i`. -/
lemma eq_oneCocycle_ev_iff {i j : I} {T : C} {a : T ⟶ U i} {b : T ⟶ U j} {g : T ⟶ G.X} :
    g = uliftYonedaGrpObjEquiv G (op T) ((oneCocycle.{t, w} h x).ev i j a b) ↔
      g • (b ≫ x j) = a ≫ x i := by
  rw [oneCocycle_def, ← MulEquiv.symm_apply_eq, Sheaf.Torsor.eq_oneCocycle_ev_iff,
    toTorsorSectionEquiv_symm_map, toTorsorSectionEquiv_symm_map, ← toTorsorSectionEquiv_symm_smul,
    EmbeddingLike.apply_eq_iff_eq, Quiver.Hom.unop_op, Quiver.Hom.unop_op]

/-- The value of the cocycle of the points `x i` on `a : T ⟶ U i` and `b : T ⟶ U j` takes `b ≫ x j`
to `a ≫ x i`. -/
-- Applied before subterms are simplified: `simp` turns the type `unop (op T) ⟶ G.X` of the acting
-- point into `T ⟶ G.X`, and the left-hand side no longer matches.
@[simp↓]
lemma oneCocycle_ev_smul {i j : I} {T : C} (a : T ⟶ U i) (b : T ⟶ U j) :
    uliftYonedaGrpObjEquiv G (op T) ((oneCocycle.{t, w} h x).ev i j a b) • (b ≫ x j) = a ≫ x i :=
  (h.eq_oneCocycle_ev_iff x).1 rfl

/-- The cocycle of the points `x i` is given by the difference morphism `TauCeti.ModObj.diff` of the
torsor `X`. -/
lemma uliftYonedaGrpObjEquiv_oneCocycle_ev {i j : I} {T : C} (a : T ⟶ U i) (b : T ⟶ U j) :
    haveI := h.isIso_leftSMul
    uliftYonedaGrpObjEquiv G (op T) ((oneCocycle.{t, w} h x).ev i j a b) =
      lift (b ≫ x j) (a ≫ x i) ≫ TauCeti.ModObj.diff G.X X :=
  haveI := h.isIso_leftSMul
  (TauCeti.ModObj.eq_lift_diff_iff G.X _ _ _).2 (h.oneCocycle_ev_smul x a b)

/-- The cocycle of the points `x i` of `X` is the pullback along these points of the cocycle of the
tautological point `𝟙 X`. -/
lemma oneCocycle_ev_eq_oneCocycle_id_ev {i j : I} {T : C} (a : T ⟶ U i) (b : T ⟶ U j) :
    (oneCocycle.{t, w} h x).ev i j a b =
      (oneCocycle.{0, w} h fun _ : Unit ↦ 𝟙 X).ev () () (a ≫ x i) (b ≫ x j) := by
  have hx (i : I) : (h.toTorsorSectionEquiv (op (U i))).symm (x i) =
      h.toTorsor.sheaf.obj.map (x i).op ((h.toTorsorSectionEquiv (op X)).symm (𝟙 X)) := by
    rw [toTorsorSectionEquiv_symm_map, Quiver.Hom.unop_op, Category.comp_id]
  rw [oneCocycle_def, oneCocycle_def, funext hx]
  exact h.toTorsor.oneCocycle_map_ev (fun _ : Unit ↦ (h.toTorsorSectionEquiv (op X)).symm (𝟙 X))
    (fun _ ↦ ()) x a b

/-- The tautological cocycle is the image of the cocycle `oneCocycle` of the point `𝟙 X` under the
isomorphism `uliftYonedaGrpObjIsoYonedaGrp`. -/
lemma tautologicalCocycle_eq_map_oneCocycle :
    haveI := h.isIso_leftSMul
    G.tautologicalCocycle X =
      (oneCocycle.{0, v} h fun _ ↦ 𝟙 X).map (J.uliftYonedaGrpObjIsoYonedaGrp G).hom := by
  have := h.isIso_leftSMul
  ext _ _ T a b
  rw [PresheafOfGroups.OneCocycle.map_ev, uliftYonedaGrpObjIsoYonedaGrp_hom_app_apply,
    uliftYonedaGrpObjEquiv_oneCocycle_ev, G.tautologicalCocycle_ev, Category.comp_id,
    Category.comp_id]

end Cocycle

section Functoriality

variable {H : Grp C} {Y : C} [ModObj H.X Y]
  [HasWeakSheafify J (Type (max v w))] [J.WEqualsLocallyBijective (Type (max v w))]

/-- Let `φ : G ⟶ H` be a homomorphism of group objects, `X` a torsor under `G` and `Y` a torsor
under `H`. The map induced by `φ` on torsor classes sends the class of `X` to the class of `Y`
if and only if there is a `φ`-equivariant morphism `X ⟶ Y`, that is, the class of the
contracted product `X ×^G H` is that of `Y` exactly when `Y` receives such a morphism. -/
lemma map_mk_toTorsor_eq_mk_toTorsor_iff (φ : G ⟶ H) (hY : J.IsTorsor H Y) :
    Sheaf.NonabelianH1.map (J.uliftYonedaGrp.{w}.map φ) (Sheaf.NonabelianH1.mk (toTorsor.{w} h)) =
        Sheaf.NonabelianH1.mk (toTorsor.{w} hY) ↔
      ∃ f : X ⟶ Y, ∀ (T : C) (g : T ⟶ G.X) (x : T ⟶ X),
        (g • x) ≫ f = (g ≫ φ.hom.hom) • (x ≫ f) := by
  rw [Sheaf.NonabelianH1.map_mk_eq_mk_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨J.fullyFaithfulUliftYoneda.preimage u, fun T g x ↦ ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨J.uliftYoneda.map f, fun T g x ↦ congrArg ULift.up (hf _ _ _)⟩⟩
  exact (down_hom_app_up_eq_comp_preimage u (g • x)).symm.trans <| (congrArg ULift.down
    (hu (op T) ((uliftYonedaGrpObjEquiv G (op T)).symm g) (ULift.up x))).trans
      (congrArg ((g ≫ φ.hom.hom) • ·) (down_hom_app_up_eq_comp_preimage u x))

/-- A `φ`-equivariant morphism from a torsor `X` under `G` to a torsor `Y` under `H` identifies
the image of the class of `X` under the map induced by `φ` with the class of `Y`. -/
lemma map_mk_toTorsor_eq_mk_toTorsor (φ : G ⟶ H) (hY : J.IsTorsor H Y) (f : X ⟶ Y)
    (hf : ∀ (T : C) (g : T ⟶ G.X) (x : T ⟶ X), (g • x) ≫ f = (g ≫ φ.hom.hom) • (x ≫ f)) :
    Sheaf.NonabelianH1.map (J.uliftYonedaGrp.{w}.map φ) (Sheaf.NonabelianH1.mk (toTorsor.{w} h)) =
      Sheaf.NonabelianH1.mk (toTorsor.{w} hY) :=
  (map_mk_toTorsor_eq_mk_toTorsor_iff h φ hY).2 ⟨f, hf⟩

end Functoriality

end IsTorsor

section Self

attribute [local instance] ModObj.regular

omit [J.Subcanonical] in
variable (J) in
/-- A group object is a torsor under itself, acting by left multiplication. -/
lemma isTorsor_self (G : Grp C) : J.IsTorsor G G.X where
  isIso_leftSMul := (ModObj.isIso_leftSMul_iff (M := G.X) (X := G.X)).2 fun T x y ↦
    ⟨y * x⁻¹, by simp,
      fun g hg ↦ eq_mul_inv_of_mul_eq (by simpa [Hom.smul_def, ← Hom.mul_def] using hg)⟩
  coversTop Z :=
    J.superset_covering (fun T _ _ ↦ ⟨⟨T, ⟨toUnit T ≫ η⟩⟩, ⟨𝟙 T⟩⟩) (J.top_mem Z)

/-- The class of a group object acting on itself is the base point of the torsor classes. -/
@[simp]
lemma mk_toTorsor_isTorsor_self (G : Grp C) :
    Sheaf.NonabelianH1.mk (IsTorsor.toTorsor.{w} (J.isTorsor_self G)) = 1 :=
  (IsTorsor.mk_toTorsor_eq_one_iff _).2 ⟨η⟩

omit [J.Subcanonical] in
/-- A torsor `X` under `G` is isomorphic to `G` acting on itself by a `G`-equivariant
isomorphism if and only if `X` has a global section `x`; the isomorphism is then the orbit
morphism `g ↦ g • x`. This holds for every topology `J`. -/
lemma IsTorsor.exists_iso_isModHom_iff {G : Grp C} {X : C} [ModObj G.X X]
    (h : J.IsTorsor G X) :
    (∃ e : G.X ≅ X, IsModHom G.X e.hom) ↔ Nonempty (𝟙_ C ⟶ X) := by
  refine ⟨fun ⟨e, _⟩ ↦ ⟨η ≫ e.hom⟩, fun ⟨x⟩ ↦ ?_⟩
  have : IsIso (TauCeti.orbitMap G.X x) := by
    rw [isIso_iff_yoneda_map_bijective]
    refine fun T ↦ ⟨fun g g' hg ↦ ?_, fun y ↦ ?_⟩
    · simp only [TauCeti.comp_orbitMap] at hg
      exact (h.existsUnique_smul_eq (toUnit T ≫ x) _).unique hg rfl
    · obtain ⟨g, hg, -⟩ := h.existsUnique_smul_eq (toUnit T ≫ x) y
      exact ⟨g, by simpa using hg⟩
  exact ⟨asIso (TauCeti.orbitMap G.X x), ⟨TauCeti.mul_orbitMap G.X x⟩⟩

end Self

section TorsorFunctor

variable (J) in
/-- The `G`-module objects of `C` which are `G`-torsors for the topology `J`. The full subcategory
of these, with the `G`-equivariant morphisms, is the category of `G`-torsors of `C`. -/
abbrev torsorProperty (G : Grp C) : ObjectProperty (Mod C G.X) :=
  fun X ↦ J.IsTorsor G X.X

variable (J) in
/-- The functor of points from the category of `G`-torsors of `C` to the category of torsors under
the sheaf of points of `G`, sending a torsor to its torsor of points `IsTorsor.toTorsor` and an
equivariant morphism to the morphism `IsTorsor.toTorsorHomEquiv` assigns to it. It is fully
faithful (`fullyFaithfulToTorsorFunctor`). -/
-- The body is exposed so that `toTorsorFunctor_map` can be stated: its right-hand side is a
-- morphism between torsors of points, which must be seen to be the images of `X` and `Y`. The
-- functor laws are tactic proofs, which can still use the hidden body of `toTorsorHomEquiv`.
@[expose] noncomputable def toTorsorFunctor (G : Grp C) :
    (J.torsorProperty G).FullSubcategory ⥤ Sheaf.Torsor (J.uliftYonedaGrp.{w}.obj G) where
  obj X := IsTorsor.toTorsor X.property
  map f := (IsTorsor.toTorsorHomEquiv _ _).symm ⟨f.hom.hom, inferInstance⟩
  map_id _ := by exact Sheaf.Torsor.hom_ext (J.uliftYoneda.map_id _)
  map_comp _ _ := by exact Sheaf.Torsor.hom_ext (J.uliftYoneda.map_comp _ _)

/-- The functor of points sends a torsor to its torsor of points `IsTorsor.toTorsor`. -/
@[simp]
lemma toTorsorFunctor_obj (G : Grp C) (X : (J.torsorProperty G).FullSubcategory) :
    (J.toTorsorFunctor.{w} G).obj X = IsTorsor.toTorsor X.property :=
  (rfl)

/-- The functor of points sends an equivariant morphism to the morphism of torsors of points
`IsTorsor.toTorsorHomEquiv` assigns to it. -/
@[simp]
lemma toTorsorFunctor_map (G : Grp C) {X Y : (J.torsorProperty G).FullSubcategory} (f : X ⟶ Y) :
    (J.toTorsorFunctor.{w} G).map f =
      (IsTorsor.toTorsorHomEquiv X.property Y.property).symm ⟨f.hom.hom, inferInstance⟩ :=
  (rfl)

/-- The functor of points from `G`-torsors of `C` to torsors under the sheaf of points of `G` is
fully faithful: morphisms of torsors of points are the `G`-equivariant morphisms
(`IsTorsor.toTorsorHomEquiv`). -/
noncomputable def fullyFaithfulToTorsorFunctor (G : Grp C) :
    (J.toTorsorFunctor.{w} G).FullyFaithful where
  preimage {X Y} f :=
    haveI := ((IsTorsor.toTorsorHomEquiv X.property Y.property) f).property
    ObjectProperty.homMk ⟨((IsTorsor.toTorsorHomEquiv X.property Y.property) f).val⟩
  map_preimage {X Y} f := (IsTorsor.toTorsorHomEquiv X.property Y.property).symm_apply_apply f
  preimage_map {X Y} f := by
    ext
    exact congrArg Subtype.val
      ((IsTorsor.toTorsorHomEquiv X.property Y.property).apply_symm_apply ⟨f.hom.hom, _⟩)

instance (G : Grp C) : (J.toTorsorFunctor.{w} G).Full :=
  (fullyFaithfulToTorsorFunctor G).full

instance (G : Grp C) : (J.toTorsorFunctor.{w} G).Faithful :=
  (fullyFaithfulToTorsorFunctor G).faithful

end TorsorFunctor

end GrothendieckTopology

namespace Sheaf.Torsor

open GrothendieckTopology

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {J : GrothendieckTopology C} [J.Subcanonical] {G : Grp C}
  (P : Torsor (J.uliftYonedaGrp.{w}.obj G)) {X : C} (e : P.sheaf.obj.RepresentableBy X)

/-- The action of `G` on an object `X` representing a torsor `P` under the sheaf of points of `G`:
the action morphism `G ⊗ X ⟶ X` corresponds to the section `fst • snd` of `P` over `G ⊗ X`. The
representation `e` is then equivariant (`homEquiv_smul_modObjOfRepresentableBy`). -/
@[instance_reducible]
noncomputable def modObjOfRepresentableBy : ModObj G.X X :=
  letI (T : C) : MulAction (T ⟶ G.X) (P.sheaf.obj.obj (op T)) :=
    MulAction.compHom _ (uliftYonedaGrpObjEquiv (J := J) G (op T)).symm.toMonoidHom
  TauCeti.ModObj.ofRepresentableBy G.X (fun _ _ f _ x ↦ P.map_smul f.op _ x) e

/-- For the action `modObjOfRepresentableBy`, the representation `e` sends `g • x` to the
action on `e.homEquiv x` of the section of the sheaf of points corresponding to `g`. -/
lemma homEquiv_smul_modObjOfRepresentableBy {T : C} (g : T ⟶ G.X) (x : T ⟶ X) :
    letI := P.modObjOfRepresentableBy e
    e.homEquiv (g • x) = (uliftYonedaGrpObjEquiv (J := J) G (op T)).symm g • e.homEquiv x :=
  letI (T : C) : MulAction (T ⟶ G.X) (P.sheaf.obj.obj (op T)) :=
    MulAction.compHom _ (uliftYonedaGrpObjEquiv (J := J) G (op T)).symm.toMonoidHom
  TauCeti.ModObj.homEquiv_smul_ofRepresentableBy (fun _ _ f _ x ↦ P.map_smul f.op _ x) e g x

/-- An object `X` representing a torsor `P` under the sheaf of points of `G` is a `G`-torsor for
the action `modObjOfRepresentableBy`. -/
lemma isTorsor_of_representableBy :
    letI := P.modObjOfRepresentableBy e
    J.IsTorsor G X := by
  let := P.modObjOfRepresentableBy e
  refine ⟨(ModObj.isIso_leftSMul_iff (M := G.X) (X := X)).2 fun Z x y ↦ ?_, fun Z ↦ ?_⟩
  · obtain ⟨⟨g, x'⟩, hg⟩ := (P.bijective (op Z)).2 (e.homEquiv y, e.homEquiv x)
    obtain ⟨hg, rfl⟩ := Prod.ext_iff.1 hg
    refine ⟨uliftYonedaGrpObjEquiv G (op Z) g, e.homEquiv.injective ?_, fun m hm ↦ ?_⟩
    · rw [P.homEquiv_smul_modObjOfRepresentableBy e, MulEquiv.symm_apply_apply]
      exact hg
    · rw [← MulEquiv.symm_apply_eq]
      refine P.smul_left_injective (e.homEquiv x) ?_
      dsimp only
      rw [← P.homEquiv_smul_modObjOfRepresentableBy e, hm]
      exact hg.symm
  · exact J.superset_covering (by
      rintro T a ⟨⟨T', ⟨x⟩⟩, ⟨b⟩⟩
      exact ⟨⟨T', ⟨e.homEquiv.symm x⟩⟩, ⟨b⟩⟩) (P.coversTop Z)

/-- A torsor `P` under the sheaf of points of `G` whose underlying sheaf is represented by `X` is
isomorphic to the torsor of points of `X`, for the action `modObjOfRepresentableBy`. -/
noncomputable def toTorsorIsoOfRepresentableBy :
    letI := P.modObjOfRepresentableBy e
    (P.isTorsor_of_representableBy e).toTorsor ≅ P :=
  letI := P.modObjOfRepresentableBy e
  asIso (C := Torsor (J.uliftYonedaGrp.{w}.obj G))
    (X := (P.isTorsor_of_representableBy e).toTorsor) (Y := P)
    { hom := ObjectProperty.homMk (Functor.RepresentableBy.equivUliftYonedaIso _ _ e).hom
      map_smul _ _ x := P.homEquiv_smul_modObjOfRepresentableBy e _ x.down }

/-- The isomorphism `toTorsorIsoOfRepresentableBy` sends a point `x : T ⟶ X` of the torsor of
points of `X` to the section `e.homEquiv x` of `P`. -/
lemma toTorsorIsoOfRepresentableBy_hom_app (T : Cᵒᵖ) :
    letI := P.modObjOfRepresentableBy e
    ∀ x : (P.isTorsor_of_representableBy e).toTorsor.sheaf.obj.obj T,
      (P.toTorsorIsoOfRepresentableBy e).hom.hom.hom.app T x =
        e.homEquiv ((P.isTorsor_of_representableBy e).toTorsorSectionEquiv T x) :=
  fun _ ↦ (rfl)

/-- A torsor under the sheaf of points of `G` lies in the essential image of the functor of points
`toTorsorFunctor` if and only if its underlying sheaf of sets is representable. -/
lemma toTorsorFunctor_essImage_iff :
    (J.toTorsorFunctor.{w} G).essImage P ↔ P.sheaf.obj.IsRepresentable := by
  refine ⟨fun ⟨Y, ⟨i⟩⟩ ↦ ?_, fun ⟨X, ⟨e⟩⟩ ↦ ?_⟩
  · -- The underlying sheaf of the torsor of points of `Y` is the sheaf represented by `Y`.
    have : IsIso i.hom.hom := inferInstance
    exact ((Functor.RepresentableBy.equivUliftYonedaIso _ _).symm
      ((sheafToPresheaf J _).mapIso (asIso i.hom.hom))).isRepresentable
  · let := P.modObjOfRepresentableBy e
    exact ⟨⟨Mod.mk (A := G.X) X, P.isTorsor_of_representableBy e⟩,
      ⟨P.toTorsorIsoOfRepresentableBy e⟩⟩

end Sheaf.Torsor

end CategoryTheory
