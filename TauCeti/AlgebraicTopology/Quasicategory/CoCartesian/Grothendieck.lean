/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Fiber
public import TauCeti.CategoryTheory.Grothendieck.Cocartesian
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.CategoryTheory.Grothendieck.Pullback

/-!
# The nerve of the Grothendieck construction

For an ordinary diagram of categories the nerve of its Grothendieck construction
projects to the nerve of the base by a coCartesian fibration. Transport along a
base arrow supplies a lift. Factoring any morphism through transport shows that
its edge is coCartesian precisely when its fiber component is invertible.

Natural transformations preserve these edges. Reindexing a diagram induces a
pullback square of nerves, with the coCartesian edges detected by the map to
the original total space. Thus restricting the diagram amounts to pulling back
the coCartesian fibration. Each diagram value is isomorphic to the strict fiber
of the projection, so the simplicial fiber over a vertex is the nerve of that value.

## References

* J. Lurie, *Kerodon*, [§5.6.1](https://kerodon.net/tag/01R1), Remark 5.6.1.13,
  Proposition 5.6.1.16 and Corollary 5.6.1.17.
* J. Lurie, *Kerodon*, [Proposition 5.6.3.4](https://kerodon.net/tag/0273), for the
  comparison of the category of elements with its simplicial counterpart.
-/

public section

open CategoryTheory.Functor

namespace CategoryTheory.Grothendieck

universe v u

variable {C : Type u} [Category.{v} C]

open SSet nerve Simplicial

variable {G : C ⥤ Cat.{v, u}}

/-- The nerve of the projection of the Grothendieck construction is a coCartesian fibration. -/
instance coCartesianFibration_nerveMap_forget (G : C ⥤ Cat.{v, u}) :
    CoCartesianFibration (nerveMap (forget G)) :=
  (coCartesianFibration_nerveMap_iff _).2 fun {X _} f ↦
    ⟨X.transport f, X.toTransport f, isStronglyCocartesian_toTransport X f⟩

/-- An edge in the nerve of the Grothendieck construction is coCartesian over the base
if and only if its fiber component is an isomorphism. -/
theorem isCoCartesian_edgeMk_iff_isIso_fiber {X Y : Grothendieck G} (f : X ⟶ Y) :
    (edgeMk f).IsCoCartesian (nerveMap (forget G)) ↔ IsIso f.fiber := by
  have : (forget G).IsHomLift f.base f := IsHomLift.map (forget G) f
  rw [← isStronglyCocartesian_iff_isIso_fiber]
  exact ⟨isStronglyCocartesian_of_isCoCartesian_edgeMk (forget G) f.base f,
    fun _ ↦ isCoCartesian_edgeMk_of_isStronglyCocartesian (forget G) f.base f⟩

/-- A natural transformation of diagrams acts on the total nerves by a map preserving
coCartesian edges. -/
theorem isCoCartesian_map_of_natTrans {H : C ⥤ Cat.{v, u}} (α : G ⟶ H)
    {x y : (nerve (Grothendieck G)) _⦋0⦌} (e : Edge x y)
    (he : e.IsCoCartesian (nerveMap (forget G))) :
    (e.map (nerveMap (map α))).IsCoCartesian (nerveMap (forget H)) := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := edgeMk_surjective e
  have := (isCoCartesian_edgeMk_iff_isIso_fiber f).1 he
  have h : IsIso ((map α).map f).fiber := by
    rw [map_map_fiber]
    have cast_iso {A B D : H.obj Y.base} (e : A = B) (g : B ⟶ D) [IsIso g] :
        IsIso (eqToHom e ≫ g) := by infer_instance
    exact cast_iso _ ((α.app Y.base).toFunctor.map f.fiber)
  exact ((isCoCartesian_edgeMk_iff_isIso_fiber _).2 h).of_edge_eq
    (nerveMap_app_mk₁ (map α) f).symm

/-- The Grothendieck construction commutes strictly with base change on nerves. -/
theorem isPullback_nerveMap_pre {D : Type u} [Category.{v} D] (L : D ⥤ C)
    (G : C ⥤ Cat.{v, u}) :
    IsPullback (nerveMap (pre G L)) (nerveMap (forget (L ⋙ G)))
      (nerveMap (forget G)) (nerveMap L) := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  refine (Limits.Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
  · exact fun _ _ h ↦ functor_ext_of_pre L h.2 h.1
  · intro S T h
    -- Nerve simplices are functors on finite ordinals and nerveMap postcomposes them.
    change S ⋙ forget G = T ⋙ L at h
    refine ⟨liftFunctor (T ⋙ L) S h ⋙ pre (L ⋙ G) T, ?_, ?_⟩
    · exact liftFunctor_comp_pre (T ⋙ L) S h
    · exact congrArg (· ⋙ T) (liftFunctor_comp_forget (T ⋙ L) S h)

/-- Reindexing a diagram preserves and reflects coCartesian edges of its total nerve. -/
theorem isCoCartesian_map_pre_iff {D : Type u} [Category.{v} D] (L : D ⥤ C)
    {x y : (nerve (Grothendieck (L ⋙ G))) _⦋0⦌} (e : Edge x y) :
    (e.map (nerveMap (pre G L))).IsCoCartesian (nerveMap (forget G)) ↔
      e.IsCoCartesian (nerveMap (forget (L ⋙ G))) := by
  refine ⟨Edge.IsCoCartesian.of_isPullback (isPullback_nerveMap_pre L G), ?_⟩
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := edgeMk_surjective e
  have h := nerveMap_app_mk₁ (pre G L) f
  rw [isCoCartesian_edgeMk_iff_isIso_fiber]
  intro he
  exact ((isCoCartesian_edgeMk_iff_isIso_fiber ((pre G L).map f)).2 he).of_edge_eq h.symm

/-- The simplicial fiber of the total nerve over a vertex is the nerve of the corresponding
category in the diagram. -/
noncomputable def nerveFiberIso (G : C ⥤ Cat.{v, u}) (c : C) :
    nerve (G.obj c) ≅ SSet.fiber (nerveMap (forget G)) (nerveEquiv.symm c) :=
  let e := (toFiber G c).asIsomorphism
  { hom := nerveMap e.functor
    inv := nerveMap e.inverse
    -- On each simplex nerveMap acts by postcomposition, so it takes functor composition
    -- and identities to composition and identities of simplicial maps definitionally.
    hom_inv_id := congrArg nerveMap e.unit_eq.symm
    inv_hom_id := congrArg nerveMap e.counit_eq } ≪≫ nerve.fiberIso (forget G) c

/-- The fiber identification commutes with the inclusion into the total nerve. -/
@[reassoc (attr := simp)]
lemma nerveFiberIso_hom_ι (G : C ⥤ Cat.{v, u}) (c : C) :
    (nerveFiberIso G c).hom ≫ (SSet.fiber (nerveMap (forget G)) (nerveEquiv.symm c)).ι =
      nerveMap (ι G c) := by
  rw [nerveFiberIso, Iso.trans_hom, Category.assoc, nerve.fiberIso_hom_ι]
  exact congrArg nerveMap
    (Fiber.inducedFunctor_comp (F := ι G c) (p := forget G) (S := c) rfl)

end CategoryTheory.Grothendieck
