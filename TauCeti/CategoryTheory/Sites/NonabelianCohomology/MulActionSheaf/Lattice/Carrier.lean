/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf.Lattice.Basic

import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# The subsheaf underlying a lattice

Let `i : K ⟶ G` be a morphism of sheaves of groups on a site, and let `G` act on a sheaf `X`. The
sections of a `K`-lattice `L` in `X` over `U` form a subsheaf of the restriction of `X` to the
slice over `U`. It has sections locally, and it is stable under the restricted action of `K`.
Neither `i` is assumed to be a monomorphism nor the action to be free.

## Main definitions

* `CategoryTheory.Sheaf.MulActionSheaf.Lattice.carrierSubfunctor`: the subpresheaf of sections of a
  lattice, on the slice over `U`.
* `CategoryTheory.Sheaf.MulActionSheaf.Lattice.carrierSubMulAction`: its sections over an object of
  the slice, as a subset stable under `K`.

## Main results

* `CategoryTheory.Sheaf.MulActionSheaf.Lattice.isSheaf_carrierSubfunctor`: the sections of a
  lattice form a sheaf.
* `CategoryTheory.Sheaf.MulActionSheaf.Lattice.coversTop_carrierSubfunctor`: the objects over which
  a lattice has a section cover the slice.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), §23.3, for lattices in a pro-étale torsor.
-/

public section

open Opposite

universe w v u

namespace CategoryTheory.Sheaf.MulActionSheaf.Lattice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {U : C}
  {K G : Sheaf J GrpCat.{w}} {i : K ⟶ G} {X : MulActionSheaf G} (L : Lattice i X U)

/-- The sections of a lattice, as a subpresheaf of the restriction of `X` to the slice. -/
def carrierSubfunctor : Subfunctor (((compHomFunctor i).obj X).over U).sheaf.obj where
  obj T := L.carrier T.unop.hom
  map {T T'} a p hp := by
    have h := L.map_mem T.unop.hom (W := T'.unop.left) a.unop.left hp
    rw [Over.w a.unop] at h
    exact h

/-- The sections of `L.carrierSubfunctor` over `T` are those of `L` over the structure map. -/
@[simp]
lemma carrierSubfunctor_obj (T : (Over U)ᵒᵖ) :
    L.carrierSubfunctor.obj T = L.carrier T.unop.hom :=
  (rfl)

/-- The sections of a lattice form a sheaf on the slice. -/
lemma isSheaf_carrierSubfunctor :
    Presieve.IsSheaf (J.over U) L.carrierSubfunctor.toFunctor :=
  (L.carrierSubfunctor.isSheaf_iff ((isSheaf_iff_isSheaf_of_type _ _).1
    (((compHomFunctor i).obj X).over U).sheaf.property)).2 fun T p h ↦
      L.mem_of_locally T.unop.hom ((J.mem_over_iff _).1 h) fun _ f hf ↦
        (Sieve.overEquiv_iff (L.carrierSubfunctor.sieveOfSection p) f).1 hf

/-- The objects over which a lattice has a section cover each object of the slice. -/
lemma coversTop_carrierSubfunctor :
    (J.over U).CoversTop fun T : {T : Over U //
      Nonempty (L.carrierSubfunctor.toFunctor.obj (op T))} ↦ T.val := by
  obtain ⟨S, hS, h⟩ := L.exists_mem_nonempty
  intro T
  refine (J.mem_over_iff _).2 (J.superset_covering ?_ (J.pullback_stable T.hom hS))
  intro V f hf
  obtain ⟨p, hp⟩ := h (f ≫ T.hom) hf
  exact (Sieve.overEquiv_iff _ f).2 ⟨⟨Over.mk (f ≫ T.hom), ⟨⟨p, hp⟩⟩⟩, ⟨𝟙 _⟩⟩

/-- The sections of a lattice over `T` are stable under the restricted action of `K`. -/
def carrierSubMulAction (T : (Over U)ᵒᵖ) :
    SubMulAction ((K.over U).obj.obj T) ((((compHomFunctor i).obj X).over U).sheaf.obj.obj T) where
  carrier := L.carrierSubfunctor.obj T
  smul_mem' k p hp := by
    rw [over_smul, compHomFunctor_obj_smul]
    exact L.smul_mem T.unop.hom k hp

/-- The set underlying `L.carrierSubMulAction T` is the set of sections of `L` over `T`. -/
@[simp]
lemma coe_carrierSubMulAction (T : (Over U)ᵒᵖ) :
    (L.carrierSubMulAction T : Set ((((compHomFunctor i).obj X).over U).sheaf.obj.obj T)) =
      L.carrier T.unop.hom :=
  (rfl)

/-- The sections of `L.carrierSubMulAction T` are the sections of `L` over `T`. -/
@[simp]
lemma mem_carrierSubMulAction_iff {T : (Over U)ᵒᵖ}
    {p : (((compHomFunctor i).obj X).over U).sheaf.obj.obj T} :
    p ∈ L.carrierSubMulAction T ↔ p ∈ L.carrier T.unop.hom :=
  .rfl

/-- The restricted action of `K` on the sections of a lattice over `T`. -/
instance (T : (Over U)ᵒᵖ) :
    MulAction ((K.over U).obj.obj T) (L.carrierSubfunctor.toFunctor.obj T) :=
  inferInstanceAs (MulAction ((K.over U).obj.obj T) (L.carrierSubMulAction T))

/-- The action of `K` on the sections of a lattice is the restricted action on `X`. -/
@[simp]
lemma coe_smul_carrierSubfunctor {T : (Over U)ᵒᵖ} (k : (K.over U).obj.obj T)
    (p : L.carrierSubfunctor.toFunctor.obj T) :
    (k • p : L.carrierSubfunctor.toFunctor.obj T).val = k • p.val :=
  (rfl)

end CategoryTheory.Sheaf.MulActionSheaf.Lattice
