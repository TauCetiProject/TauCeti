/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Subdivision.Blocks
import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# Cyclic action on edgewise subdivision

Let `X : Λᵒᵖ ⥤ C` be a cyclic object of an ordinary category. Its `r`-fold subdivision is
a `Λᵣ`-object, with value `X_{r(n+1)-1}` in degree `n`. Each `Λᵣ`-object admits a canonical
action of `ℤ/r`, induced by deck transformations. Restricting to the simplex category
gives a simplicial object with this action. In particular, the action commutes with all face
and degeneracy maps. We use translation by `n+1` for the generator on the indexing category.
The projections from the subdivided simplicial object to the original simplicial object
are permuted by addition modulo `r` on the block indices.

This implements the diagram construction before geometric realization in Nikolaus and
Scholze, *On topological cyclic homology*, Appendix B, Proposition B.19.
-/

public section

open CategoryTheory CategoryTheory.Functor

namespace TauCeti

variable {C D : Type*} [Category C] [Category D]

namespace CyclicCover

/-- Postcomposition transports the index action to every diagram on the cover. -/
@[expose]
def withDeckAction (r : ℕ) :
    ((CyclicCover r)ᵒᵖ ⥤ C) ⥤ Action ((CyclicCover r)ᵒᵖ ⥤ C) (Multiplicative (ZMod r)) where
  obj X := (((whiskeringRight _ _ C).obj X).mapAction _).obj (indexAction r)
  map f :=
    { hom := f
      comm k := by
        ext a
        exact f.naturality ((deckZMod r k.toAdd).app a.unop).op }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (r : ℕ)

@[simp]
lemma withDeckAction_obj_V (X : (CyclicCover r)ᵒᵖ ⥤ C) :
    ((withDeckAction r).obj X).V = X := rfl

@[simp↓]
lemma withDeckAction_obj_ρ (X : (CyclicCover r)ᵒᵖ ⥤ C) (k : Multiplicative (ZMod r)) :
    ((withDeckAction r).obj X).ρ k =
      End.of (whiskerRight (NatTrans.op (deckZMod r k.toAdd)) X) := rfl

@[simp]
lemma withDeckAction_map_hom {X Y : (CyclicCover r)ᵒᵖ ⥤ C} (f : X ⟶ Y) :
    ((withDeckAction r).map f).hom = f := rfl

/-- Forgetting the deck action recovers the original diagram. -/
@[simp]
lemma withDeckAction_comp_forget :
    withDeckAction (C := C) r ⋙ Action.forget _ _ = 𝟭 _ := rfl

end CyclicCover

namespace ConnesCyclicObject

variable (r : ℕ) [NeZero r]

/-- The `r`-fold subdivision of cyclic objects by precomposition with `Λᵣ ⥤ Λ`. -/
@[expose]
def subdivision : ConnesCyclicObject C ⥤ ((CyclicCover r)ᵒᵖ ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj (CyclicCover.subdivision r).op

@[simp]
lemma subdivision_obj_obj (X : ConnesCyclicObject C) (a : (CyclicCover r)ᵒᵖ) :
    ((subdivision r).obj X).obj a =
      X.obj ((CyclicCover.subdivision r).op.obj a) := rfl

@[simp]
lemma subdivision_obj_map (X : ConnesCyclicObject C)
    {a b : (CyclicCover r)ᵒᵖ} (f : a ⟶ b) :
    ((subdivision r).obj X).map f =
      X.map ((CyclicCover.subdivision r).op.map f) := rfl

@[simp]
lemma subdivision_map_app {X Y : ConnesCyclicObject C}
    (f : X ⟶ Y) (a : (CyclicCover r)ᵒᵖ) :
    ((subdivision r).map f).app a =
      f.app ((CyclicCover.subdivision r).op.obj a) := rfl

/-- One block rotation on the subdivision, induced by the deck generator. -/
@[expose]
def rotation (X : ConnesCyclicObject C) : (subdivision r).obj X ⟶ (subdivision r).obj X :=
  whiskerRight (NatTrans.op (CyclicCover.deck r)) ((subdivision r).obj X)

@[simp]
lemma rotation_app (X : ConnesCyclicObject C) (a : (CyclicCover r)ᵒᵖ) :
    (rotation r X).app a = X.map ((CyclicCover.subdivision r).map
      ((CyclicCover.deck r).app a.unop)).op := rfl

/-- The standard generator of the deck action acts by block rotation. -/
lemma withDeckAction_obj_ρ_ofAdd_one (X : ConnesCyclicObject C) :
    ((CyclicCover.withDeckAction r).obj ((subdivision r).obj X)).ρ (.ofAdd 1) =
      End.of (rotation r X) := by
  rw [CyclicCover.withDeckAction_obj_ρ, toAdd_ofAdd, CyclicCover.deckZMod_one]
  rfl

/-- Rotating the blocks `r` times is the identity. -/
@[simp]
lemma rotation_pow (X : ConnesCyclicObject C) : End.of (rotation r X) ^ r = 1 := by
  rw [← withDeckAction_obj_ρ_ofAdd_one]
  -- The underlying object of the action is the subdivided diagram.
  let ρ := ((CyclicCover.withDeckAction r).obj ((subdivision r).obj X)).ρ
  change ρ (.ofAdd 1) ^ r = 1
  rw [← map_pow, Multiplicative.ofAdd_one_pow, map_one]

/-- Morphisms of cyclic objects induce maps commuting with rotation. -/
@[reassoc]
lemma rotation_naturality {X Y : ConnesCyclicObject C} (f : X ⟶ Y) :
    rotation r X ≫ (subdivision r).map f = (subdivision r).map f ≫ rotation r Y := by
  ext a
  exact f.naturality ((CyclicCover.subdivision r).map ((CyclicCover.deck r).app a.unop)).op

/-- Restrict the subdivision to the simplex category. -/
@[expose]
def simplicialSubdivision : ConnesCyclicObject C ⥤ SimplicialObject C :=
  subdivision r ⋙ (Functor.whiskeringLeft _ _ C).obj (CyclicCover.fromSimplex r).op

@[simp]
lemma simplicialSubdivision_obj_obj (X : ConnesCyclicObject C) (a : SimplexCategoryᵒᵖ) :
    ((simplicialSubdivision r).obj X).obj a =
      X.obj (((CyclicCover.fromSimplex r) ⋙ CyclicCover.subdivision r).op.obj a) := rfl

@[simp]
lemma simplicialSubdivision_obj_map (X : ConnesCyclicObject C)
    {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    ((simplicialSubdivision r).obj X).map f =
      X.map (((CyclicCover.fromSimplex r) ⋙ CyclicCover.subdivision r).op.map f) := rfl

@[simp]
lemma simplicialSubdivision_map_app {X Y : ConnesCyclicObject C}
    (f : X ⟶ Y) (a : SimplexCategoryᵒᵖ) :
    ((simplicialSubdivision r).map f).app a =
      f.app (((CyclicCover.fromSimplex r) ⋙ CyclicCover.subdivision r).op.obj a) := rfl

/-- Subdividing and then restricting agrees with the ordinary `r`-fold simplicial
subdivision of the underlying simplicial object. -/
lemma simplicialSubdivision_eq :
    simplicialSubdivision (C := C) r =
      toSimplicial C ⋙ (Functor.whiskeringLeft _ _ C).obj (simplexSubdivision r).op :=
  congrArg (fun F : SimplexCategory ⥤ CyclicCategory ↦ (Functor.whiskeringLeft _ _ C).obj F.op)
    (CyclicCover.fromSimplex_comp_subdivision r)

/-- The subdivided simplicial object with the action of the cyclic group of order `r`. -/
@[expose]
def subdivisionWithAction :
    ConnesCyclicObject C ⥤ Action (SimplicialObject C) (Multiplicative (ZMod r)) :=
  subdivision r ⋙ CyclicCover.withDeckAction r ⋙
    ((Functor.whiskeringLeft _ _ C).obj (CyclicCover.fromSimplex r).op).mapAction _

/-- The simplicial object underlying the subdivision with its action. -/
@[simp]
lemma subdivisionWithAction_obj_V (X : ConnesCyclicObject C) :
    ((subdivisionWithAction r).obj X).V = (simplicialSubdivision r).obj X := rfl

/-- On morphisms, the subdivision with its action is simplicial subdivision. -/
@[simp]
lemma subdivisionWithAction_map_hom {X Y : ConnesCyclicObject C} (f : X ⟶ Y) :
    ((subdivisionWithAction r).map f).hom = (simplicialSubdivision r).map f := rfl

/-- Forgetting the cyclic group action recovers simplicial subdivision. -/
@[simp]
lemma subdivisionWithAction_comp_forget :
    subdivisionWithAction (C := C) r ⋙ Action.forget _ _ = simplicialSubdivision r := rfl

/-- The simplicial action of any element is restriction of its deck transformation. -/
@[simp↓]
lemma subdivisionWithAction_obj_ρ (X : ConnesCyclicObject C) (k : Multiplicative (ZMod r)) :
    (((subdivisionWithAction r).obj X).ρ k).asHom =
      whiskerLeft (CyclicCover.fromSimplex r).op
        (whiskerRight (NatTrans.op (CyclicCover.deckZMod r k.toAdd)) ((subdivision r).obj X)) :=
  rfl

/-- The simplicial action of the generator is the restriction of the rotation. -/
lemma subdivisionWithAction_obj_ρ_ofAdd_one (X : ConnesCyclicObject C) :
    (((subdivisionWithAction r).obj X).ρ (.ofAdd 1)).asHom =
      whiskerLeft (CyclicCover.fromSimplex r).op (rotation r X) := by
  exact congrArg (fun e ↦ whiskerLeft (CyclicCover.fromSimplex r).op (End.asHom e))
    (withDeckAction_obj_ρ_ofAdd_one r X)

/-- Subdivision with its cyclic action commutes with postcomposition by any functor. -/
lemma subdivisionWithAction_comp_whiskering (F : C ⥤ D) :
    subdivisionWithAction r ⋙ ((SimplicialObject.whiskering C D).obj F).mapAction _ =
      (whiskering C D).obj F ⋙ subdivisionWithAction r := rfl

/-- The projection of a subdivision to the original simplicial object by restriction
to the `j`-th block. -/
@[expose]
def blockProjection (j : Fin r) : simplicialSubdivision (C := C) r ⟶ toSimplicial C :=
  (whiskeringLeft _ _ C).map (NatTrans.op (CyclicCover.blockInclusion r j))

@[simp]
lemma blockProjection_app_app (j : Fin r) (X : ConnesCyclicObject C) (a : SimplexCategoryᵒᵖ) :
    ((blockProjection r j).app X).app a =
      X.map ((CyclicCover.blockInclusion r j).app a.unop).op := rfl

/-- The deck action permutes the projections to the blocks by addition modulo `r`. -/
lemma subdivisionWithAction_obj_ρ_comp_blockProjection (X : ConnesCyclicObject C) (j k : Fin r) :
    (((subdivisionWithAction r).obj X).ρ (.ofAdd k.val)).asHom ≫
      (blockProjection r j).app X = (blockProjection r (j + k)).app X := by
  ext a
  have h := congrArg (fun f ↦ X.map (Quiver.Hom.op f))
    (CyclicCover.blockInclusion_comp_deckZMod r a.unop j k)
  rw [op_comp, Functor.map_comp] at h
  exact h

end ConnesCyclicObject

end TauCeti
