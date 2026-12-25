/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Basic
public import TauCeti.AlgebraicTopology.CyclicCategory.Deck
public import TauCeti.AlgebraicTopology.CyclicCategory.SimplexSubdivision
import Mathlib.Tactic.Ring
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

/-- The deck action on the identity functor of `Λᵣᵒᵖ`.
Taking opposites reverses composition, as required by multiplication in `End`. -/
@[expose]
def indexAction (r : ℕ) :
    Action ((CyclicCover r)ᵒᵖ ⥤ (CyclicCover r)ᵒᵖ) (Multiplicative (ZMod r)) where
  V := (𝟭 (CyclicCover r)).op
  ρ :=
    { toFun k := End.of (NatTrans.op (deckZMod r k.toAdd))
      map_one' := by
        rw [toAdd_one, deckZMod_zero, NatTrans.op_id]
        rfl
      map_mul' i j := by
        rw [toAdd_mul, deckZMod_add, NatTrans.op_comp]
        rfl }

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

variable (r : ℕ) [NeZero r]

open ParacyclicCategory

/-- Include one summand of a subdivided ordinal in the cyclic category. -/
@[expose]
def blockInclusion (j : Fin r) :
    CyclicCategory.fromSimplex ⟶ fromSimplex r ⋙ subdivision r where
  app a := CyclicCategory.fromSimplex.map ((simplexSubdivision.blockInclusion r j).app a)
  naturality a b f := by
    have h : (fromSimplex r ⋙ subdivision r).map f =
        CyclicCategory.fromSimplex.map ((simplexSubdivision r).map f) :=
      congrArg toCyclic.map (fromSimplex_map_simplexSubdivision_map r f).symm
    erw [h, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg CyclicCategory.fromSimplex.map
      ((simplexSubdivision.blockInclusion r j).naturality f)

/-- Deck translation by `k` periods carries block `j` to block `j + k`. -/
lemma blockInclusion_comp_deckZMod (a : SimplexCategory) (j k : Fin r) :
    (blockInclusion r j).app a ≫ (subdivision r).map
      ((deckZMod r (k.val : ZMod r)).app ((fromSimplex r).obj a)) =
    (blockInclusion r (j + k)).app a := by
  -- Choose the lift of k for which the translated block lies in the first period.
  have hk : (↑(((j + k).val : ℤ) - j.val) : ZMod r) = k.val := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Fin.val_add, ZMod.natCast_mod,
      Nat.cast_add, add_sub_cancel_left]
  rw [← hk, deckZMod_app_intCast, subdivision_map_toCover_map]
  change toCyclic.map (ParacyclicCategory.fromSimplex.map
    ((simplexSubdivision.blockInclusion r j).app a)) ≫ toCyclic.map _ =
    toCyclic.map (ParacyclicCategory.fromSimplex.map
      ((simplexSubdivision.blockInclusion r (j + k)).app a))
  erw [← Functor.map_comp]
  apply congrArg toCyclic.map
  apply hom_ext_of_le
  intro i hi
  let t : Fin (a.len + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have he (b : Fin r) :
      (ParacyclicCategory.fromSimplex.map ((simplexSubdivision.blockInclusion r b).app a)) i =
        (i : ℤ) + ((a.len : ℤ) + 1) * b.val := by
    have h := fromSimplex_map_apply ((simplexSubdivision.blockInclusion r b).app a) t
    refine h.trans ?_
    change ((Fin.cast (simplexSubdivision_obj_len_succ r a).symm
      (finProdFinEquiv (b, t))).val : ℤ) = _
    rw [Fin.val_cast, finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
  erw [ParacyclicCategory.comp_apply, subdivision_map_apply, τZPow_apply, he, he]
  rw [show ((fromSimplex r).obj a).as.len = a.len from rfl]
  ring

end CyclicCover

namespace ConnesCyclicObject

variable (r : ℕ) [NeZero r]

/-- The `r`-fold subdivision of cyclic objects by precomposition with `Λᵣ ⥤ Λ`. -/
@[expose]
def subdivision : ConnesCyclicObject C ⥤ ((CyclicCover r)ᵒᵖ ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj (CyclicCover.subdivision r).op

/-- One block rotation on the subdivision, induced by the deck generator. -/
@[expose]
def rotation (X : ConnesCyclicObject C) : (subdivision r).obj X ⟶ (subdivision r).obj X :=
  whiskerRight (NatTrans.op (CyclicCover.deck r)) ((subdivision r).obj X)

@[simp]
lemma rotation_app (X : ConnesCyclicObject C) (a : (CyclicCover r)ᵒᵖ) :
    (rotation r X).app a = X.map ((CyclicCover.subdivision r).map
      ((CyclicCover.deck r).app a.unop)).op := rfl

/-- The standard generator of the deck action acts by block rotation. -/
lemma deckAction_generator (X : ConnesCyclicObject C) :
    ((CyclicCover.withDeckAction r).obj ((subdivision r).obj X)).ρ (.ofAdd 1) =
      End.of (rotation r X) := by
  change End.of (whiskerRight (NatTrans.op (CyclicCover.deckZMod r 1))
    ((subdivision r).obj X)) = _
  rw [CyclicCover.deckZMod_one]
  rfl

/-- Rotating the blocks `r` times is the identity. -/
lemma rotation_pow (X : ConnesCyclicObject C) : End.of (rotation r X) ^ r = 1 := by
  rw [← deckAction_generator]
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

/-- Forgetting the cyclic group action recovers simplicial subdivision. -/
lemma subdivisionWithAction_comp_forget :
    subdivisionWithAction (C := C) r ⋙ Action.forget _ _ = simplicialSubdivision r := rfl

/-- The simplicial action of the generator is the restriction of the rotation. -/
lemma subdivisionWithAction_generator (X : ConnesCyclicObject C) :
    (((subdivisionWithAction r).obj X).ρ (.ofAdd 1)).asHom =
      whiskerLeft (CyclicCover.fromSimplex r).op (rotation r X) := by
  exact congrArg (fun e ↦ whiskerLeft (CyclicCover.fromSimplex r).op (End.asHom e))
    (deckAction_generator r X)

/-- Subdivision with its cyclic action commutes with postcomposition by any functor. -/
lemma subdivisionWithAction_comp_whiskering (F : C ⥤ D) :
    subdivisionWithAction r ⋙ ((SimplicialObject.whiskering C D).obj F).mapAction _ =
      (whiskering C D).obj F ⋙ subdivisionWithAction r := rfl

/-- The projection of a subdivision to the original simplicial object by restriction
to the `j`-th block. -/
@[expose]
def blockProjection (j : Fin r) : simplicialSubdivision (C := C) r ⟶ toSimplicial C :=
  (whiskeringLeft _ _ C).map (NatTrans.op (CyclicCover.blockInclusion r j))

/-- The deck action permutes the projections to the blocks by addition modulo `r`. -/
lemma action_comp_blockProjection (X : ConnesCyclicObject C) (j k : Fin r) :
    (((subdivisionWithAction r).obj X).ρ (.ofAdd k.val)).asHom ≫
      (blockProjection r j).app X = (blockProjection r (j + k)).app X := by
  ext a
  have h := congrArg (fun f ↦ X.map (Quiver.Hom.op f))
    (CyclicCover.blockInclusion_comp_deckZMod r a.unop j k)
  rw [op_comp, Functor.map_comp] at h
  exact h

end ConnesCyclicObject

end TauCeti
