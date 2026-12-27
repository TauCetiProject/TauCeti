/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Pi
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Restrict
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.PseudofunctorMap
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Stack

/-!
# The pseudofunctor of lifts of a torsor

Let `φ : B ⟶ D` be a homomorphism of sheaves of groups on a site `(C, J)` and `P` a `D`-torsor.
The lifts of `P` along `φ` form a pseudofunctor `Torsor.liftingPseudofunctor φ P` on `C`: over
`U`, a lift is a torsor `Q` under the restriction of `B` to the slice site over `U` with an
isomorphism from its extension along `φ` to the restriction of `P`, and lifts pull back by
restriction. It is the carrier of the lifting gerbe of `P`.

We define it as the 2-fibre product `TauCeti.Stack.twoFiberProduct` of the map of stacks of
torsors `torsorPseudofunctorMap φ` with the section `Torsor.toTorsorPseudofunctor P` of the stack
of `D`-torsors given by `P` (Giraud, IV.2.5.1). Its unit and composition isomorphisms are those of
the stack of `B`-torsors on the first component, and the 2-fibre product is a stack when the
stacks of torsors are (`Torsor.isStack_liftingPseudofunctor`). The fibres and pullbacks are those
of the groupoids of lifts `Torsor.LiftingFiber`:

* `Torsor.liftingFiberEquiv φ P U` identifies the fibre over `U` with the groupoid of lifts
  `Torsor.LiftingFiber` of the restriction of `P` along the restriction of `φ`;
* `Torsor.liftingFiberEquivRestrictIso φ P a` identifies, through these equivalences, the pullback
  along `a : V ⟶ U` with the restriction of lifts `Torsor.LiftingFiber.restrict` along
  `Over.map a`.

Defining the pseudofunctor as the 2-fibre product, rather than building its unit and composition
isomorphisms on the groupoids of lifts, gives its coherence conditions and its descent properties
from those of the 2-fibre product.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.liftingPseudofunctor`: the pseudofunctor of lifts of `P` along `φ`.
* `CategoryTheory.Sheaf.Torsor.liftingFiberEquiv`: its fibres are the groupoids of lifts.
* `CategoryTheory.Sheaf.Torsor.liftingFiberEquivRestrictIso`: its pullbacks are the restrictions of
  lifts.
* `CategoryTheory.Sheaf.Torsor.isStack_liftingPseudofunctor`: it is a stack.
* `CategoryTheory.Sheaf.Torsor.nonempty_liftingPseudofunctor_obj_iff`: the fibre over `U` is
  nonempty exactly when the class of the restriction of `P` to `U` comes from a torsor under `B`.
* `CategoryTheory.Sheaf.Torsor.nonempty_liftingPseudofunctor_obj_iff_of_subsingleton`:
  when all torsors under the restriction of `B` to `U` are trivial, the fibre over `U` is nonempty
  exactly when the restriction of `P` to `U` is trivial.

For an isomorphism `φ`, each fibre is equivalent to the fibre of the terminal pseudofunctor, by the
stability of equivalences under 2-base change.

## References

* J. Giraud, *Cohomologie non abélienne*, Chapitre IV, §2.5.
* J. S. Milne, *Étale Cohomology*, IV §2, p. 9.
-/

public noncomputable section

universe w v u

namespace CategoryTheory.Sheaf.Torsor

open Opposite Bicategory Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Pseudofunctor

variable [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  {B D : Sheaf J GrpCat.{w}} (φ : B ⟶ D) (P : Torsor D)

/-- **The pseudofunctor of lifts of a torsor** `P` along a homomorphism `φ : B ⟶ D` of sheaves of
groups: the 2-fibre product of the map of stacks of torsors induced by `φ` with the section of the
stack of `D`-torsors given by `P`. Its fibre over `U` is the groupoid of lifts of the restriction
of `P` to the slice site over `U` (`Torsor.liftingFiberEquiv`), and its pullbacks are the
restrictions of lifts (`Torsor.liftingFiberEquivRestrictIso`). -/
abbrev liftingPseudofunctor :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max u v w, max u v (w + 1)} :=
  TauCeti.Stack.twoFiberProduct.{max u v (w + 1), max u v w} (torsorPseudofunctorMap φ)
    P.toTorsorPseudofunctor

/-- The fibre over `U` of the pseudofunctor of lifts of `P` along `φ` is the groupoid of lifts of
the restriction of `P` to the slice site over `U` along the restriction of `φ`. The functor sends a
lift `(Q, α)` to the object `(Q, α)` of the 2-fibre product.

The body is exposed so that the lemmas below can state the values of the equivalence on structure
isomorphisms and on morphisms, and those of its unit and counit: the two sides of these equalities
have the same type only because the equivalence keeps the underlying torsors by definition. -/
@[expose] def liftingFiberEquiv (U : C) :
    LiftingFiber ((J.overPullback GrpCat.{w} U).map φ) (P.restrict (J.over U) (Over.forget U)) ≌
      (liftingPseudofunctor φ P).obj (.mk (op U)) :=
  -- The equivalence is given by its fields, rather than by `Equivalence.mk`, so that the unit and
  -- counit are the identities below.
  { functor :=
      { obj L := (⟨L.left, default, @asIso _ _ _ _ L.hom (IsGroupoid.all_isIso _)⟩ :
          CategoricalPullback _ _)
        -- The structure isomorphisms of the 2-fibre product and of the lift are only
        -- definitionally equal, so the compatibility is elaborated after the objects.
        map f := ⟨f.left, 𝟙 _, by exact (CostructuredArrow.w f).trans (Category.comp_id _).symm⟩
        map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
        map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _) }
    inverse :=
      { obj x := CostructuredArrow.mk x.iso.hom
        map ψ := CostructuredArrow.homMk ψ.fst (ψ.w.trans (Category.comp_id _))
        map_id _ := CostructuredArrow.hom_ext _ _ rfl
        map_comp _ _ := CostructuredArrow.hom_ext _ _ rfl }
    -- In both isomorphisms the underlying morphisms of torsors are identities; `simp only` reduces
    -- the compatibilities to equalities of definitionally equal morphisms.
    unitIso := NatIso.ofComponents
      (fun L ↦ CostructuredArrow.isoMk (Iso.refl _) (by
        simp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom, Functor.map_id, Category.id_comp]
        rfl))
      (fun _ ↦ CostructuredArrow.hom_ext _ _ (by
        simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, CostructuredArrow.comp_left,
          CostructuredArrow.isoMk_hom_left, Iso.refl_hom, Category.comp_id, Functor.comp_map,
          Category.id_comp]
        rfl))
    counitIso := NatIso.ofComponents (fun x ↦ CategoricalPullback.mkIso (Iso.refl _)
        (eqToIso (Subsingleton.elim _ _)) (by
          rw [Iso.refl_hom, Functor.map_id, Category.id_comp]
          exact (Category.comp_id _).symm))
      (fun _ ↦ CategoricalPullback.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (Subsingleton.elim _ _))
    functor_unitIso_comp _ :=
      CategoricalPullback.hom_ext (Category.id_comp _) (Subsingleton.elim _ _) }

variable {φ P}

/-- The torsor of the object of the fibre given by a lift is the torsor of the lift. -/
@[simp]
lemma liftingFiberEquiv_functor_obj_fst {U : C}
    (L : LiftingFiber ((J.overPullback GrpCat.{w} U).map φ)
      (P.restrict (J.over U) (Over.forget U))) :
    ((liftingFiberEquiv φ P U).functor.obj L).fst = L.left :=
  (rfl)

/-- The structure isomorphism of the object of the fibre given by a lift is the structure
isomorphism of the lift. -/
@[simp]
lemma liftingFiberEquiv_functor_obj_iso_hom {U : C}
    (L : LiftingFiber ((J.overPullback GrpCat.{w} U).map φ)
      (P.restrict (J.over U) (Over.forget U))) :
    ((liftingFiberEquiv φ P U).functor.obj L).iso.hom = L.hom :=
  (rfl)

/-- The morphism of torsors of the morphism of the fibre given by a morphism of lifts is the
morphism of torsors of the morphism of lifts. -/
@[simp]
lemma liftingFiberEquiv_functor_map_fst {U : C}
    {L M : LiftingFiber ((J.overPullback GrpCat.{w} U).map φ)
      (P.restrict (J.over U) (Over.forget U))} (f : L ⟶ M) :
    ((liftingFiberEquiv φ P U).functor.map f).fst = f.left :=
  (rfl)

/-- The lift given by an object of the fibre has the torsor of that object. -/
@[simp]
lemma liftingFiberEquiv_inverse_obj_left {U : C} (x : (liftingPseudofunctor φ P).obj (.mk (op U))) :
    ((liftingFiberEquiv φ P U).inverse.obj x).left = x.fst :=
  (rfl)

/-- The lift given by an object of the fibre has the structure isomorphism of that object. -/
@[simp]
lemma liftingFiberEquiv_inverse_obj_hom {U : C} (x : (liftingPseudofunctor φ P).obj (.mk (op U))) :
    ((liftingFiberEquiv φ P U).inverse.obj x).hom = x.iso.hom :=
  (rfl)

/-- The morphism of lifts given by a morphism of the fibre has the morphism of torsors of that
morphism. -/
@[simp]
lemma liftingFiberEquiv_inverse_map_left {U : C}
    {x y : (liftingPseudofunctor φ P).obj (.mk (op U))} (ψ : x ⟶ y) :
    ((liftingFiberEquiv φ P U).inverse.map ψ).left = ψ.fst :=
  (rfl)

/-- The unit of `liftingFiberEquiv` is the identity on the torsors. -/
@[simp]
lemma liftingFiberEquiv_unitIso_hom_app_left {U : C}
    (L : LiftingFiber ((J.overPullback GrpCat.{w} U).map φ)
      (P.restrict (J.over U) (Over.forget U))) :
    ((liftingFiberEquiv φ P U).unitIso.hom.app L).left = 𝟙 L.left :=
  (rfl)

/-- The inverse of the unit of `liftingFiberEquiv` is the identity on the torsors. -/
@[simp]
lemma liftingFiberEquiv_unitIso_inv_app_left {U : C}
    (L : LiftingFiber ((J.overPullback GrpCat.{w} U).map φ)
      (P.restrict (J.over U) (Over.forget U))) :
    ((liftingFiberEquiv φ P U).unitIso.inv.app L).left = 𝟙 L.left :=
  (rfl)

/-- The counit of `liftingFiberEquiv` is the identity on the torsors. -/
@[simp]
lemma liftingFiberEquiv_counitIso_hom_app_fst {U : C}
    (x : (liftingPseudofunctor φ P).obj (.mk (op U))) :
    ((liftingFiberEquiv φ P U).counitIso.hom.app x).fst = 𝟙 x.fst :=
  (rfl)

/-- The inverse of the counit of `liftingFiberEquiv` is the identity on the torsors. -/
@[simp]
lemma liftingFiberEquiv_counitIso_inv_app_fst {U : C}
    (x : (liftingPseudofunctor φ P).obj (.mk (op U))) :
    ((liftingFiberEquiv φ P U).counitIso.inv.app x).fst = 𝟙 x.fst :=
  (rfl)

variable (φ P)

/-- **The pullbacks of the pseudofunctor of lifts are the restrictions of lifts.** Through the
equivalences `liftingFiberEquiv` of the fibres with the groupoids of lifts, the pullback along
`a : V ⟶ U` is the restriction of lifts `LiftingFiber.restrict` along `Over.map a`; the torsors are
the same and the isomorphism is the identity on them
(`liftingFiberEquivRestrictIso_hom_app_fst`). -/
def liftingFiberEquivRestrictIso {U V : C} (a : V ⟶ U) :
    LiftingFiber.restrict (J.over V) (Over.map a) ((J.overPullback GrpCat.{w} U).map φ)
        (P.restrict (J.over U) (Over.forget U)) ⋙ (liftingFiberEquiv φ P V).functor ≅
      (liftingFiberEquiv φ P U).functor ⋙ ((liftingPseudofunctor φ P).map a.op.toLoc).toFunctor :=
  NatIso.ofComponents (fun L ↦ CategoricalPullback.mkIso (Iso.refl _)
      (eqToIso (Subsingleton.elim _ _)) (by
        -- Both structure isomorphisms are the comparison `mapRestrictCanonicalIso` followed by the
        -- restriction of the structure isomorphism of the lift, up to identities. The restriction
        -- to `V` of the restriction of `P` to `U` is only definitionally the restriction of `P` to
        -- `V`, so the goal does not typecheck without unfolding these restrictions and `rw` fails:
        -- the formulas for the two sides are applied by unification.
        refine (congrArg (· ≫ _) (Functor.map_id _ _)).trans ((Category.id_comp _).trans ?_)
        refine (congrArg Iso.hom (TauCeti.Stack.twoFiberProduct.map_obj_iso' _ _ a.op.toLoc
          ((liftingFiberEquiv φ P U).functor.obj L))).trans
            ((TauCeti.Stack.twoFiberProduct.mapIso_hom _ _ a.op _).trans ?_)
        refine (congrArg₂ (· ≫ ·)
          (torsorPseudofunctorMap_naturality_hom_toNatTrans_app φ a.op.toLoc L.left)
          (congrArg (_ ≫ ·) (P.toTorsorPseudofunctor_naturality_inv_toNatTrans_app a.op.toLoc
            _))).trans ((Category.assoc _ _ _).symm.trans ?_)
        exact congrArg₂ (· ≫ ·) (LiftingFiber.restrict_obj_hom (J.over V) (Over.map a) L).symm
          (P.toTorsorPseudofunctor_app_toFunctor_map (.mk (op V)) _).symm))
    (fun _ ↦ CategoricalPullback.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Subsingleton.elim _ _))

/-- The isomorphism `liftingFiberEquivRestrictIso` is the identity on the torsors. -/
@[simp]
lemma liftingFiberEquivRestrictIso_hom_app_fst {U V : C} (a : V ⟶ U)
    (L : LiftingFiber ((J.overPullback GrpCat.{w} U).map φ)
      (P.restrict (J.over U) (Over.forget U))) :
    ((liftingFiberEquivRestrictIso φ P a).hom.app L).fst = 𝟙 _ :=
  (rfl)

/-- The inverse of the isomorphism `liftingFiberEquivRestrictIso` is the identity on the torsors. -/
@[simp]
lemma liftingFiberEquivRestrictIso_inv_app_fst {U V : C} (a : V ⟶ U)
    (L : LiftingFiber ((J.overPullback GrpCat.{w} U).map φ)
      (P.restrict (J.over U) (Over.forget U))) :
    ((liftingFiberEquivRestrictIso φ P a).inv.app L).fst = 𝟙 _ :=
  (rfl)

-- Lifts along an isomorphism `φ` are unique: each fibre of the pseudofunctor of lifts is equivalent
-- to the fibre of the terminal pseudofunctor, which has one object and one morphism. This is
-- 2-base change of the equivalences `isEquivalence_torsorPseudofunctorMap_app`.
example [IsIso φ] (U : LocallyDiscrete Cᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.snd.{max u v (w + 1), max u v w} (torsorPseudofunctorMap φ)
      P.toTorsorPseudofunctor).app U).toFunctor.IsEquivalence :=
  inferInstance

/-- The fibre over `U` of the pseudofunctor of lifts of `P` along `φ` is nonempty exactly when the
class of the restriction of `P` to the slice site over `U` is in the image of the classes of torsors
under the restriction of `B`. -/
theorem nonempty_liftingPseudofunctor_obj_iff (U : C) :
    Nonempty ((liftingPseudofunctor φ P).obj (.mk (op U))) ↔
      NonabelianH1.mk (P.restrict (J.over U) (Over.forget U)) ∈
        Set.range (NonabelianH1.map ((J.overPullback GrpCat.{w} U).map φ)) :=
  let e := liftingFiberEquiv φ P U
  Iff.trans ⟨Nonempty.map e.inverse.obj, Nonempty.map e.functor.obj⟩ (LiftingFiber.nonempty_iff _ _)

/-- **Lifts along a sheaf of groups with trivial torsors.** If every torsor under the restriction of
`B` to the slice site over `U` is trivial, for instance if every group of sections of `B` is
trivial, the fibre over `U` of the pseudofunctor of lifts of `P` is nonempty exactly when the
restriction of `P` to the slice site over `U` is trivial. -/
theorem nonempty_liftingPseudofunctor_obj_iff_of_subsingleton (U : C)
    [Subsingleton (NonabelianH1 (B.over U))] :
    Nonempty ((liftingPseudofunctor φ P).obj (.mk (op U))) ↔
      Nonempty (Torsor.trivial (D.over U) ≅ P.restrict (J.over U) (Over.forget U)) :=
  let e := liftingFiberEquiv φ P U
  Iff.trans ⟨Nonempty.map e.inverse.obj, Nonempty.map e.functor.obj⟩
    (LiftingFiber.nonempty_iff_of_subsingleton _ _)

-- The torsors under a sheaf of trivial groups are trivial on every slice site.
example [∀ X, Subsingleton (B.obj.obj X)] (U : C) :
    Nonempty ((liftingPseudofunctor φ P).obj (.mk (op U))) ↔
      Nonempty (Torsor.trivial (D.over U) ≅ P.restrict (J.over U) (Over.forget U)) :=
  have (X : (Over U)ᵒᵖ) : Subsingleton ((B.over U).obj.obj X) :=
    inferInstanceAs (Subsingleton (B.obj.obj (op X.unop.left)))
  nonempty_liftingPseudofunctor_obj_iff_of_subsingleton φ P U

end Pseudofunctor

/-- **The lifts of a torsor form a stack**: the 2-fibre product of the stacks of torsors under `B`
and the terminal stack over the stack of `D`-torsors is a stack. The universe bound is that of
`isStack_torsorPseudofunctor`. -/
theorem isStack_liftingPseudofunctor
    [∀ V : C, HasWeakSheafify (J.over V) (Type (max u v w))]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type (max u v w))]
    {B D : Sheaf J GrpCat.{max u v w}} (φ : B ⟶ D) (P : Torsor D) :
    (liftingPseudofunctor φ P).IsStack J :=
  have := isStack_torsorPseudofunctor B
  have := isStack_torsorPseudofunctor D
  TauCeti.Stack.twoFiberProduct.isStack _ _

end CategoryTheory.Sheaf.Torsor
