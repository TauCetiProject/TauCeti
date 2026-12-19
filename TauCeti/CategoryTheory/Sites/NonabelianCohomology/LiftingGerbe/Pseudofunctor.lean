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
* `CategoryTheory.Sheaf.Torsor.isEquivalence_liftingPseudofunctor_snd_app`: for an isomorphism
  `φ`, each fibre is equivalent to the fibre of the terminal pseudofunctor.
* `CategoryTheory.Sheaf.Torsor.nonempty_liftingPseudofunctor_obj_iff`: for a sheaf of trivial
  groups `B`, the fibre over `U` is nonempty exactly when the restriction of `P` to `U` is trivial.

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
lift `(Q, α)` to the object `(Q, α)` of the 2-fibre product. The definition is exposed so that
its characteristic lemmas below hold by `rfl`. -/
@[expose] def liftingFiberEquiv (U : C) :
    LiftingFiber ((J.overPullback GrpCat.{w} U).map φ) (P.restrict (J.over U) (Over.forget U)) ≌
      (liftingPseudofunctor φ P).obj (.mk (op U)) :=
  Equivalence.mk
    { obj L := (⟨L.left, default, @asIso _ _ _ _ L.hom (IsGroupoid.all_isIso _)⟩ :
        CategoricalPullback _ _)
      -- The structure isomorphisms of the 2-fibre product and of the lift are only
      -- definitionally equal, so the compatibility is elaborated after the objects.
      map f := ⟨f.left, 𝟙 _, by exact (CostructuredArrow.w f).trans (Category.comp_id _).symm⟩
      map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
      map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _) }
    { obj x := CostructuredArrow.mk x.iso.hom
      map ψ := CostructuredArrow.homMk ψ.fst (ψ.w.trans (Category.comp_id _))
      map_id _ := CostructuredArrow.hom_ext _ _ rfl
      map_comp _ _ := CostructuredArrow.hom_ext _ _ rfl }
    -- In both isomorphisms the underlying morphisms of torsors are identities; `simp` reduces the
    -- compatibilities to equalities of definitionally equal morphisms.
    (NatIso.ofComponents (fun L ↦ CostructuredArrow.isoMk (Iso.refl _) (by simp; rfl))
      (fun _ ↦ CostructuredArrow.hom_ext _ _ (by simp; rfl)))
    (NatIso.ofComponents (fun x ↦ CategoricalPullback.mkIso (Iso.refl _)
      (eqToIso (Subsingleton.elim _ _)) (by
        rw [Iso.refl_hom, Functor.map_id, Category.id_comp]
        exact (Category.comp_id _).symm))
      (fun _ ↦ CategoricalPullback.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (Subsingleton.elim _ _)))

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

variable (φ P)

/-- **The pullbacks of the pseudofunctor of lifts are the restrictions of lifts.** Through the
equivalences `liftingFiberEquiv` of the fibres with the groupoids of lifts, the pullback along
`a : V ⟶ U` is the restriction of lifts `LiftingFiber.restrict` along `Over.map a`; the torsors are
the same and the isomorphism is the identity on them. The definition is exposed so that
`liftingFiberEquivRestrictIso_hom_app_fst` holds by `rfl`. -/
@[expose] def liftingFiberEquivRestrictIso {U V : C} (a : V ⟶ U) :
    LiftingFiber.restrict (J.over V) (Over.map a) ((J.overPullback GrpCat.{w} U).map φ)
        (P.restrict (J.over U) (Over.forget U)) ⋙ (liftingFiberEquiv φ P V).functor ≅
      (liftingFiberEquiv φ P U).functor ⋙ ((liftingPseudofunctor φ P).map a.op.toLoc).toFunctor :=
  -- Both structure isomorphisms are the comparison `mapRestrictCanonicalIso` followed by the
  -- restriction of the structure isomorphism of the lift, up to an identity.
  NatIso.ofComponents (fun L ↦ CategoricalPullback.mkIso (Iso.refl _)
      (eqToIso (Subsingleton.elim _ _))
      ((congrArg (· ≫ _) ((mapFunctor ((J.overPullback GrpCat.{w} V).map φ)).map_id _)).trans
        ((Category.id_comp _).trans ((congrArg (· ≫ _)
          (torsorPseudofunctorMap_naturality_hom_toNatTrans_app φ a.op.toLoc L.left)).trans
            (Category.assoc _ _ _).symm))))
    (fun _ ↦ CategoricalPullback.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Subsingleton.elim _ _))

/-- The isomorphism `liftingFiberEquivRestrictIso` is the identity on the torsors. -/
@[simp]
lemma liftingFiberEquivRestrictIso_hom_app_fst {U V : C} (a : V ⟶ U)
    (L : LiftingFiber ((J.overPullback GrpCat.{w} U).map φ)
      (P.restrict (J.over U) (Over.forget U))) :
    ((liftingFiberEquivRestrictIso φ P a).hom.app L).fst = 𝟙 _ :=
  (rfl)

/-- **Lifts along an isomorphism are unique.** For an isomorphism `φ`, the projection of each fibre
of the pseudofunctor of lifts to the fibre of the terminal pseudofunctor, which has one object
and one morphism, is an equivalence. -/
theorem isEquivalence_liftingPseudofunctor_snd_app [IsIso φ] (U : LocallyDiscrete Cᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.snd.{max u v (w + 1), max u v w} (torsorPseudofunctorMap φ)
      P.toTorsorPseudofunctor).app U).toFunctor.IsEquivalence :=
  inferInstance

/-- **Lifts along a sheaf of trivial groups.** If every group of sections of `B` is trivial, the
fibre over `U` of the pseudofunctor of lifts of `P` is nonempty exactly when the restriction of `P`
to the slice site over `U` is trivial. -/
theorem nonempty_liftingPseudofunctor_obj_iff [∀ X, Subsingleton (B.obj.obj X)] (U : C) :
    Nonempty ((liftingPseudofunctor φ P).obj (.mk (op U))) ↔
      Nonempty (Torsor.trivial (D.over U) ≅ P.restrict (J.over U) (Over.forget U)) := by
  have (X : (Over U)ᵒᵖ) : Subsingleton ((B.over U).obj.obj X) :=
    inferInstanceAs (Subsingleton (B.obj.obj (op X.unop.left)))
  -- A lift exists exactly when the class of the restriction of `P` is in the image of the classes
  -- of `B`-torsors, which is the trivial class since every `B`-torsor is trivial.
  let e := liftingFiberEquiv φ P U
  refine ⟨fun ⟨x⟩ ↦ ?_, fun h ↦ ⟨e.functor.obj ((LiftingFiber.nonempty_iff _ _).mpr ?_).some⟩⟩
  · obtain ⟨c, hc⟩ := (LiftingFiber.nonempty_iff _ _).mp ⟨e.inverse.obj x⟩
    rw [Subsingleton.elim c 1, NonabelianH1.map_one, eq_comm, NonabelianH1.mk_eq_one_iff] at hc
    exact (nonempty_trivial_iso_iff _).mpr hc
  · exact ⟨1, (NonabelianH1.map_one _).trans
      (((NonabelianH1.mk_eq_one_iff _).mpr ((nonempty_trivial_iso_iff _).mp h)).symm)⟩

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
