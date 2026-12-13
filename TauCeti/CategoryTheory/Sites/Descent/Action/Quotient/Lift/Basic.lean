/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Cartesian

/-!
# The action of a group object on the lifts along the projection to a quotient

Let a group object `G` act on `X` in a cartesian monoidal category with a topology `J`, and let
`π : X ⟶ [X/G]` be the projection to the quotient. For an object `a` of `[X/G]` over `T`, a
*lift* of `a` is a map `x : T ⟶ X` with an isomorphism from the point of `x` to `a`
(`ModObj.actionQuotient.Lift`); through `πAppIso`, these are the objects of the fibre over `T`
of the 2-fibre product of `π` with `a`.

This file proves the torsor properties of the lifts along `π`: the sections of `G` over `T` act
on the lifts of `a` (`g • (x, e) = (g • x, e')`, where `e'` precomposes `e` with the arrow
labelled `g⁻¹`), simply transitively (`Lift.bijective_smul_prod`), compatibly with restriction
along a single map (`Lift.pullback_smul`), and every object of `[X/G]` has lifts locally
(`exists_covering_nonempty_lift`). These are the ingredients of the statement that `π` is a
`G`-torsor (Stacks, Lemma 78.22.2 (04M9) for the groupoid of the action). The functoriality of
`Lift.pullback` and the presheaf of lifts are in `Lift/Presheaf.lean`, its sheaf property is in
`Lift/Sheaf.lean` (`isSheaf_liftPresheaf`, `liftSheaf`), and its packaging as a torsor under the
sheaf of points of `G` on the slice is in `Lift/Torsor.lean` (`liftTorsor`).

## Main definitions and results

* `ModObj.actionQuotient.Lift`: the lifts of an object of `[X/G]` along `π`.
* `ModObj.actionQuotient.Lift.label`, `Lift.label_eq_iff`: the section of `G` taking one lift
  to another.
* `ModObj.actionQuotient.Lift.instMulAction`: the action of the sections of `G` on lifts, which
  is free (`IsCancelSMul`).
* `ModObj.actionQuotient.Lift.bijective_smul_prod`, `Lift.equivOfLift`: the action is simply
  transitive, so a lift identifies the sections of `G` with all lifts.
* `ModObj.actionQuotient.Lift.pullback`, `Lift.pullback_smul`: restriction of lifts is
  equivariant.
* `ModObj.actionQuotient.exists_covering_nonempty_lift`: lifts exist locally.

## References

* [Stacks Project, Lemma 78.22.2 (04M9)](https://stacks.math.columbia.edu/tag/04M9)
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory
open scoped MonObj

namespace CategoryTheory.ModObj.actionQuotient

universe v u

open TauCeti.Stack

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] {T V : C}

/-- A lift of an object `a` of `[X/G]` over `T` along the projection `π`: a map `x : T ⟶ X`
with an isomorphism from the point of `x` to `a`. -/
structure Lift (a : (actionQuotient G X J).obj (.mk (op T))) where
  /-- The map to `X`. -/
  x : T ⟶ X
  /-- The isomorphism from the point of `x` to `a`. -/
  iso : point J (G := G) x ≅ a

namespace Lift

variable {J} {a : (actionQuotient G X J).obj (.mk (op T))}

/-- Two lifts agree when their maps agree and their isomorphisms agree up to the
identification of the points. -/
theorem ext {l l' : Lift J a} (h : l.x = l'.x)
    (he : l.iso.hom = eqToHom (congrArg (point J (G := G)) h) ≫ l'.iso.hom) : l = l' := by
  obtain ⟨x, e⟩ := l
  obtain ⟨x', e'⟩ := l'
  dsimp only at h he
  subst h
  rw [eqToHom_refl, Category.id_comp] at he
  rw [Iso.ext he]

/-- Equal lifts have the same isomorphism, compared at a common point `y` of their maps. -/
theorem iso_hom_congr {l l' : Lift J a} (hl : l = l') {y : T ⟶ X} (hy : y = l.x)
    (hy' : y = l'.x) :
    eqToHom (congrArg (point J (G := G)) hy) ≫ l.iso.hom =
      eqToHom (congrArg (point J (G := G)) hy') ≫ l'.iso.hom := by
  subst hl
  rfl

/-- The section of `G` taking a lift `l` to a lift `l'`: the label of `l.iso ≪≫ l'.iso.symm`. -/
def label (l l' : Lift J a) : T ⟶ G :=
  (homEquiv J l.x l'.x (l.iso.hom ≫ l'.iso.inv)).val

theorem label_smul_x (l l' : Lift J a) : label l l' • l.x = l'.x :=
  (homEquiv J l.x l'.x (l.iso.hom ≫ l'.iso.inv)).property

/-- The sections of `G` act on lifts: `g • (x, e) = (g • x, e')`, where `e'` precomposes `e`
with the arrow labelled `g⁻¹`. -/
instance : SMul (T ⟶ G) (Lift J a) where
  smul g l := ⟨g • l.x, (smulIso J g l.x).symm ≪≫ l.iso⟩

@[simp]
theorem smul_x (g : T ⟶ G) (l : Lift J a) : (g • l).x = g • l.x :=
  (rfl)

@[simp]
theorem smul_iso (g : T ⟶ G) (l : Lift J a) : (g • l).iso = (smulIso J g l.x).symm ≪≫ l.iso :=
  (rfl)

/-- The action of the sections of `G` on the lifts of an object of `[X/G]`. -/
instance instMulAction : MulAction (T ⟶ G) (Lift J a) where
  one_smul l := by
    refine ext (_root_.one_smul (T ⟶ G) l.x) ?_
    -- `(1 • l).x` occurs in the types of the arrows, so `smul_x` cannot rewrite it; restate the
    -- goal at the point `1 • l.x`, with `smul_iso` unfolded.
    change (smulIso J 1 l.x).inv ≫ l.iso.hom = _ ≫ l.iso.hom
    congr 1
    exact hom_ext_of_homEquiv J (by simp)
  mul_smul g h l := by
    refine ext (SemigroupAction.mul_smul g h l.x) ?_
    -- As for `one_smul`: restate the goal at the points `(g * h) • l.x` and `g • h • l.x`.
    change (smulIso J (g * h) l.x).inv ≫ l.iso.hom =
      eqToHom (congrArg (point J (G := G)) (SemigroupAction.mul_smul g h l.x)) ≫
        (smulIso J g (h • l.x)).inv ≫ (smulIso J h l.x).inv ≫ l.iso.hom
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact hom_ext_of_homEquiv J (by simp [homEquiv_eqToHom J (SemigroupAction.mul_smul g h l.x)])

@[simp]
theorem label_smul (g : T ⟶ G) (l : Lift J a) : label l (g • l) = g := by
  have : l.iso.hom ≫ (g • l).iso.inv = (smulIso J g l.x).hom := by simp
  rw [label, this]
  exact homEquiv_smulIso_hom J g l.x

/-- The action of the sections of `G` on lifts is free. -/
instance : IsCancelSMul (T ⟶ G) (Lift J a) :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun g l h ↦ by
    rw [← label_smul g l, h, ← label_smul 1 l, _root_.one_smul]

@[simp]
theorem label_smul_self (l l' : Lift J a) : label l l' • l = l' := by
  refine ext (label_smul_x l l') ?_
  have key : (smulIso J (label l l') l.x).inv ≫ (l.iso.hom ≫ l'.iso.inv) =
      eqToHom (congrArg (point J (G := G)) (label_smul_x l l')) :=
    hom_ext_of_homEquiv J (by
      rw [homEquiv_comp, homEquiv_smulIso_inv, homEquiv_eqToHom J (label_smul_x l l')]
      exact mul_inv_cancel (label l l'))
  rw [← key]
  simp

/-- The label of `l` and `l'` is the unique section of `G` taking `l` to `l'`. -/
theorem label_eq_iff {l l' : Lift J a} {g : T ⟶ G} : label l l' = g ↔ g • l = l' := by
  constructor
  · rintro rfl
    exact label_smul_self l l'
  · rintro rfl
    exact label_smul g l

/-- The action of the sections of `G` on lifts is simply transitive: `(g, l) ↦ (g • l, l)` is a
bijection. -/
theorem bijective_smul_prod :
    Function.Bijective fun p : (T ⟶ G) × Lift J a ↦ (p.1 • p.2, p.2) := by
  refine ⟨fun p q h ↦ ?_, fun q ↦ ⟨(label q.2 q.1, q.2), by simp⟩⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  refine Prod.ext ?_ h₂
  calc p.1 = label p.2 (p.1 • p.2) := (label_smul _ _).symm
    _ = label q.2 (q.1 • q.2) := by rw [h₁, h₂]
    _ = q.1 := label_smul _ _

/-- A lift `l` identifies the sections of `G` with the lifts, by `g ↦ g • l`. -/
def equivOfLift (l : Lift J a) : (T ⟶ G) ≃ Lift J a where
  toFun g := g • l
  invFun l' := label l l'
  left_inv g := label_smul g l
  right_inv l' := label_smul_self l l'

@[simp]
theorem equivOfLift_apply (l : Lift J a) (g : T ⟶ G) : equivOfLift l g = g • l :=
  (rfl)

@[simp]
theorem equivOfLift_symm_apply (l l' : Lift J a) : (equivOfLift l).symm l' = label l l' :=
  (rfl)

/-- The restriction of a lift of `a` along `f : V ⟶ T`, a lift of the restriction of `a`. -/
@[expose] def pullback (f : V ⟶ T) (l : Lift J a) :
    Lift J (((actionQuotient G X J).map f.op.toLoc).toFunctor.obj a) where
  x := f ≫ l.x
  iso := (pointPullbackIso J l.x f).symm ≪≫
    ((actionQuotient G X J).map f.op.toLoc).toFunctor.mapIso l.iso

@[simp]
theorem pullback_x (f : V ⟶ T) (l : Lift J a) : (pullback f l).x = f ≫ l.x :=
  (rfl)

@[simp]
theorem pullback_iso (f : V ⟶ T) (l : Lift J a) :
    (pullback f l).iso = (pointPullbackIso J l.x f).symm ≪≫
      ((actionQuotient G X J).map f.op.toLoc).toFunctor.mapIso l.iso :=
  (rfl)

/-- Restriction of lifts is equivariant: restricting `g • l` along `f` gives `(f ≫ g)` acting
on the restriction of `l`. -/
theorem pullback_smul (f : V ⟶ T) (g : T ⟶ G) (l : Lift J a) :
    pullback f (g • l) = (f ≫ g) • pullback f l := by
  let M := ((actionQuotient G X J).map f.op.toLoc).toFunctor
  have h : f ≫ (g • l.x) = (f ≫ g) • (f ≫ l.x) := ModObj.comp_smul f g l.x
  refine ext h ?_
  have key : (pointPullbackIso J (g • l.x) f).inv ≫ M.map (smulIso J g l.x).inv ≫
      (pointPullbackIso J l.x f).hom =
        eqToHom (congrArg (point J (G := G)) h) ≫ (smulIso J (f ≫ g) (f ≫ l.x)).inv :=
    hom_ext_of_homEquiv J (by
      rw [homEquiv_pullback, homEquiv_comp, homEquiv_smulIso_inv, homEquiv_smulIso_inv,
        homEquiv_eqToHom J h, mul_one, GrpObj.comp_inv])
  -- `(pullback f (g • l)).x` occurs in the types of the arrows, so `pullback_x` and `smul_x`
  -- cannot rewrite it; restate the goal at the point `f ≫ (g • l.x)`, with `pullback_iso` and
  -- `smul_iso` unfolded.
  change (pointPullbackIso J (g • l.x) f).inv ≫ M.map ((smulIso J g l.x).inv ≫ l.iso.hom) =
    eqToHom (congrArg (point J (G := G)) h) ≫ (smulIso J (f ≫ g) (f ≫ l.x)).inv ≫
      (pointPullbackIso J l.x f).inv ≫ M.map l.iso.hom
  rw [← reassoc_of% key, Functor.map_comp, Iso.hom_inv_id_assoc]

end Lift

/-- Every object of `[X/G]` has lifts along `π` locally: they exist after restriction along the
arrows of a covering sieve. -/
theorem exists_covering_nonempty_lift (a : (actionQuotient G X J).obj (.mk (op T))) :
    ∃ R ∈ J T, ∀ ⦃V : C⦄ (f : V ⟶ T), R f →
      Nonempty (Lift J (((actionQuotient G X J).map f.op.toLoc).toFunctor.obj a)) := by
  obtain ⟨R, hR, h⟩ := (isLocallyEssSurj_π J (G := G) (X := X)).exists_covering_lift a
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨y, ⟨e⟩⟩ := h f hf
  exact ⟨⟨discreteObjEquiv V y, (πAppIso J (discreteObjEquiv V y)).symm ≪≫ e⟩⟩


end CategoryTheory.ModObj.actionQuotient
