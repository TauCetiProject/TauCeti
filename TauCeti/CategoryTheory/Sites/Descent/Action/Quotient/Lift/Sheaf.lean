/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Lift.Presheaf
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.IsStack

import TauCeti.CategoryTheory.Bicategory.Functor.Cat

/-!
# The sheaf of lifts along the projection to a quotient

Let a group object `G` act on `X` in a cartesian monoidal category with a subcanonical topology
`J`, let `π : X ⟶ [X/G]` be the projection to the quotient, and let `a` be an object of `[X/G]`
over `T`. `Lift/Presheaf.lean` assembles the lifts of `a` along `π` into a presheaf of sets
`liftPresheaf J a` on the slice over `T`. This file proves that it is a sheaf for `J.over T`.

Separatedness comes from the simply transitive action of the sections of `G`: two lifts differ
by a section of `G`, which is trivial locally and hence trivial since `G` is a sheaf. Gluing
glues the maps to `X` in the sheaf represented by `X`, and the isomorphisms to `a` in the
prestack `[X/G]` (Mathlib's `Pseudofunctor.IsPrestack`, through
`Pseudofunctor.IsPrestack.exists_map_eq`); the glued morphism is an isomorphism because the
fibres of `[X/G]` are groupoids. Together with the action of `G` on the lifts
(`liftPresheaf_bijective_smul_prod`, `exists_covering_nonempty_liftPresheaf`) this is the
torsor property of `π` (Stacks, Lemma 78.22.2 (04M9) for the groupoid of the action);
`Lift/Torsor.lean` packages it as a torsor under the sheaf of points of `G` on the slice.

## Main definitions and results

* `ModObj.actionQuotient.Lift.ext_of_pullback`: lifts that agree locally are equal.
* `ModObj.actionQuotient.Lift.exists_pullback_eq`: a family of lifts over a covering sieve that
  is compatible under restriction glues to a lift.
* `ModObj.actionQuotient.isSheaf_liftPresheaf`, `ModObj.actionQuotient.liftSheaf`: the presheaf
  of lifts is a sheaf on the slice.

## References

* [Stacks Project, Lemma 78.22.2 (04M9)](https://stacks.math.columbia.edu/tag/04M9)
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory
open scoped MonObj

namespace CategoryTheory.ModObj.actionQuotient

universe v u

open TauCeti.Stack Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  {G X : C} [GrpObj G] [ModObj G X] (J : GrothendieckTopology C)
  [(actionCategory G X).IsPrestack J] {T Y : C}

namespace Lift

variable {J} [J.Subcanonical]

/-- Lifts whose restrictions along the arrows of a covering sieve agree are equal. -/
theorem ext_of_pullback {c : (actionQuotient G X J).obj (.mk (op T))} {R : Sieve T}
    (hR : R ∈ J T) {l l' : Lift J c}
    (h : ∀ ⦃V : C⦄ (g : V ⟶ T), R g → pullback g l = pullback g l') : l = l' := by
  rw [← label_smul_self l l']
  suffices hlabel : label l l' = 1 by rw [hlabel, _root_.one_smul]
  have hsh := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J)
    (yoneda.obj G) R hR
  refine hsh.isSeparatedFor.ext fun V g hg ↦ ?_
  -- `(yoneda.obj G).map g.op` is precomposition with `g` (`yoneda_obj_map`, by `rfl`); restate
  -- the goal in `V ⟶ G`, where the group structure of `MonObj.comp_one` lives.
  change g ≫ label l l' = g ≫ 1
  rw [MonObj.comp_one]
  refine IsCancelSMul.eq_one_of_smul (x := pullback g l) ?_
  rw [← pullback_smul, label_smul_self, h g hg]

/-- **Gluing of lifts.** A family of lifts of the restrictions of `b` along the arrows of a
covering sieve which is compatible under restriction (up to the composition isomorphisms of
`[X/G]`) is the family of restrictions of a lift of `b`. -/
theorem exists_pullback_eq {b : (actionQuotient G X J).obj (.mk (op Y))} {R : Sieve Y}
    (hR : R ∈ J Y)
    (l : ∀ ⦃V : C⦄ (g : V ⟶ Y), R g →
      Lift J (((actionQuotient G X J).map g.op.toLoc).toFunctor.obj b))
    (hl : ∀ ⦃V : C⦄ (g : V ⟶ Y) (hg : R g) ⦃W : C⦄ (h : W ⟶ V),
      (pullback h (l g hg)).map ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp'
        g.op.toLoc h.op.toLoc (h ≫ g).op.toLoc)).app b).symm = l (h ≫ g) (R.downward_closed hg h)) :
    ∃ L : Lift J b, ∀ ⦃V : C⦄ (g : V ⟶ Y) (hg : R g), pullback g L = l g hg := by
  let Q := actionQuotient G X J
  -- Glue the maps to `X`.
  let xs : Presieve.FamilyOfElements (yoneda.obj X) R.arrows := fun _ g hg ↦ (l g hg).x
  have hxs : xs.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W g h hg
    have := congrArg Lift.x (hl g hg h)
    rw [Lift.map_x, Lift.pullback_x] at this
    simpa [xs, yoneda_obj_map] using this.symm
  obtain ⟨x, hx, -⟩ := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J)
    (yoneda.obj X) R hR xs hxs
  have hx' : ∀ ⦃V : C⦄ (g : V ⟶ Y) (hg : R g), g ≫ x = (l g hg).x := fun _ g hg ↦ by
    simpa [xs, yoneda_obj_map] using hx g hg
  -- Glue the isomorphisms from the restrictions of the point of `x` to those of `b`.
  let s : ∀ ⦃V : C⦄ (g : V ⟶ Y), R g →
      ((Q.map g.op.toLoc).toFunctor.obj (point J x) ⟶ (Q.map g.op.toLoc).toFunctor.obj b) :=
    fun _ g hg ↦ (pointPullbackIso J x g).hom ≫ eqToHom (congrArg (point J (G := G)) (hx' g hg)) ≫
      (l g hg).iso.hom
  have hs : ∀ ⦃V : C⦄ (g : V ⟶ Y) (hg : R g) ⦃W : C⦄ (h : W ⟶ V) (g' : W ⟶ Y) (hg' : R g')
      (e : h ≫ g = g'), pullHom (s g hg) h g' g' e e = s g' hg' := by
    rintro V g hg W h _ hg' rfl
    -- By `hl`, `l (h ≫ g)` is the transport of the restriction of `l g`; compare their
    -- isomorphisms at the common point `(h ≫ g) ≫ x`.
    have hrhs := iso_hom_congr (hl g hg h) (y := (h ≫ g) ≫ x)
      (by rw [Category.assoc, hx' g hg, Lift.map_x, Lift.pullback_x]) (hx' (h ≫ g) hg')
    have key := mapComp'_hom_app_comp_map_pointPullbackIso_hom J (G := G) x g h (hx' g hg)
    rw [Functor.map_comp] at key
    simp only [s]
    rw [← hrhs]
    simp only [pullHom, Functor.map_comp, Category.assoc]
    refine ((reassoc_of% key) _).trans ?_
    -- The remaining sides are the isomorphism of the restricted transported lift, unfolded
    -- (`pullback_iso` and `map_iso` hold by `rfl`), up to reassociation.
    congr 2
    exact (Category.assoc _ _ _).symm
  obtain ⟨φ, hφ⟩ := Pseudofunctor.IsPrestack.exists_map_eq (J := J) hR s hs
  refine ⟨⟨x, asIso φ⟩, fun V g hg ↦ ext (hx' g hg) ?_⟩
  rw [pullback_iso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, hφ g hg]
  simp only [s, Iso.inv_hom_id_assoc]
  -- The two `eqToHom`s are between the points of `g ≫ x` and `(l g hg).x`; they differ only in
  -- the proofs of the equation, and `(pullback g _).x` is `g ≫ x` by definition.
  rfl

end Lift

/-- Restriction in the presheaf of lifts along `Over.homMk g`, transported along the composition
isomorphism of `[X/G]`, is restriction of lifts along `g`. -/
private theorem map_liftPresheaf_map_homMk (a : (actionQuotient G X J).obj (.mk (op T)))
    (U : Over T) {V : C} (g : V ⟶ U.left)
    (L : (liftPresheaf J a).obj (op U)) :
    ((liftPresheaf J a).map (Over.homMk g : Over.mk (g ≫ U.hom) ⟶ U).op L).map
      ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' U.hom.op.toLoc g.op.toLoc
        (g ≫ U.hom).op.toLoc)).app a) = Lift.pullback g L := by
  rw [liftPresheaf_map_apply]
  exact Lift.map_symm_map _ _

/-- Restricting a section of the presheaf of lifts over `g ≫ U.hom` along `h` and transporting
it to a lift of the restriction of `U.hom^* a` is the same as transporting first and then
restricting. -/
private theorem map_pullback_map_mapComp' (a : (actionQuotient G X J).obj (.mk (op T)))
    (U : Over T) {V W : C} (g : V ⟶ U.left) (h : W ⟶ V)
    (L : (liftPresheaf J a).obj (op (Over.mk (g ≫ U.hom)))) :
    (Lift.pullback h (L.map ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp'
      U.hom.op.toLoc g.op.toLoc (g ≫ U.hom).op.toLoc)).app a))).map
        ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' g.op.toLoc h.op.toLoc
          (h ≫ g).op.toLoc)).app _).symm =
      ((liftPresheaf J a).map (Over.homMk h (by simp) :
        Over.mk ((h ≫ g) ≫ U.hom) ⟶ Over.mk (g ≫ U.hom)).op L).map
          ((Cat.Hom.toNatIso ((actionQuotient G X J).mapComp' U.hom.op.toLoc (h ≫ g).op.toLoc
            ((h ≫ g) ≫ U.hom).op.toLoc)).app a) := by
  rw [liftPresheaf_map_apply]
  refine Lift.map_pullback_map h _ _ _ _ ?_ L
  have key := (actionQuotient G X J).mapComp'_hom_app_comp_map_mapComp'_hom_app U.hom.op.toLoc
    g.op.toLoc h.op.toLoc (g ≫ U.hom).op.toLoc (h ≫ g).op.toLoc ((h ≫ g) ≫ U.hom).op.toLoc rfl
    rfl (congrArg (fun k ↦ k.op.toLoc) (Category.assoc h g U.hom).symm) a
  rw [Iso.symm_hom, Iso.symm_hom]
  exact (Iso.comp_inv_eq _).2 ((Iso.eq_inv_comp _).2 key |>.trans (Category.assoc _ _ _).symm)

variable [J.Subcanonical]

/-- The presheaf of lifts of an object of `[X/G]` is a sheaf on the slice. -/
theorem isSheaf_liftPresheaf (a : (actionQuotient G X J).obj (.mk (op T))) :
    Presheaf.IsSheaf (J.over T) (liftPresheaf J a) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS x hx
  -- A covering sieve `S` of `U` in the slice is a covering sieve `R` of `U.left`. Transport the
  -- sections of `x` to lifts of the restrictions of `U.hom^* a` along the arrows of `R`, glue
  -- them by `Lift.exists_pullback_eq`, and check that the glued lift is the unique amalgamation.
  let R := Sieve.overEquiv U S
  have hR : R ∈ J U.left := (GrothendieckTopology.mem_over_iff J S).1 hS
  let e : ∀ {V : C} (g : V ⟶ U.left), _ := fun g ↦ (Cat.Hom.toNatIso
    ((actionQuotient G X J).mapComp' U.hom.op.toLoc g.op.toLoc (g ≫ U.hom).op.toLoc)).app a
  have hS' : ∀ {V : C} (g : V ⟶ U.left), R g → S (Over.homMk g : Over.mk (g ≫ U.hom) ⟶ U) :=
    fun g hg ↦ (Sieve.overEquiv_iff S g).1 hg
  obtain ⟨L, hL⟩ := Lift.exists_pullback_eq hR
    (fun _ g hg ↦ (x (Over.homMk g : Over.mk (g ≫ U.hom) ⟶ U) (hS' g hg)).map (e g))
    (fun V g hg W h ↦ (map_pullback_map_mapComp' J a U g h _).trans (congrArg (Lift.map _) (by
      rw [← hx.to_sieveCompatible]
      -- `Over.homMk h ≫ Over.homMk g` is `Over.homMk (h ≫ g)` by `rfl` (`Over.homMk_comp`), and
      -- `rw` cannot rewrite it under `x` because the membership proof depends on the arrow.
      congr 1)))
  have hLx : ∀ ⦃V : C⦄ (g : V ⟶ U.left) (hg : R g),
      (liftPresheaf J a).map (Over.homMk g : Over.mk (g ≫ U.hom) ⟶ U).op L =
        x (Over.homMk g) (hS' g hg) := fun V g hg ↦
    (congrArg (Lift.map _) (hL g hg)).trans (Lift.map_map_symm _ _)
  refine ⟨L, fun V f hf ↦ ?_, fun L' hL' ↦ ?_⟩
  · -- `f` factors through `Over.homMk f.left : Over.mk (f.left ≫ U.hom) ⟶ U` by the isomorphism
    -- `Over.mapMkIso f.left (Over.w f)` over `T`, whose underlying arrow is the identity.
    let k : V ⟶ Over.mk (f.left ≫ U.hom) := (Over.mapMkIso f.left (Over.w f)).inv
    have hfk : f = k ≫ Over.homMk f.left := by
      ext
      simp [k]
    have hg : R f.left := (Sieve.overEquiv_iff S f.left).2 (by
      rw [(Iso.inv_comp_eq _).1 hfk.symm]
      exact S.downward_closed hf _)
    calc (liftPresheaf J a).map f.op L
        = (liftPresheaf J a).map k.op
            ((liftPresheaf J a).map (Over.homMk f.left : Over.mk (f.left ≫ U.hom) ⟶ U).op L) :=
          by conv_lhs => rw [hfk, op_comp, (liftPresheaf J a).map_comp_apply (x := L)]
      _ = (liftPresheaf J a).map k.op (x _ (hS' _ hg)) := by rw [hLx _ hg]
      _ = x (k ≫ Over.homMk f.left) (S.downward_closed (hS' _ hg) k) :=
          (hx.to_sieveCompatible _ _ _).symm
      _ = x f hf := by congr 1; exact hfk.symm
  · refine Lift.ext_of_pullback hR fun V g hg ↦ ?_
    rw [← map_liftPresheaf_map_homMk J a U g L, ← map_liftPresheaf_map_homMk J a U g L',
      hL' _ (hS' g hg), hLx g hg]

/-- The sheaf of lifts of an object `a` of `[X/G]` over `T` on the slice over `T`, see
`liftPresheaf`. -/
@[expose] def liftSheaf (a : (actionQuotient G X J).obj (.mk (op T))) :
    Sheaf (J.over T) (Type v) where
  obj := liftPresheaf J a
  property := isSheaf_liftPresheaf J a

@[simp]
theorem liftSheaf_obj (a : (actionQuotient G X J).obj (.mk (op T))) :
    (liftSheaf J a).obj = liftPresheaf J a :=
  (rfl)

end CategoryTheory.ModObj.actionQuotient
