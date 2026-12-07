/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Path.Strict
public import TauCeti.CategoryTheory.Bicategory.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Functoriality of strict path bicategories

Every strict 2-functor `F : StrictPseudofunctor B C` between arbitrary bicategories acts on
the strict path bicategories `TauCeti.Bicategory.Paths B → TauCeti.Bicategory.Paths C`. On
1-cells it applies `Prefunctor.mapPath` to each path of generating 1-morphisms; on 2-cells
it applies `F.map₂`, conjugated by the canonical identification `F.map p.eval = (mapPath p).eval`
between evaluation before and after mapping.

The comparison isomorphisms `Quiver.Path.evalCons` and `Quiver.Path.evalComp` are preserved
by `F` up to the strictness equality transports of `F`, so the induced map preserves path
whiskering, identities, and composition strictly. This construction preserves identity strict
2-functors and composition of strict 2-functors.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; arXiv:2506.23651, Proposition 2.5.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.StrictPseudofunctor

open Bicategory Quiver
open TauCeti.Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {E : Type u₃} [Bicategory.{w₃, v₃} E]

/-- Evaluating a path in `B` and mapping by a strict 2-functor equals evaluating the mapped
path in `C`. -/
theorem map_pathEval (F : StrictPseudofunctor B C) {a b : B} (p : Path a b) :
    F.map p.eval = (F.toPrefunctor.mapPath p).eval := by
  induction p with
  | nil => exact F.map_id a
  | @cons b c p f ih =>
    cases p with
    | nil => rfl
    | cons p g => exact (F.map_comp _ _).trans (congrArg (· ≫ F.map f) ih)

private theorem evalCons_nil_hom_heq {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) :
    HEq (Path.evalCons (Path.nil : Path a a) f).hom (λ_ f).inv :=
  heq_of_eq (Path.evalCons_nil_hom f)

private theorem evalCons_cons_hom_heq {B : Type*} [Bicategory B] {a b c d : B}
    (p : Path a b) (g : b ⟶ c) (f : c ⟶ d) :
    HEq (Path.evalCons (p.cons g) f).hom (𝟙 ((p.cons g).eval ≫ f)) := by
  refine heq_of_eq ?_
  rw [Path.evalCons_cons, Iso.refl_hom]
  rfl

private theorem evalCons_hom_heq {C : Type*} [Bicategory C] {a b c : C}
    {p₁ p₂ : Path a b} (hp : p₁ = p₂) (f : b ⟶ c) :
    HEq (Path.evalCons p₁ f).hom (Path.evalCons p₂ f).hom := by
  subst hp
  rfl

private theorem evalComp_nil_hom_heq {B : Type*} [Bicategory B] {a b : B} (p : Path a b) :
    HEq (Path.evalComp p (.nil : Path b b)).hom (ρ_ p.eval).inv := by
  refine heq_of_eq ?_
  rw [Path.evalComp_nil, Iso.symm_hom]

/-- A strict 2-functor preserves the single-step evaluation comparison `Quiver.Path.evalCons`,
up to the strictness equality transports of `F`. -/
theorem map₂_evalCons_hom (F : StrictPseudofunctor B C) {a b c : B}
    (p : Path a b) (f : b ⟶ c) :
    F.map₂ (Path.evalCons p f).hom =
      eqToHom (F.map_pathEval (p.cons f)) ≫
        (Path.evalCons (F.toPrefunctor.mapPath p) (F.map f)).hom ≫
          eqToHom ((congrArg (· ≫ F.map f) (F.map_pathEval p).symm).trans
            (F.map_comp p.eval f).symm) := by
  refine eq_of_heq (HEq.trans ?_ ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm)
  cases p with
  | nil =>
    have h0 : HEq (F.map₂ (Path.evalCons (Path.nil : Path a a) f).hom) (F.map₂ (λ_ f).inv) :=
      F.toPrelaxFunctorStruct.map₂_congr_heq rfl rfl HEq.rfl HEq.rfl (evalCons_nil_hom_heq f)
    have h1 : HEq (F.map₂ (λ_ f).inv) (λ_ (F.map f)).inv := by
      rw [F.map₂_leftUnitor_inv f]
      exact comp_eqToHom_heq ..
    have h2 : HEq (Path.evalCons (Path.nil : Path (F.obj a) (F.obj a)) (F.map f)).hom
        (λ_ (F.map f)).inv := evalCons_nil_hom_heq (F.map f)
    have h3 : HEq (Path.evalCons (Path.nil : Path (F.obj a) (F.obj a)) (F.map f)).hom
        (Path.evalCons (F.toPrefunctor.mapPath (.nil : Path a a)) (F.map f)).hom :=
      evalCons_hom_heq (Prefunctor.mapPath_nil F.toPrefunctor a).symm (F.map f)
    exact h0.trans (h1.trans (h2.symm.trans h3))
  | cons p g =>
    have h0 : HEq (F.map₂ (Path.evalCons (p.cons g) f).hom)
        (F.map₂ (𝟙 ((p.cons g).eval ≫ f))) :=
      F.toPrelaxFunctorStruct.map₂_congr_heq rfl rfl HEq.rfl HEq.rfl (evalCons_cons_hom_heq p g f)
    have h1 : HEq (F.map₂ (𝟙 ((p.cons g).eval ≫ f))) (𝟙 (F.map ((p.cons g).eval ≫ f))) := by
      rw [F.map₂_id]
    have h2 : HEq (𝟙 (F.map ((p.cons g).eval ≫ f)))
        (𝟙 (((F.toPrefunctor.mapPath p).cons (F.map g)).eval ≫ F.map f)) :=
      congr_arg_heq (fun x ↦ 𝟙 x)
        ((F.map_comp _ f).trans (congrArg (· ≫ F.map f) (F.map_pathEval _)))
    have h3 : HEq (Path.evalCons ((F.toPrefunctor.mapPath p).cons (F.map g)) (F.map f)).hom
        (𝟙 (((F.toPrefunctor.mapPath p).cons (F.map g)).eval ≫ F.map f)) :=
      evalCons_cons_hom_heq (F.toPrefunctor.mapPath p) (F.map g) (F.map f)
    have h4 : HEq (Path.evalCons ((F.toPrefunctor.mapPath p).cons (F.map g)) (F.map f)).hom
        (Path.evalCons (F.toPrefunctor.mapPath (p.cons g)) (F.map f)).hom :=
      evalCons_hom_heq (Prefunctor.mapPath_cons F.toPrefunctor p g).symm (F.map f)
    exact h0.trans (h1.trans (h2.trans (h3.symm.trans h4)))

/-- A strict 2-functor preserves the inverse of `Quiver.Path.evalCons`. -/
theorem map₂_evalCons_inv (F : StrictPseudofunctor B C) {a b c : B}
    (p : Path a b) (f : b ⟶ c) :
    F.map₂ (Path.evalCons p f).inv =
      eqToHom ((F.map_comp p.eval f).trans
          (congrArg (· ≫ F.map f) (F.map_pathEval p))) ≫
        (Path.evalCons (F.toPrefunctor.mapPath p) (F.map f)).inv ≫
          eqToHom (F.map_pathEval (p.cons f)).symm :=
  F.toPrelaxFunctor.map₂_inv_eq_of_hom (Path.evalCons p f)
    (Path.evalCons (F.toPrefunctor.mapPath p) (F.map f))
    (F.map_pathEval (p.cons f)).symm
    ((F.map_comp p.eval f).trans (congrArg (· ≫ F.map f) (F.map_pathEval p)))
    (F.map₂_evalCons_hom p f)

private theorem evalComp_cons_expand (F : StrictPseudofunctor B C) {a b d e : B}
    (p : Path a b) (q : Path b d) (f : d ⟶ e) :
    HEq (F.map₂ (Path.evalComp p (q.cons f)).hom)
      (F.map₂ (Path.evalCons (p.comp q) f).hom ≫
        (eqToHom (F.map_comp (p.comp q).eval f) ≫
          F.map₂ (Path.evalComp p q).hom ▷ F.map f ≫
          eqToHom (F.map_comp (p.eval ≫ q.eval) f).symm) ≫
        F.map₂ (α_ p.eval q.eval f).hom ≫
        (eqToHom (F.map_comp p.eval (q.eval ≫ f)) ≫
          F.map p.eval ◁ F.map₂ (Path.evalCons q f).inv ≫
          eqToHom (F.map_comp p.eval (q.cons f).eval).symm)) := by
  have heq : HEq (Path.evalComp p (q.cons f)).hom
      ((Path.evalCons (p.comp q) f).hom ≫
        (Path.evalComp p q).hom ▷ f ≫
        (α_ p.eval q.eval f).hom ≫
        p.eval ◁ (Path.evalCons q f).inv) := by
    rw [Path.evalComp_cons]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rfl
  have hcomp : F.map₂ ((Path.evalCons (p.comp q) f).hom ≫
        (Path.evalComp p q).hom ▷ f ≫
        (α_ p.eval q.eval f).hom ≫
        p.eval ◁ (Path.evalCons q f).inv) =
      F.map₂ (Path.evalCons (p.comp q) f).hom ≫
        (eqToHom (F.map_comp (p.comp q).eval f) ≫
          F.map₂ (Path.evalComp p q).hom ▷ F.map f ≫
          eqToHom (F.map_comp (p.eval ≫ q.eval) f).symm) ≫
        F.map₂ (α_ p.eval q.eval f).hom ≫
        (eqToHom (F.map_comp p.eval (q.eval ≫ f)) ≫
          F.map p.eval ◁ F.map₂ (Path.evalCons q f).inv ≫
          eqToHom (F.map_comp p.eval (q.cons f).eval).symm) := by
    rw [F.map₂_comp, F.map₂_comp, F.map₂_comp, F.map₂_whisker_right, F.map₂_whisker_left]
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  exact (F.toPrelaxFunctorStruct.map₂_congr_heq rfl rfl HEq.rfl HEq.rfl heq).trans (heq_of_eq hcomp)

private theorem map₂_evalComp_hom_cons_middle (F : StrictPseudofunctor B C) {a b c d : B}
    (p : Path a b) (q : Path b c) (f : c ⟶ d)
    (ih : HEq (F.map₂ (Path.evalComp p q).hom)
      (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom) :
    HEq (F.map₂ (Path.evalCons (p.comp q) f).hom ≫
          (eqToHom (F.map_comp (p.comp q).eval f) ≫
            F.map₂ (Path.evalComp p q).hom ▷ F.map f ≫
            eqToHom (F.map_comp (p.eval ≫ q.eval) f).symm) ≫
          F.map₂ (α_ p.eval q.eval f).hom ≫
          (eqToHom (F.map_comp p.eval (q.eval ≫ f)) ≫
            F.map p.eval ◁ F.map₂ (Path.evalCons q f).inv ≫
            eqToHom (F.map_comp p.eval (q.cons f).eval).symm))
      ((Path.evalCons ((F.toPrefunctor.mapPath p).comp (F.toPrefunctor.mapPath q))
          (F.map f)).hom ≫
        (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom ▷ F.map f ≫
        (α_ (F.toPrefunctor.mapPath p).eval (F.toPrefunctor.mapPath q).eval (F.map f)).hom ≫
        (F.toPrefunctor.mapPath p).eval ◁
          (Path.evalCons (F.toPrefunctor.mapPath q) (F.map f)).inv) := by
  have he1 : HEq (F.map₂ (Path.evalCons (p.comp q) f).hom)
      (Path.evalCons ((F.toPrefunctor.mapPath p).comp (F.toPrefunctor.mapPath q))
        (F.map f)).hom := by
    rw [F.map₂_evalCons_hom]
    exact ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).trans
      (evalCons_hom_heq (F.toPrefunctor.mapPath_comp p q) (F.map f))
  have he2 : HEq (eqToHom (F.map_comp (p.comp q).eval f) ≫
        F.map₂ (Path.evalComp p q).hom ▷ F.map f ≫
        eqToHom (F.map_comp (p.eval ≫ q.eval) f).symm)
      ((Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom ▷ F.map f) :=
    ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).trans (whiskerRight_heq
      ((F.map_pathEval (p.comp q)).trans (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q)))
      ((F.map_comp p.eval q.eval).trans
        (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval q)))
      ih rfl)
  have he3 : HEq (F.map₂ (α_ p.eval q.eval f).hom)
      (α_ (F.toPrefunctor.mapPath p).eval (F.toPrefunctor.mapPath q).eval (F.map f)).hom := by
    rw [F.map₂_associator]
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
      whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans]
    exact ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).trans
      (associator_hom_heq (F.map_pathEval p) (F.map_pathEval q) rfl)
  have hinv : HEq (F.map₂ (Path.evalCons q f).inv)
      (Path.evalCons (F.toPrefunctor.mapPath q) (F.map f)).inv := by
    rw [F.map₂_evalCons_inv]
    exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have he4 : HEq (eqToHom (F.map_comp p.eval (q.eval ≫ f)) ≫
        F.map p.eval ◁ F.map₂ (Path.evalCons q f).inv ≫
        eqToHom (F.map_comp p.eval (q.cons f).eval).symm)
      ((F.toPrefunctor.mapPath p).eval ◁
        (Path.evalCons (F.toPrefunctor.mapPath q) (F.map f)).inv) :=
    ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).trans (whiskerLeft_heq (F.map_pathEval p)
      ((F.map_comp q.eval f).trans (congrArg (· ≫ F.map f) (F.map_pathEval q)))
      (F.map_pathEval (q.cons f)) hinv)
  refine heq_comp ?_ ?_ ?_ he1 (heq_comp ?_ ?_ ?_ he2 (heq_comp ?_ ?_ ?_ he3 he4))
  all_goals first
    | exact (F.map_pathEval ((p.comp q).cons f)).trans
        (congrArg (fun r => (r.cons (F.map f)).eval) (F.toPrefunctor.mapPath_comp p q))
    | exact (F.map_comp (p.comp q).eval f).trans (congrArg (· ≫ F.map f)
        ((F.map_pathEval (p.comp q)).trans (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))))
    | exact (F.map_comp (p.eval ≫ q.eval) f).trans (congrArg (· ≫ F.map f)
        ((F.map_comp p.eval q.eval).trans
          (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval q))))
    | exact (F.map_comp p.eval (q.eval ≫ f)).trans (congrArg₂ (· ≫ ·) (F.map_pathEval p)
        ((F.map_comp q.eval f).trans (congrArg (· ≫ F.map f) (F.map_pathEval q))))
    | exact (F.map_comp p.eval (q.cons f).eval).trans
        (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval (q.cons f)))

/-- A strict 2-functor preserves the concatenation evaluation comparison `Quiver.Path.evalComp`,
up to the strictness equality transports of `F`. -/
theorem map₂_evalComp_hom (F : StrictPseudofunctor B C) {a b : B} (p : Path a b) :
    ∀ {c : B} (q : Path b c),
      F.map₂ (Path.evalComp p q).hom =
        eqToHom ((F.map_pathEval (p.comp q)).trans
            (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))) ≫
          (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom ≫
            eqToHom ((congrArg₂ (· ≫ ·) (F.map_pathEval p).symm (F.map_pathEval q).symm).trans
              (F.map_comp p.eval q.eval).symm)
  | _, .nil => by
    refine eq_of_heq (HEq.trans ?_ ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm)
    have h0 : HEq (F.map₂ (Path.evalComp p (.nil : Path b b)).hom) (F.map₂ (ρ_ p.eval).inv) :=
      F.toPrelaxFunctorStruct.map₂_congr_heq rfl rfl HEq.rfl HEq.rfl (evalComp_nil_hom_heq p)
    have h1 : HEq (F.map₂ (ρ_ p.eval).inv) (ρ_ (F.map p.eval)).inv := by
      rw [F.map₂_rightUnitor_inv p.eval]
      exact comp_eqToHom_heq ..
    refine h0.trans (h1.trans
      (HEq.trans (congr_arg_heq (fun f ↦ (ρ_ f).inv) (F.map_pathEval p)) ?_))
    rw [Prefunctor.mapPath_nil]
    exact (evalComp_nil_hom_heq (F.toPrefunctor.mapPath p)).symm
  | _, .cons q f => by
    have ih : HEq (F.map₂ (Path.evalComp p q).hom)
        (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom := by
      rw [F.map₂_evalComp_hom p q]
      exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
    have hcomp_rhs : HEq
        ((Path.evalCons ((F.toPrefunctor.mapPath p).comp (F.toPrefunctor.mapPath q))
            (F.map f)).hom ≫
          (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom ▷ F.map f ≫
          (α_ (F.toPrefunctor.mapPath p).eval (F.toPrefunctor.mapPath q).eval (F.map f)).hom ≫
          (F.toPrefunctor.mapPath p).eval ◁
            (Path.evalCons (F.toPrefunctor.mapPath q) (F.map f)).inv)
        (Path.evalComp (F.toPrefunctor.mapPath p)
          (F.toPrefunctor.mapPath (q.cons f))).hom := by
      rw [Prefunctor.mapPath_cons, Path.evalComp_cons]
      simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
      rfl
    refine eq_of_heq (((evalComp_cons_expand F p q f).trans
      (map₂_evalComp_hom_cons_middle F p q f ih)).trans
      (hcomp_rhs.trans ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm))

/-- A strict 2-functor preserves the inverse of `Quiver.Path.evalComp`. -/
theorem map₂_evalComp_inv (F : StrictPseudofunctor B C) {a b c : B}
    (p : Path a b) (q : Path b c) :
    F.map₂ (Path.evalComp p q).inv =
      eqToHom ((F.map_comp p.eval q.eval).trans
          (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval q))) ≫
        (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).inv ≫
          eqToHom ((congrArg Path.eval (F.toPrefunctor.mapPath_comp p q).symm).trans
            (F.map_pathEval (p.comp q)).symm) :=
  F.toPrelaxFunctor.map₂_inv_eq_of_hom (Path.evalComp p q)
    (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q))
    ((F.map_pathEval (p.comp q)).trans
      (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))).symm
    ((F.map_comp p.eval q.eval).trans
      (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval q)))
    (F.map₂_evalComp_hom p q)

private theorem whiskerLeft_evalComp_heq (F : StrictPseudofunctor B C) {a b c : B}
    (p : Path a b) {q q' : Path b c} (θ : q.eval ⟶ q'.eval) :
    HEq (F.map₂ (Path.whiskerLeftEval p θ))
      (Path.whiskerLeftEval (F.toPrefunctor.mapPath p)
        ((eqToHom (F.map_pathEval q).symm : (F.toPrefunctor.mapPath q).eval ⟶ F.map q.eval) ≫
          F.map₂ θ ≫
          (eqToHom (F.map_pathEval q') : F.map q'.eval ⟶ (F.toPrefunctor.mapPath q').eval))) := by
  let φ : (F.toPrefunctor.mapPath q).eval ⟶ (F.toPrefunctor.mapPath q').eval :=
    eqToHom (F.map_pathEval q).symm ≫ F.map₂ θ ≫ eqToHom (F.map_pathEval q')
  have he1 : HEq (F.map₂ (Path.evalComp p q).hom)
      (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom := by
    rw [F.map₂_evalComp_hom p q]
    exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have he2 : HEq (eqToHom (F.map_comp p.eval q.eval) ≫ F.map p.eval ◁ F.map₂ θ ≫
        eqToHom (F.map_comp p.eval q'.eval).symm)
      ((F.toPrefunctor.mapPath p).eval ◁ φ) :=
    ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).trans (whiskerLeft_heq (F.map_pathEval p)
      (F.map_pathEval q) (F.map_pathEval q')
      ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm)
  have he3 : HEq (F.map₂ (Path.evalComp p q').inv)
      (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q')).inv := by
    rw [F.map₂_evalComp_inv p q']
    exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have hlhs : F.map₂ ((Path.evalComp p q).hom ≫ p.eval ◁ θ ≫ (Path.evalComp p q').inv) =
      F.map₂ (Path.evalComp p q).hom ≫
        (eqToHom (F.map_comp p.eval q.eval) ≫ F.map p.eval ◁ F.map₂ θ ≫
          eqToHom (F.map_comp p.eval q'.eval).symm) ≫
        F.map₂ (Path.evalComp p q').inv := by
    rw [F.map₂_comp, F.map₂_comp, F.map₂_whisker_left]
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  refine (F.toPrelaxFunctorStruct.map₂_congr_heq rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (Path.whiskerLeftEval_def p θ))).trans
    ((heq_of_eq hlhs).trans ((heq_comp ?_ ?_ ?_ he1 (heq_comp ?_ ?_ ?_ he2 he3)).trans
      (heq_of_eq (Path.whiskerLeftEval_def _ φ).symm)))
  all_goals first
    | exact ((F.map_pathEval _).trans (congrArg Path.eval (F.toPrefunctor.mapPath_comp _ _)))
    | exact ((F.map_comp _ _).trans (congrArg₂ (· ≫ ·) (F.map_pathEval _) (F.map_pathEval _)))

private theorem whiskerRight_evalComp_heq (F : StrictPseudofunctor B C) {a b c : B}
    {p p' : Path a b} (θ : p.eval ⟶ p'.eval) (q : Path b c) :
    HEq (F.map₂ (Path.whiskerRightEval θ q))
      (Path.whiskerRightEval
        ((eqToHom (F.map_pathEval p).symm : (F.toPrefunctor.mapPath p).eval ⟶ F.map p.eval) ≫
          F.map₂ θ ≫
          (eqToHom (F.map_pathEval p') : F.map p'.eval ⟶ (F.toPrefunctor.mapPath p').eval))
        (F.toPrefunctor.mapPath q)) := by
  let φ : (F.toPrefunctor.mapPath p).eval ⟶ (F.toPrefunctor.mapPath p').eval :=
    eqToHom (F.map_pathEval p).symm ≫ F.map₂ θ ≫ eqToHom (F.map_pathEval p')
  have he1 : HEq (F.map₂ (Path.evalComp p q).hom)
      (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom := by
    rw [F.map₂_evalComp_hom p q]
    exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have he2 : HEq (eqToHom (F.map_comp p.eval q.eval) ≫ F.map₂ θ ▷ F.map q.eval ≫
        eqToHom (F.map_comp p'.eval q.eval).symm)
      (φ ▷ (F.toPrefunctor.mapPath q).eval) :=
    ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).trans (whiskerRight_heq (F.map_pathEval p)
      (F.map_pathEval p') ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm
      (F.map_pathEval q))
  have he3 : HEq (F.map₂ (Path.evalComp p' q).inv)
      (Path.evalComp (F.toPrefunctor.mapPath p') (F.toPrefunctor.mapPath q)).inv := by
    rw [F.map₂_evalComp_inv p' q]
    exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have hlhs : F.map₂ ((Path.evalComp p q).hom ≫ θ ▷ q.eval ≫ (Path.evalComp p' q).inv) =
      F.map₂ (Path.evalComp p q).hom ≫
        (eqToHom (F.map_comp p.eval q.eval) ≫ F.map₂ θ ▷ F.map q.eval ≫
          eqToHom (F.map_comp p'.eval q.eval).symm) ≫
        F.map₂ (Path.evalComp p' q).inv := by
    rw [F.map₂_comp, F.map₂_comp, F.map₂_whisker_right]
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  refine (F.toPrelaxFunctorStruct.map₂_congr_heq rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (Path.whiskerRightEval_def θ q))).trans
    ((heq_of_eq hlhs).trans ((heq_comp ?_ ?_ ?_ he1 (heq_comp ?_ ?_ ?_ he2 he3)).trans
      (heq_of_eq (Path.whiskerRightEval_def φ _).symm)))
  all_goals first
    | exact ((F.map_pathEval _).trans (congrArg Path.eval (F.toPrefunctor.mapPath_comp _ _)))
    | exact ((F.map_comp _ _).trans (congrArg₂ (· ≫ ·) (F.map_pathEval _) (F.map_pathEval _)))

/-- The strict 2-functor induced on strict path bicategories by any strict 2-functor
between arbitrary bicategories. Its body is exposed so object and path maps compute in
dependent 2-cell types. -/
@[expose]
def mapPaths (F : StrictPseudofunctor B C) : StrictPseudofunctor (Paths B) (Paths C) :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨F.obj a.as⟩
    map p := F.toPrefunctor.mapPath p
    map₂ {a b p q} θ :=
      ((eqToHom (F.map_pathEval p).symm : (F.toPrefunctor.mapPath p).eval ⟶ F.map p.eval) ≫
        F.map₂ θ ≫
          (eqToHom (F.map_pathEval q) : F.map q.eval ⟶ (F.toPrefunctor.mapPath q).eval) :
        (F.toPrefunctor.mapPath p).eval ⟶ (F.toPrefunctor.mapPath q).eval)
    map₂_id p := by
      simp [Paths.id₂_def, F.map₂_id]
    map₂_comp θ η := by
      simp [Paths.comp₂_def, F.map₂_comp, Category.assoc]
    map_id a := rfl
    map_comp p q := F.toPrefunctor.mapPath_comp p q
    map₂_whisker_left {a b c} p {q q'} θ := by
      dsimp only [Paths.whiskerLeft_def, Paths.comp_def, Paths.comp₂_def, Paths.eqToHom_def]
      refine eq_of_heq (HEq.trans ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)) ?_)
      exact (whiskerLeft_evalComp_heq F p θ).trans
        ((eqToHom_comp_heq _ (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))).trans
          (comp_eqToHom_heq _ (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q')).symm)).symm
    map₂_whisker_right {a b c} {p p'} θ q := by
      dsimp only [Paths.whiskerRight_def, Paths.comp_def, Paths.comp₂_def, Paths.eqToHom_def]
      refine eq_of_heq (HEq.trans ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)) ?_)
      exact (whiskerRight_evalComp_heq F θ q).trans
        ((eqToHom_comp_heq _ (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))).trans
          (comp_eqToHom_heq _ (congrArg Path.eval (F.toPrefunctor.mapPath_comp p' q)).symm)).symm }

@[simp]
theorem mapPaths_obj (F : StrictPseudofunctor B C) (a : Paths B) :
    (F.mapPaths.obj a).as = F.obj a.as := (rfl)

@[simp]
theorem mapPaths_map (F : StrictPseudofunctor B C) {a b : Paths B} (p : a ⟶ b) :
    F.mapPaths.map p = F.toPrefunctor.mapPath p := (rfl)

@[simp]
theorem mapPaths_map₂ (F : StrictPseudofunctor B C) {a b : Paths B} {p q : a ⟶ b}
    (θ : p ⟶ q) :
    F.mapPaths.map₂ θ =
      ((eqToHom (F.map_pathEval p).symm : (F.toPrefunctor.mapPath p).eval ⟶ F.map p.eval) ≫
        F.map₂ θ ≫
          (eqToHom (F.map_pathEval q) : F.map q.eval ⟶ (F.toPrefunctor.mapPath q).eval) :
        (F.toPrefunctor.mapPath p).eval ⟶ (F.toPrefunctor.mapPath q).eval) := (rfl)

/-- On 2-cells between singleton paths, `F.mapPaths` agrees directly with `F.map₂` without
any boundary transport. -/
@[simp]
theorem mapPaths_map₂_toPath (F : StrictPseudofunctor B C) {x y : B} {f g : x ⟶ y}
    (θ : f ⟶ g) :
    F.mapPaths.map₂ (a := ⟨x⟩) (b := ⟨y⟩) (f := f.toPath) (g := g.toPath) θ =
      (F.map₂ θ : (F.map f).toPath.eval ⟶ (F.map g).toPath.eval) :=
  eq_of_heq ((eqToHom_comp_heq ..).trans
        (comp_eqToHom_heq ..))

/-- The identity strict 2-functor induces the identity on path bicategories. -/
@[simp]
theorem id_mapPaths :
    (StrictPseudofunctor.id B).mapPaths = StrictPseudofunctor.id (Paths B) := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p
    exact heq_of_eq (Prefunctor.mapPath_id p)
  · intro a b p q θ
    rw [mapPaths_map₂]
    exact (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)

/-- Induced path 2-functors preserve composition of strict 2-functors. -/
@[simp]
theorem comp_mapPaths (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C E) :
    (F.comp G).mapPaths = F.mapPaths.comp G.mapPaths := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p
    exact heq_of_eq (Prefunctor.mapPath_comp_apply F.toPrefunctor G.toPrefunctor p)
  · intro a b p q θ
    rw [mapPaths_map₂]
    refine ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).trans ?_
    simp only [StrictPseudofunctor.comp, StrictlyUnitaryPseudofunctor.comp,
      Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      mapPaths_map₂]
    refine .trans ?_ ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)).symm
    exact G.toPrelaxFunctorStruct.map₂_congr_heq rfl rfl
      (heq_of_eq (F.map_pathEval p)) (heq_of_eq (F.map_pathEval q))
      ((eqToHom_comp_heq ..).trans
        (comp_eqToHom_heq ..)).symm

end CategoryTheory.StrictPseudofunctor
