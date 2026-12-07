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

private theorem evalCons_cons_hom_heq {B : Type*} [Bicategory B] {a b c d : B}
    (p : Path a b) (g : b ⟶ c) (f : c ⟶ d) :
    HEq (Path.evalCons (p.cons g) f).hom (𝟙 ((p.cons g).eval ≫ f)) := by
  rw [Path.evalCons_cons, Iso.refl_hom]
  exact congr_arg_heq (fun x ↦ 𝟙 x) (Path.eval_cons_cons p g f)

private theorem evalCons_hom_heq {C : Type*} [Bicategory C] {a b c : C}
    {p₁ p₂ : Path a b} (hp : p₁ = p₂) (f : b ⟶ c) :
    HEq (Path.evalCons p₁ f).hom (Path.evalCons p₂ f).hom := by
  subst hp
  rfl

/-- A strict 2-functor preserves the single-step evaluation comparison `Quiver.Path.evalCons`,
up to the strictness equality transports of `F`. -/
theorem map₂_evalCons_hom (F : StrictPseudofunctor B C) {a b c : B}
    (p : Path a b) (f : b ⟶ c) :
    F.map₂ (Path.evalCons p f).hom =
      eqToHom (F.map_pathEval (p.cons f)) ≫
        (Path.evalCons (F.toPrefunctor.mapPath p) (F.map f)).hom ≫
          eqToHom ((congrArg (· ≫ F.map f) (F.map_pathEval p).symm).trans
            (F.map_comp p.eval f).symm) := by
  refine (conj_eqToHom_iff_heq' ..).mpr ?_
  cases p with
  | nil =>
    have h0 : HEq (F.map₂ (Path.evalCons (Path.nil : Path a a) f).hom) (F.map₂ (λ_ f).inv) :=
      F.toPrelaxFunctorStruct.map₂_congr_heq rfl rfl HEq.rfl HEq.rfl
        (heq_of_eq (Path.evalCons_nil_hom f))
    have h1 : HEq (F.map₂ (λ_ f).inv) (λ_ (F.map f)).inv := by
      rw [F.map₂_leftUnitor_inv f]
      exact comp_eqToHom_heq ..
    have h2 : HEq (Path.evalCons (Path.nil : Path (F.obj a) (F.obj a)) (F.map f)).hom
        (λ_ (F.map f)).inv := heq_of_eq (Path.evalCons_nil_hom (F.map f))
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
    -- `p.comp (q.cons f)` is definitionally `(p.comp q).cons f` (`Quiver.Path.comp_cons`).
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
        (F.map f)).hom :=
    ((conj_eqToHom_iff_heq' ..).mp (F.map₂_evalCons_hom (p.comp q) f)).trans
      (evalCons_hom_heq (F.toPrefunctor.mapPath_comp p q) (F.map f))
  have he2 : HEq (eqToHom (F.map_comp (p.comp q).eval f) ≫
        F.map₂ (Path.evalComp p q).hom ▷ F.map f ≫
        eqToHom (F.map_comp (p.eval ≫ q.eval) f).symm)
      ((Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom ▷ F.map f) :=
    ((conj_eqToHom_iff_heq' _ _ ..).mp rfl).trans (whiskerRight_heq
      ((F.map_pathEval (p.comp q)).trans (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q)))
      ((F.map_comp p.eval q.eval).trans
        (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval q)))
      ih rfl)
  have he3 : HEq (F.map₂ (α_ p.eval q.eval f).hom)
      (α_ (F.toPrefunctor.mapPath p).eval (F.toPrefunctor.mapPath q).eval (F.map f)).hom := by
    have ha := F.map₂_associator p.eval q.eval f
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
      whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans] at ha
    exact ((conj_eqToHom_iff_heq' ..).mp ha).trans
      (associator_hom_heq (F.map_pathEval p) (F.map_pathEval q) rfl)
  have hinv : HEq (F.map₂ (Path.evalCons q f).inv)
      (Path.evalCons (F.toPrefunctor.mapPath q) (F.map f)).inv :=
    (conj_eqToHom_iff_heq' ..).mp (F.map₂_evalCons_inv q f)
  have he4 : HEq (eqToHom (F.map_comp p.eval (q.eval ≫ f)) ≫
        F.map p.eval ◁ F.map₂ (Path.evalCons q f).inv ≫
        eqToHom (F.map_comp p.eval (q.cons f).eval).symm)
      ((F.toPrefunctor.mapPath p).eval ◁
        (Path.evalCons (F.toPrefunctor.mapPath q) (F.map f)).inv) :=
    ((conj_eqToHom_iff_heq' _ _ ..).mp rfl).trans (whiskerLeft_heq (F.map_pathEval p)
      ((F.map_comp q.eval f).trans (congrArg (· ≫ F.map f) (F.map_pathEval q)))
      (F.map_pathEval (q.cons f)) hinv)
  have h0 := (F.map_pathEval ((p.comp q).cons f)).trans
    (congrArg (fun r ↦ (r.cons (F.map f)).eval) (F.toPrefunctor.mapPath_comp p q))
  have h1 := (F.map_comp (p.comp q).eval f).trans (congrArg (· ≫ F.map f)
    ((F.map_pathEval (p.comp q)).trans (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))))
  have h2 := (F.map_comp (p.eval ≫ q.eval) f).trans (congrArg (· ≫ F.map f)
    ((F.map_comp p.eval q.eval).trans (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval q))))
  have h3 := (F.map_comp p.eval (q.eval ≫ f)).trans (congrArg₂ (· ≫ ·) (F.map_pathEval p)
    ((F.map_comp q.eval f).trans (congrArg (· ≫ F.map f) (F.map_pathEval q))))
  have h4 := (F.map_comp p.eval (q.cons f).eval).trans
    (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval (q.cons f)))
  exact heq_comp h0 h1 h4 he1 (heq_comp h1 h2 h4 he2 (heq_comp h2 h3 h4 he3 he4))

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
    refine (conj_eqToHom_iff_heq' ..).mpr ?_
    have h0 : HEq (F.map₂ (Path.evalComp p (.nil : Path b b)).hom) (F.map₂ (ρ_ p.eval).inv) :=
      F.toPrelaxFunctorStruct.map₂_congr_heq rfl rfl HEq.rfl HEq.rfl
        (heq_of_eq (congrArg Iso.hom (Path.evalComp_nil p)))
    have h1 : HEq (F.map₂ (ρ_ p.eval).inv) (ρ_ (F.map p.eval)).inv := by
      rw [F.map₂_rightUnitor_inv p.eval]
      exact comp_eqToHom_heq ..
    refine h0.trans (h1.trans
      (HEq.trans (congr_arg_heq (fun f ↦ (ρ_ f).inv) (F.map_pathEval p)) ?_))
    rw [Prefunctor.mapPath_nil]
    exact (heq_of_eq (congrArg Iso.hom (Path.evalComp_nil (F.toPrefunctor.mapPath p)))).symm
  | _, .cons q f => by
    refine (conj_eqToHom_iff_heq' ..).mpr ?_
    have ih : HEq (F.map₂ (Path.evalComp p q).hom)
        (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom :=
      (conj_eqToHom_iff_heq' ..).mp (F.map₂_evalComp_hom p q)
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
      -- `(mapPath p).comp ((mapPath q).cons (F.map f))` is definitionally
      -- `((mapPath p).comp (mapPath q)).cons (F.map f)` (`Quiver.Path.comp_cons`).
      rfl
    exact ((evalComp_cons_expand F p q f).trans
      (map₂_evalComp_hom_cons_middle F p q f ih)).trans hcomp_rhs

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

/-- A strict 2-functor preserves left path whiskering `Quiver.Path.whiskerLeftEval` up to
the evaluation and concatenation equality transports of `F`. -/
theorem map₂_whiskerLeftEval (F : StrictPseudofunctor B C) {a b c : B}
    (p : Path a b) {q q' : Path b c} (θ : q.eval ⟶ q'.eval) :
    F.map₂ (Path.whiskerLeftEval p θ) =
      eqToHom ((F.map_pathEval (p.comp q)).trans
          (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))) ≫
        Path.whiskerLeftEval (F.toPrefunctor.mapPath p)
          ((eqToHom (F.map_pathEval q).symm : (F.toPrefunctor.mapPath q).eval ⟶ F.map q.eval) ≫
            F.map₂ θ ≫
            (eqToHom (F.map_pathEval q') : F.map q'.eval ⟶ (F.toPrefunctor.mapPath q').eval)) ≫
        eqToHom ((congrArg Path.eval (F.toPrefunctor.mapPath_comp p q').symm).trans
          (F.map_pathEval (p.comp q')).symm) := by
  refine (conj_eqToHom_iff_heq' ..).mpr ?_
  let φ : (F.toPrefunctor.mapPath q).eval ⟶ (F.toPrefunctor.mapPath q').eval :=
    eqToHom (F.map_pathEval q).symm ≫ F.map₂ θ ≫ eqToHom (F.map_pathEval q')
  have he1 : HEq (F.map₂ (Path.evalComp p q).hom)
      (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom :=
    (conj_eqToHom_iff_heq' ..).mp (F.map₂_evalComp_hom p q)
  have he2 : HEq (eqToHom (F.map_comp p.eval q.eval) ≫ F.map p.eval ◁ F.map₂ θ ≫
        eqToHom (F.map_comp p.eval q'.eval).symm)
      ((F.toPrefunctor.mapPath p).eval ◁ φ) :=
    ((conj_eqToHom_iff_heq' _ _ ..).mp rfl).trans
      (whiskerLeft_heq (F.map_pathEval p) (F.map_pathEval q) (F.map_pathEval q')
        ((conj_eqToHom_iff_heq' _ (F.map₂ θ) ..).mp rfl).symm)
  have he3 : HEq (F.map₂ (Path.evalComp p q').inv)
      (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q')).inv :=
    (conj_eqToHom_iff_heq' ..).mp (F.map₂_evalComp_inv p q')
  have hlhs : F.map₂ ((Path.evalComp p q).hom ≫ p.eval ◁ θ ≫ (Path.evalComp p q').inv) =
      F.map₂ (Path.evalComp p q).hom ≫
        (eqToHom (F.map_comp p.eval q.eval) ≫ F.map p.eval ◁ F.map₂ θ ≫
          eqToHom (F.map_comp p.eval q'.eval).symm) ≫
        F.map₂ (Path.evalComp p q').inv := by
    rw [F.map₂_comp, F.map₂_comp, F.map₂_whisker_left]
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  have h0 :=
    (F.map_pathEval (p.comp q)).trans (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))
  have h1 := (F.map_comp p.eval q.eval).trans
    (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval q))
  have h2 := (F.map_comp p.eval q'.eval).trans
    (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval q'))
  have h3 := (F.map_pathEval (p.comp q')).trans
    (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q'))
  exact (heq_of_eq ((congrArg F.map₂ (Path.whiskerLeftEval_def p θ)).trans hlhs)).trans
    ((heq_comp h0 h1 h3 he1 (heq_comp h1 h2 h3 he2 he3)).trans
      (heq_of_eq (Path.whiskerLeftEval_def _ φ).symm))

/-- A strict 2-functor preserves right path whiskering `Quiver.Path.whiskerRightEval` up to
the evaluation and concatenation equality transports of `F`. -/
theorem map₂_whiskerRightEval (F : StrictPseudofunctor B C) {a b c : B}
    {p p' : Path a b} (θ : p.eval ⟶ p'.eval) (q : Path b c) :
    F.map₂ (Path.whiskerRightEval θ q) =
      eqToHom ((F.map_pathEval (p.comp q)).trans
          (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))) ≫
        Path.whiskerRightEval
          ((eqToHom (F.map_pathEval p).symm : (F.toPrefunctor.mapPath p).eval ⟶ F.map p.eval) ≫
            F.map₂ θ ≫
            (eqToHom (F.map_pathEval p') : F.map p'.eval ⟶ (F.toPrefunctor.mapPath p').eval))
          (F.toPrefunctor.mapPath q) ≫
        eqToHom ((congrArg Path.eval (F.toPrefunctor.mapPath_comp p' q).symm).trans
          (F.map_pathEval (p'.comp q)).symm) := by
  refine (conj_eqToHom_iff_heq' ..).mpr ?_
  let φ : (F.toPrefunctor.mapPath p).eval ⟶ (F.toPrefunctor.mapPath p').eval :=
    eqToHom (F.map_pathEval p).symm ≫ F.map₂ θ ≫ eqToHom (F.map_pathEval p')
  have he1 : HEq (F.map₂ (Path.evalComp p q).hom)
      (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom :=
    (conj_eqToHom_iff_heq' ..).mp (F.map₂_evalComp_hom p q)
  have he2 : HEq (eqToHom (F.map_comp p.eval q.eval) ≫ F.map₂ θ ▷ F.map q.eval ≫
        eqToHom (F.map_comp p'.eval q.eval).symm)
      (φ ▷ (F.toPrefunctor.mapPath q).eval) :=
    ((conj_eqToHom_iff_heq' _ _ ..).mp rfl).trans
      (whiskerRight_heq (F.map_pathEval p) (F.map_pathEval p')
        ((conj_eqToHom_iff_heq' _ (F.map₂ θ) ..).mp rfl).symm (F.map_pathEval q))
  have he3 : HEq (F.map₂ (Path.evalComp p' q).inv)
      (Path.evalComp (F.toPrefunctor.mapPath p') (F.toPrefunctor.mapPath q)).inv :=
    (conj_eqToHom_iff_heq' ..).mp (F.map₂_evalComp_inv p' q)
  have hlhs : F.map₂ ((Path.evalComp p q).hom ≫ θ ▷ q.eval ≫ (Path.evalComp p' q).inv) =
      F.map₂ (Path.evalComp p q).hom ≫
        (eqToHom (F.map_comp p.eval q.eval) ≫ F.map₂ θ ▷ F.map q.eval ≫
          eqToHom (F.map_comp p'.eval q.eval).symm) ≫
        F.map₂ (Path.evalComp p' q).inv := by
    rw [F.map₂_comp, F.map₂_comp, F.map₂_whisker_right]
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  have h0 :=
    (F.map_pathEval (p.comp q)).trans (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))
  have h1 := (F.map_comp p.eval q.eval).trans
    (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval q))
  have h2 := (F.map_comp p'.eval q.eval).trans
    (congrArg₂ (· ≫ ·) (F.map_pathEval p') (F.map_pathEval q))
  have h3 := (F.map_pathEval (p'.comp q)).trans
    (congrArg Path.eval (F.toPrefunctor.mapPath_comp p' q))
  exact (heq_of_eq ((congrArg F.map₂ (Path.whiskerRightEval_def θ q)).trans hlhs)).trans
    ((heq_comp h0 h1 h3 he1 (heq_comp h1 h2 h3 he2 he3)).trans
      (heq_of_eq (Path.whiskerRightEval_def φ _).symm))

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
      apply eq_of_heq
      refine ((conj_eqToHom_iff_heq' _ (F.map₂ (Path.whiskerLeftEval p θ)) ..).mp rfl).trans ?_
      refine ((conj_eqToHom_iff_heq' ..).mp (F.map₂_whiskerLeftEval p θ)).trans ?_
      exact ((conj_eqToHom_iff_heq' _ _
        (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))
        (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q')).symm).mp rfl).symm
    map₂_whisker_right {a b c} {p p'} θ q := by
      dsimp only [Paths.whiskerRight_def, Paths.comp_def, Paths.comp₂_def, Paths.eqToHom_def]
      apply eq_of_heq
      refine ((conj_eqToHom_iff_heq' _ (F.map₂ (Path.whiskerRightEval θ q)) ..).mp rfl).trans ?_
      refine ((conj_eqToHom_iff_heq' ..).mp (F.map₂_whiskerRightEval θ q)).trans ?_
      exact ((conj_eqToHom_iff_heq' _ _
        (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q))
        (congrArg Path.eval (F.toPrefunctor.mapPath_comp p' q)).symm).mp rfl).symm }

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
      (F.map₂ θ : (F.map f).toPath.eval ⟶ (F.map g).toPath.eval) := by
  have h := F.mapPaths_map₂ (a := ⟨x⟩) (b := ⟨y⟩) (p := f.toPath) (q := g.toPath) θ
  have h' := (conj_eqToHom_iff_heq' (C := (F.obj x ⟶ F.obj y)) ..).mp h
  exact eq_of_heq h'

/-- The induced path 2-functor preserves left whiskering `Quiver.Path.whiskerLeftEval` up to
the path-concatenation equality transports. -/
theorem mapPaths_map₂_whiskerLeftEval (F : StrictPseudofunctor B C) {a b c : B}
    (p : Path a b) {q q' : Path b c} (θ : q.eval ⟶ q'.eval) :
    F.mapPaths.map₂ (a := ⟨a⟩) (b := ⟨c⟩)
        (f := p.comp q) (g := p.comp q') (Path.whiskerLeftEval p θ) =
      eqToHom (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q)) ≫
        Path.whiskerLeftEval (F.toPrefunctor.mapPath p)
          (F.mapPaths.map₂ (a := ⟨b⟩) (b := ⟨c⟩) (f := q) (g := q') θ) ≫
        eqToHom (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q')).symm := by
  have h := F.mapPaths.map₂_whisker_left (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) p θ
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    Paths.comp_def, Paths.comp₂_def, Paths.eqToHom_def, Paths.whiskerLeft_def] at h
  exact h

/-- The induced path 2-functor preserves right whiskering `Quiver.Path.whiskerRightEval` up to
the path-concatenation equality transports. -/
theorem mapPaths_map₂_whiskerRightEval (F : StrictPseudofunctor B C) {a b c : B}
    {p p' : Path a b} (θ : p.eval ⟶ p'.eval) (q : Path b c) :
    F.mapPaths.map₂ (a := ⟨a⟩) (b := ⟨c⟩)
        (f := p.comp q) (g := p'.comp q) (Path.whiskerRightEval θ q) =
      eqToHom (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q)) ≫
        Path.whiskerRightEval
          (F.mapPaths.map₂ (a := ⟨a⟩) (b := ⟨b⟩) (f := p) (g := p') θ)
          (F.toPrefunctor.mapPath q) ≫
        eqToHom (congrArg Path.eval (F.toPrefunctor.mapPath_comp p' q)).symm := by
  have h := F.mapPaths.map₂_whisker_right (a := ⟨a⟩) (b := ⟨b⟩) (c := ⟨c⟩) θ q
  simp only [StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    Paths.comp_def, Paths.comp₂_def, Paths.eqToHom_def, Paths.whiskerRight_def] at h
  exact h

/-- The identity strict 2-functor induces the identity on path bicategories. -/
@[simp]
theorem id_mapPaths :
    (StrictPseudofunctor.id B).mapPaths = StrictPseudofunctor.id (Paths B) := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p
    exact heq_of_eq (Prefunctor.mapPath_id p)
  · intro a b p q θ
    have h := mapPaths_map₂ (StrictPseudofunctor.id B) θ
    have h' := (conj_eqToHom_iff_heq' (C := (a.as ⟶ b.as)) ..).mp h
    exact h'

/-- Induced path 2-functors preserve composition of strict 2-functors. -/
@[simp]
theorem comp_mapPaths (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C E) :
    (F.comp G).mapPaths = F.mapPaths.comp G.mapPaths := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b p
    exact heq_of_eq (Prefunctor.mapPath_comp_apply F.toPrefunctor G.toPrefunctor p)
  · intro a b p q θ
    have hFG := (conj_eqToHom_iff_heq'
      (C := ((F.comp G).obj a.as ⟶ (F.comp G).obj b.as)) ..).mp (mapPaths_map₂ (F.comp G) θ)
    have hG := (conj_eqToHom_iff_heq'
      (C := (G.obj (F.obj a.as) ⟶ G.obj (F.obj b.as))) ..).mp
      (mapPaths_map₂ G (F.mapPaths.map₂ θ))
    have hF := (conj_eqToHom_iff_heq'
      (C := (F.obj a.as ⟶ F.obj b.as)) ..).mp (mapPaths_map₂ F θ)
    refine hFG.trans ?_
    simp only [StrictPseudofunctor.comp, StrictlyUnitaryPseudofunctor.comp,
      Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp]
    refine .trans ?_ hG.symm
    exact G.toPrelaxFunctorStruct.map₂_congr_heq rfl rfl
      (heq_of_eq (F.map_pathEval p)) (heq_of_eq (F.map_pathEval q)) hF.symm

end CategoryTheory.StrictPseudofunctor
