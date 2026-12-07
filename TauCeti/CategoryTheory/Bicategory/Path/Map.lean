/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Path.Strict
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

private theorem map₂_leftUnitor_inv (F : StrictPseudofunctor B C) {a b : B} (f : a ⟶ b) :
    F.map₂ (λ_ f).inv =
      (λ_ (F.map f)).inv ≫
        eqToHom (Eq.symm (by rw [F.map_comp, F.map_id] :
          F.map (𝟙 a ≫ f) = 𝟙 (F.obj a) ≫ F.map f)) := by
  have heq : F.map (𝟙 a ≫ f) = 𝟙 (F.obj a) ≫ F.map f := by rw [F.map_comp, F.map_id]
  have h : (λ_ (F.map f)).hom ≫ F.map₂ (λ_ f).inv = eqToHom heq.symm := by
    have hu := F.map₂_left_unitor f
    simp only [F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom] at hu
    rw [eqToHom_whiskerRight] at hu
    have hinv : F.map₂ (λ_ f).hom ≫ F.map₂ (λ_ f).inv = 𝟙 _ := by
      rw [← F.map₂_comp, Iso.hom_inv_id, F.map₂_id]
    rw [hu, Category.assoc] at hinv
    have hinv' := congrArg (eqToHom heq.symm ≫ ·) hinv
    simpa only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id] using hinv'
  have h' := congrArg ((λ_ (F.map f)).inv ≫ ·) h
  simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h'

private theorem map₂_rightUnitor_inv (F : StrictPseudofunctor B C) {a b : B} (f : a ⟶ b) :
    F.map₂ (ρ_ f).inv =
      (ρ_ (F.map f)).inv ≫
        eqToHom (Eq.symm (by rw [F.map_comp, F.map_id] :
          F.map (f ≫ 𝟙 b) = F.map f ≫ 𝟙 (F.obj b))) := by
  have heq : F.map (f ≫ 𝟙 b) = F.map f ≫ 𝟙 (F.obj b) := by rw [F.map_comp, F.map_id]
  have h : (ρ_ (F.map f)).hom ≫ F.map₂ (ρ_ f).inv = eqToHom heq.symm := by
    have hu := F.map₂_right_unitor f
    simp only [F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso, eqToIso.hom] at hu
    rw [whiskerLeft_eqToHom] at hu
    have hinv : F.map₂ (ρ_ f).hom ≫ F.map₂ (ρ_ f).inv = 𝟙 _ := by
      rw [← F.map₂_comp, Iso.hom_inv_id, F.map₂_id]
    rw [hu, Category.assoc] at hinv
    have hinv' := congrArg (eqToHom heq.symm ≫ ·) hinv
    simpa only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id] using hinv'
  have h' := congrArg ((ρ_ (F.map f)).inv ≫ ·) h
  simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h'

private theorem eqToHom_whiskerLeft_eqToHom {C : Type*} [Bicategory C] {a b c : C}
    {f f' : a ⟶ b} (hf : f = f') {g g' : b ⟶ c} (η : g ⟶ g') :
    eqToHom (congrArg (· ≫ g) hf.symm) ≫ f ◁ η ≫ eqToHom (congrArg (· ≫ g') hf) =
      f' ◁ η := by
  subst hf
  simp

private theorem eqToHom_whiskerRight_eqToHom {C : Type*} [Bicategory C] {a b c : C}
    {f f' : a ⟶ b} (η : f ⟶ f') {g g' : b ⟶ c} (hg : g = g') :
    eqToHom (congrArg (f ≫ ·) hg.symm) ≫ η ▷ g ≫ eqToHom (congrArg (f' ≫ ·) hg) =
      η ▷ g' := by
  subst hg
  simp

private theorem eqToHom_comp_comp_eqToHom_heq {C : Type*} [Category C]
    {x x' y y' : C} (hx : x = x') (θ : x' ⟶ y') (hy : y' = y) :
    HEq (eqToHom hx ≫ θ ≫ eqToHom hy) θ := by
  subst hx hy
  simp

private theorem id_heq_id {C : Type*} [Category C] {x y : C} (h : x = y) :
    HEq (𝟙 x) (𝟙 y) := by
  subst h
  rfl

private theorem leftUnitor_inv_heq {C : Type*} [Bicategory C] {a b : C}
    {f g : a ⟶ b} (h : f = g) : HEq (λ_ f).inv (λ_ g).inv := by
  subst h
  rfl

private theorem rightUnitor_inv_heq {C : Type*} [Bicategory C] {a b : C}
    {f g : a ⟶ b} (h : f = g) : HEq (ρ_ f).inv (ρ_ g).inv := by
  subst h
  rfl

private theorem map₂_inv_eq_of_hom (F : StrictPseudofunctor B C) {a b : B} {f g : a ⟶ b}
    (i : f ≅ g) {u v : F.obj a ⟶ F.obj b} (j : u ≅ v)
    (hu : u = F.map f) (hv : F.map g = v)
    (hhom : F.map₂ i.hom = eqToHom hu.symm ≫ j.hom ≫ eqToHom hv.symm) :
    F.map₂ i.inv = eqToHom hv ≫ j.inv ≫ eqToHom hu := by
  subst hu hv
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hhom ⊢
  calc F.map₂ i.inv
      = (j.inv ≫ F.map₂ i.hom) ≫ F.map₂ i.inv := by rw [hhom, Iso.inv_hom_id, Category.id_comp]
    _ = j.inv := by rw [Category.assoc, ← F.map₂_comp, Iso.hom_inv_id, F.map₂_id, Category.comp_id]

private theorem map₂_congr_heq (F : StrictPseudofunctor B C) {a b : B}
    {f₁ f₂ g₁ g₂ : a ⟶ b} (hf : f₁ = f₂) (hg : g₁ = g₂)
    {θ₁ : f₁ ⟶ g₁} {θ₂ : f₂ ⟶ g₂} (hθ : HEq θ₁ θ₂) :
    HEq (F.map₂ θ₁) (F.map₂ θ₂) := by
  subst hf hg
  cases hθ
  rfl

private theorem evalCons_nil_hom_heq {B : Type*} [Bicategory B] {a b : B} (f : a ⟶ b) :
    HEq (Path.evalCons (Path.nil : Path a a) f).hom (λ_ f).inv :=
  heq_of_eq (Path.evalCons_nil_hom f)

private theorem evalCons_cons_hom_heq {B : Type*} [Bicategory B] {a b c d : B}
    (p : Path a b) (g : b ⟶ c) (f : c ⟶ d) :
    HEq (Path.evalCons (p.cons g) f).hom (𝟙 ((p.cons g).eval ≫ f)) := by
  refine heq_of_eq ?_
  rw [Path.evalCons_cons, Iso.refl_hom]
  exact id_heq_id rfl |> eq_of_heq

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
  refine eq_of_heq (HEq.trans ?_ (eqToHom_comp_comp_eqToHom_heq ..).symm)
  cases p with
  | nil =>
    have h0 : HEq (F.map₂ (Path.evalCons (Path.nil : Path a a) f).hom) (F.map₂ (λ_ f).inv) :=
      map₂_congr_heq F rfl rfl (evalCons_nil_hom_heq f)
    have h1 : HEq (F.map₂ (λ_ f).inv) (λ_ (F.map f)).inv := by
      rw [F.map₂_leftUnitor_inv f]
      simpa only [eqToHom_refl, Category.id_comp] using
        eqToHom_comp_comp_eqToHom_heq (rfl : F.map f = F.map f) (λ_ (F.map f)).inv _
    have h2 : HEq (Path.evalCons (Path.nil : Path (F.obj a) (F.obj a)) (F.map f)).hom
        (λ_ (F.map f)).inv := evalCons_nil_hom_heq (F.map f)
    have h3 : HEq (Path.evalCons (Path.nil : Path (F.obj a) (F.obj a)) (F.map f)).hom
        (Path.evalCons (F.toPrefunctor.mapPath (.nil : Path a a)) (F.map f)).hom :=
      evalCons_hom_heq (Prefunctor.mapPath_nil F.toPrefunctor a).symm (F.map f)
    exact h0.trans (h1.trans (h2.symm.trans h3))
  | cons p g =>
    have h0 : HEq (F.map₂ (Path.evalCons (p.cons g) f).hom)
        (F.map₂ (𝟙 ((p.cons g).eval ≫ f))) :=
      map₂_congr_heq F rfl rfl (evalCons_cons_hom_heq p g f)
    have h1 : HEq (F.map₂ (𝟙 ((p.cons g).eval ≫ f))) (𝟙 (F.map ((p.cons g).eval ≫ f))) := by
      rw [F.map₂_id]
    have h2 : HEq (𝟙 (F.map ((p.cons g).eval ≫ f)))
        (𝟙 (((F.toPrefunctor.mapPath p).cons (F.map g)).eval ≫ F.map f)) :=
      id_heq_id ((F.map_comp _ f).trans (congrArg (· ≫ F.map f) (F.map_pathEval _)))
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
  map₂_inv_eq_of_hom F (Path.evalCons p f)
    (Path.evalCons (F.toPrefunctor.mapPath p) (F.map f))
    (F.map_pathEval (p.cons f)).symm
    ((F.map_comp p.eval f).trans (congrArg (· ≫ F.map f) (F.map_pathEval p)))
    (F.map₂_evalCons_hom p f)

private theorem comp_heq {C : Type*} [Category C] {x₁ x₂ y₁ y₂ z₁ z₂ : C}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    {f₁ : x₁ ⟶ y₁} {f₂ : x₂ ⟶ y₂} (hf : HEq f₁ f₂)
    {g₁ : y₁ ⟶ z₁} {g₂ : y₂ ⟶ z₂} (hg : HEq g₁ g₂) :
    HEq (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  subst hx hy hz; cases hf; cases hg; rfl

private theorem whiskerLeft_heq {C : Type*} [Bicategory C] {a b c : C}
    {u₁ u₂ : a ⟶ b} (hu : u₁ = u₂)
    {v₁ v₂ w₁ w₂ : b ⟶ c} (hv : v₁ = v₂) (hw : w₁ = w₂)
    {η₁ : v₁ ⟶ w₁} {η₂ : v₂ ⟶ w₂} (hη : HEq η₁ η₂) :
    HEq (u₁ ◁ η₁) (u₂ ◁ η₂) := by
  subst hu hv hw; cases hη; rfl

private theorem whiskerRight_heq {C : Type*} [Bicategory C] {a b c : C}
    {u₁ u₂ v₁ v₂ : a ⟶ b} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {η₁ : u₁ ⟶ v₁} {η₂ : u₂ ⟶ v₂} (hη : HEq η₁ η₂)
    {w₁ w₂ : b ⟶ c} (hw : w₁ = w₂) :
    HEq (η₁ ▷ w₁) (η₂ ▷ w₂) := by
  subst hu hv hw; cases hη; rfl

private theorem associator_hom_heq {C : Type*} [Bicategory C] {a b c d : C}
    {f₁ f₂ : a ⟶ b} (hf : f₁ = f₂) {g₁ g₂ : b ⟶ c} (hg : g₁ = g₂)
    {h₁ h₂ : c ⟶ d} (hh : h₁ = h₂) :
    HEq (α_ f₁ g₁ h₁).hom (α_ f₂ g₂ h₂).hom := by
  subst hf hg hh; rfl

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
  exact (map₂_congr_heq F rfl rfl heq).trans (heq_of_eq hcomp)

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
    exact (eqToHom_comp_comp_eqToHom_heq ..).trans
      (evalCons_hom_heq (F.toPrefunctor.mapPath_comp p q) (F.map f))
  have he2 : HEq (eqToHom (F.map_comp (p.comp q).eval f) ≫
        F.map₂ (Path.evalComp p q).hom ▷ F.map f ≫
        eqToHom (F.map_comp (p.eval ≫ q.eval) f).symm)
      ((Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom ▷ F.map f) :=
    (eqToHom_comp_comp_eqToHom_heq ..).trans (whiskerRight_heq
      ((F.map_pathEval (p.comp q)).trans (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q)))
      ((F.map_comp p.eval q.eval).trans
        (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval q)))
      ih rfl)
  have he3 : HEq (F.map₂ (α_ p.eval q.eval f).hom)
      (α_ (F.toPrefunctor.mapPath p).eval (F.toPrefunctor.mapPath q).eval (F.map f)).hom := by
    rw [F.map₂_associator]
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight,
      whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans]
    exact (eqToHom_comp_comp_eqToHom_heq ..).trans
      (associator_hom_heq (F.map_pathEval p) (F.map_pathEval q) rfl)
  have hinv : HEq (F.map₂ (Path.evalCons q f).inv)
      (Path.evalCons (F.toPrefunctor.mapPath q) (F.map f)).inv := by
    rw [F.map₂_evalCons_inv]
    exact eqToHom_comp_comp_eqToHom_heq ..
  have he4 : HEq (eqToHom (F.map_comp p.eval (q.eval ≫ f)) ≫
        F.map p.eval ◁ F.map₂ (Path.evalCons q f).inv ≫
        eqToHom (F.map_comp p.eval (q.cons f).eval).symm)
      ((F.toPrefunctor.mapPath p).eval ◁
        (Path.evalCons (F.toPrefunctor.mapPath q) (F.map f)).inv) :=
    (eqToHom_comp_comp_eqToHom_heq ..).trans (whiskerLeft_heq (F.map_pathEval p)
      ((F.map_comp q.eval f).trans (congrArg (· ≫ F.map f) (F.map_pathEval q)))
      (F.map_pathEval (q.cons f)) hinv)
  refine comp_heq ?_ ?_ ?_ he1 (comp_heq ?_ ?_ ?_ he2 (comp_heq ?_ ?_ ?_ he3 he4))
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
    refine eq_of_heq (HEq.trans ?_ (eqToHom_comp_comp_eqToHom_heq ..).symm)
    have h0 : HEq (F.map₂ (Path.evalComp p (.nil : Path b b)).hom) (F.map₂ (ρ_ p.eval).inv) :=
      map₂_congr_heq F rfl rfl (evalComp_nil_hom_heq p)
    have h1 : HEq (F.map₂ (ρ_ p.eval).inv) (ρ_ (F.map p.eval)).inv := by
      rw [F.map₂_rightUnitor_inv p.eval]
      simpa only [eqToHom_refl, Category.id_comp] using
        eqToHom_comp_comp_eqToHom_heq (rfl : F.map p.eval = F.map p.eval)
          (ρ_ (F.map p.eval)).inv _
    refine h0.trans (h1.trans (HEq.trans (rightUnitor_inv_heq (F.map_pathEval p)) ?_))
    rw [Prefunctor.mapPath_nil]
    exact (evalComp_nil_hom_heq (F.toPrefunctor.mapPath p)).symm
  | _, .cons q f => by
    have ih : HEq (F.map₂ (Path.evalComp p q).hom)
        (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).hom := by
      rw [F.map₂_evalComp_hom p q]
      exact eqToHom_comp_comp_eqToHom_heq ..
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
      (hcomp_rhs.trans (eqToHom_comp_comp_eqToHom_heq ..).symm))

/-- A strict 2-functor preserves the inverse of `Quiver.Path.evalComp`. -/
theorem map₂_evalComp_inv (F : StrictPseudofunctor B C) {a b c : B}
    (p : Path a b) (q : Path b c) :
    F.map₂ (Path.evalComp p q).inv =
      eqToHom ((F.map_comp p.eval q.eval).trans
          (congrArg₂ (· ≫ ·) (F.map_pathEval p) (F.map_pathEval q))) ≫
        (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q)).inv ≫
          eqToHom ((congrArg Path.eval (F.toPrefunctor.mapPath_comp p q).symm).trans
            (F.map_pathEval (p.comp q)).symm) :=
  map₂_inv_eq_of_hom F (Path.evalComp p q)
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
    exact eqToHom_comp_comp_eqToHom_heq ..
  have he2 : HEq (eqToHom (F.map_comp p.eval q.eval) ≫ F.map p.eval ◁ F.map₂ θ ≫
        eqToHom (F.map_comp p.eval q'.eval).symm)
      ((F.toPrefunctor.mapPath p).eval ◁ φ) :=
    (eqToHom_comp_comp_eqToHom_heq ..).trans (whiskerLeft_heq (F.map_pathEval p)
      (F.map_pathEval q) (F.map_pathEval q') (eqToHom_comp_comp_eqToHom_heq ..).symm)
  have he3 : HEq (F.map₂ (Path.evalComp p q').inv)
      (Path.evalComp (F.toPrefunctor.mapPath p) (F.toPrefunctor.mapPath q')).inv := by
    rw [F.map₂_evalComp_inv p q']
    exact eqToHom_comp_comp_eqToHom_heq ..
  have hlhs : F.map₂ ((Path.evalComp p q).hom ≫ p.eval ◁ θ ≫ (Path.evalComp p q').inv) =
      F.map₂ (Path.evalComp p q).hom ≫
        (eqToHom (F.map_comp p.eval q.eval) ≫ F.map p.eval ◁ F.map₂ θ ≫
          eqToHom (F.map_comp p.eval q'.eval).symm) ≫
        F.map₂ (Path.evalComp p q').inv := by
    rw [F.map₂_comp, F.map₂_comp, F.map₂_whisker_left]
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  refine (map₂_congr_heq F rfl rfl (heq_of_eq (Path.whiskerLeftEval_def p θ))).trans
    ((heq_of_eq hlhs).trans ((comp_heq ?_ ?_ ?_ he1 (comp_heq ?_ ?_ ?_ he2 he3)).trans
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
    exact eqToHom_comp_comp_eqToHom_heq ..
  have he2 : HEq (eqToHom (F.map_comp p.eval q.eval) ≫ F.map₂ θ ▷ F.map q.eval ≫
        eqToHom (F.map_comp p'.eval q.eval).symm)
      (φ ▷ (F.toPrefunctor.mapPath q).eval) :=
    (eqToHom_comp_comp_eqToHom_heq ..).trans (whiskerRight_heq (F.map_pathEval p)
      (F.map_pathEval p') (eqToHom_comp_comp_eqToHom_heq ..).symm (F.map_pathEval q))
  have he3 : HEq (F.map₂ (Path.evalComp p' q).inv)
      (Path.evalComp (F.toPrefunctor.mapPath p') (F.toPrefunctor.mapPath q)).inv := by
    rw [F.map₂_evalComp_inv p' q]
    exact eqToHom_comp_comp_eqToHom_heq ..
  have hlhs : F.map₂ ((Path.evalComp p q).hom ≫ θ ▷ q.eval ≫ (Path.evalComp p' q).inv) =
      F.map₂ (Path.evalComp p q).hom ≫
        (eqToHom (F.map_comp p.eval q.eval) ≫ F.map₂ θ ▷ F.map q.eval ≫
          eqToHom (F.map_comp p'.eval q.eval).symm) ≫
        F.map₂ (Path.evalComp p' q).inv := by
    rw [F.map₂_comp, F.map₂_comp, F.map₂_whisker_right]
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
  refine (map₂_congr_heq F rfl rfl (heq_of_eq (Path.whiskerRightEval_def θ q))).trans
    ((heq_of_eq hlhs).trans ((comp_heq ?_ ?_ ?_ he1 (comp_heq ?_ ?_ ?_ he2 he3)).trans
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
      refine eq_of_heq (HEq.trans (eqToHom_comp_comp_eqToHom_heq ..) ?_)
      exact (whiskerLeft_evalComp_heq F p θ).trans (eqToHom_comp_comp_eqToHom_heq
        (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q)) _
        (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q')).symm).symm
    map₂_whisker_right {a b c} {p p'} θ q := by
      dsimp only [Paths.whiskerRight_def, Paths.comp_def, Paths.comp₂_def, Paths.eqToHom_def]
      refine eq_of_heq (HEq.trans (eqToHom_comp_comp_eqToHom_heq ..) ?_)
      exact (whiskerRight_evalComp_heq F θ q).trans (eqToHom_comp_comp_eqToHom_heq
        (congrArg Path.eval (F.toPrefunctor.mapPath_comp p q)) _
        (congrArg Path.eval (F.toPrefunctor.mapPath_comp p' q)).symm).symm }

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
  eq_of_heq (eqToHom_comp_comp_eqToHom_heq
    (F.map_pathEval f.toPath).symm (F.map₂ θ) (F.map_pathEval g.toPath))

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
    exact eqToHom_comp_comp_eqToHom_heq ..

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
    refine (eqToHom_comp_comp_eqToHom_heq ..).trans ?_
    simp only [StrictPseudofunctor.comp, StrictlyUnitaryPseudofunctor.comp,
      Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      mapPaths_map₂]
    refine .trans ?_ (eqToHom_comp_comp_eqToHom_heq ..).symm
    exact map₂_congr_heq G (F.map_pathEval p) (F.map_pathEval q)
      (eqToHom_comp_comp_eqToHom_heq (F.map_pathEval p).symm (F.map₂ θ)
        (F.map_pathEval q)).symm

end CategoryTheory.StrictPseudofunctor
