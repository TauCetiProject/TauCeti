/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Path.Eval
public import Mathlib.CategoryTheory.Bicategory.Coherence
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.HomCongr

/-!
# Comparing bracketed composites with path evaluation

For a quiver map `F : Q ⥤q B` into a bicategory, a formal composite in Mathlib's
`FreeBicategory Q` specifies a bracketing of generating arrows, possibly with inserted
identities. Normalization forgets this bracketing and these identities, producing a path.
`Prefunctor.evalNormalizeIso` compares left-associated evaluation of its image under `F`
with evaluation of the original formal composite. Taking `Q` to be the underlying quiver
of `B` and `F` the identity compares arbitrary bracketings of arrows of `B`.

The comparison is natural for every coherence cell of the free bicategory and compatible with
concatenation (`evalNormalizeIso_comp`) and the path-evaluation whiskering and pasting
operations (`homCongr_evalNormalizeIso_hcomp`, `homCongr_evalNormalizeIso_whiskerLeftEval`,
`homCongr_evalNormalizeIso_whiskerRightEval`). Consequently `rebracketIso` agrees with
evaluation of any coherence isomorphism between the specified bracketings and commutes with
pasting and whiskering of arbitrary 2-cells of `B` by `Iso.homCongr`; no quotient of those
2-cells is involved.

The construction uses Yuma Mizuno and Junyan Xu's normalization equivalence and coherence
theorem in `Mathlib.CategoryTheory.Bicategory.Coherence`. The additional comparison removes
the leading identity in Mathlib's path inclusion, so that singleton paths evaluate to their
arrows, rather than to composites with an identity.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.5 and comparisons 2.9–2.10.
-/

public section

namespace CategoryTheory.Prefunctor

open Bicategory Quiver FreeBicategory

universe w v u v' u'

variable {Q : Type u'} [Quiver.{v'} Q] {B : Type u} [Bicategory.{w, v} B]
  (F : Q ⥤q B)

/-- The category on raw formal composites used by the normalization equivalence. -/
local instance freeHomCategory (a b : FreeBicategory Q) :
    Category (FreeBicategory.Hom (B := Q) a b) :=
  FreeBicategory.homCategory a b

/-- Remove the leading identity from the evaluation of Mathlib's path inclusion. -/
private def inclusionEvalIso {a : Q} : ∀ {b : Q} (p : Path a b),
    (F.mapPath p).eval ≅ liftHom F (inclusionPathAux p)
  | _, .nil => Iso.refl _
  | _, .cons .nil f => (λ_ (F.map f)).symm
  | _, .cons (.cons p f) g => whiskerRightIso (inclusionEvalIso (p.cons f)) (F.map g)

private theorem inclusionEvalIso_cons {a b c : Q} (q : Path a b) (e : b ⟶ c) :
    inclusionEvalIso F (q.cons e) =
      Quiver.Path.evalCons (F.mapPath q) (F.map e) ≪≫
        whiskerRightIso (inclusionEvalIso F q) (F.map e) := by
  cases q with
  | nil => ext; simp [inclusionEvalIso, Quiver.Path.evalCons_nil]
  | cons q₁ e₁ => ext; simp [inclusionEvalIso, Quiver.Path.evalCons_cons]

private theorem inclusionEvalIso_congr {a b : Q} {p₁ p₂ : Path a b} (h : p₁ = p₂) :
    inclusionEvalIso F p₁ =
      eqToIso (congrArg (fun p ↦ (F.mapPath p).eval) h) ≪≫
        inclusionEvalIso F p₂ ≪≫
        eqToIso (congrArg (fun p ↦ liftHom F (inclusionPathAux p)) h.symm) := by
  subst h
  ext
  simp

private theorem lift_map₂_inclusionMapCompAux {a b c d : Q}
    (p : Path a b) (q₁ : Path b c) (e : c ⟶ d) :
    (lift F).map₂ (a := (a : FreeBicategory Q)) (b := (d : FreeBicategory Q))
        (inclusionMapCompAux p (q₁.cons e)).hom =
      (lift F).map₂ (a := (a : FreeBicategory Q)) (b := (c : FreeBicategory Q))
          (inclusionMapCompAux p q₁).hom ▷ F.map e ≫
        (α_ (liftHom F (inclusionPathAux p))
          (liftHom F (inclusionPathAux q₁)) (F.map e)).hom := by
  dsimp only [inclusionMapCompAux, Iso.trans_hom, whiskerRightIso_hom]
  -- `(lift F).map₂` unfolds `Pseudofunctor.toPrelaxFunctor` and `Q` vs `FreeBicategory Q`.
  erw [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, lift_mapComp, lift_mapComp, lift_mapComp, lift_mapComp,
    Iso.refl_hom, Iso.refl_hom, Iso.refl_inv, Iso.refl_inv, Iso.refl_inv,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
    Category.comp_id, Category.comp_id, Category.comp_id]
  rfl

private theorem inclusionEvalIso_comp_hom {a b : Q} (p : Path a b) :
    ∀ {c : Q} (q : Path b c),
      (inclusionEvalIso F (p.comp q)).hom ≫
          (lift F).map₂ (a := (a : FreeBicategory Q)) (b := (c : FreeBicategory Q))
            (inclusionMapCompAux p q).hom =
        eqToHom (congrArg Quiver.Path.eval (F.mapPath_comp p q)) ≫
          (Quiver.Path.evalComp (F.mapPath p) (F.mapPath q)).hom ≫
          (inclusionEvalIso F p).hom ▷ (F.mapPath q).eval ≫
          liftHom F (inclusionPathAux p) ◁ (inclusionEvalIso F q).hom
  | _, .nil => by
    -- `(lift F).map₂ (inclusionMapCompAux p .nil).hom` unfolds to the inverse right unitor
    -- on `liftHom F (inclusionPathAux p)`.
    change (inclusionEvalIso F p).hom ≫ (ρ_ (liftHom F (inclusionPathAux p))).inv = _
    simp only [inclusionEvalIso, Iso.refl_hom, Quiver.Path.evalComp_nil, Iso.symm_hom,
      Prefunctor.mapPath_nil, Quiver.Path.eval_nil]
    rw [rightUnitor_inv_naturality]
    -- `liftHom F (inclusionPathAux p)` has `a : Q` inside `FreeBicategory.liftHom`.
    erw [whiskerLeft_id, Category.comp_id, eqToHom_refl, Category.id_comp]
    rfl
  | _, .cons q₁ e => by
    have ih := inclusionEvalIso_comp_hom p q₁
    have h1 := congrArg Iso.hom (inclusionEvalIso_cons F (p.comp q₁) e)
    have h2 := congrArg Iso.hom (inclusionEvalIso_cons F q₁ e)
    -- `p.comp (q₁.cons e)` is `(p.comp q₁).cons e` and `F.mapPath (q₁.cons e)` is
    -- `(F.mapPath q₁).cons (F.map e)` at default transparency.
    erw [lift_map₂_inclusionMapCompAux F p q₁ e, h1, h2,
      Quiver.Path.evalComp_cons (F.mapPath p) (F.mapPath q₁) (F.map e)]
    dsimp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    erw [Quiver.Path.evalCons_hom_congr (F.mapPath_comp p q₁) (F.map e)]
    iterate 4 erw [Category.assoc]
    erw [whiskerRightIso_hom]
    conv_lhs =>
      rhs; rhs; rhs
      erw [← comp_whiskerRight_assoc, ih]
    erw [comp_whiskerRight, comp_whiskerRight, comp_whiskerRight,
      eqToHom_whiskerRight, eqToHom_whiskerRight]
    iterate 5 erw [Category.assoc]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      associator_naturality_middle, associator_naturality_left_assoc]
    erw [whisker_exchange_assoc]
    conv_rhs =>
      erw [whiskerRightIso_hom, whiskerRightIso_hom,
        whiskerLeft_comp, ← whiskerLeft_comp_assoc, Iso.symm_hom,
        Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    rfl

/-- Compare the chosen left-associated evaluation of the mapped normalized path with
evaluation of the original formal bracketing, including inserted identities. -/
def evalNormalizeIso {a b : FreeBicategory Q} (f : a ⟶ b) :
    (F.mapPath (normalizeAux Path.nil f)).eval ≅ liftHom F f :=
  inclusionEvalIso F (normalizeAux Path.nil f) ≪≫
    ((lift F).map₂Iso ((normalizeUnitIso (B := Q) a b).app f)).symm

/-- A singleton path needs no bracketing comparison. -/
@[simp]
theorem evalNormalizeIso_of {a b : Q} (f : a ⟶ b) :
    evalNormalizeIso F (Hom.of f) = Iso.refl (F.map f) := by
  ext
  -- Compute normalization at a generating arrow, including its leading identity.
  change (λ_ (F.map f)).inv ≫ (𝟙 _ ≫ (λ_ (F.map f)).hom) = 𝟙 _
  simp

/-- The empty path and the formal identity have the same evaluation and comparison. -/
@[simp]
theorem evalNormalizeIso_id (a : FreeBicategory Q) :
    evalNormalizeIso F (𝟙 a) = Iso.refl (𝟙 (F.obj a)) := by
  ext
  -- Compute normalization at the formal identity; the two unitors of an identity agree.
  change 𝟙 _ ≫ (ρ_ (𝟙 (F.obj a))).inv ≫ (λ_ (𝟙 (F.obj a))).hom = 𝟙 _
  simp [unitors_equal]

/-- The comparison is natural under all coherence cells, not just reassociation of
three arrows. The path equality on the right comes from Mathlib's normalization. -/
@[reassoc]
theorem evalNormalizeIso_naturality {a b : FreeBicategory Q} {f g : a ⟶ b} (η : f ⟶ g) :
    (evalNormalizeIso F f).hom ≫ (lift F).map₂ η =
      eqToHom (congrArg (fun p ↦ (F.mapPath p).eval) (normalizeAux_congr Path.nil η)) ≫
        (evalNormalizeIso F g).hom := by
  have h := (normalizeUnitIso (B := Q) a b).inv.naturality η
  have hh := congrArg (lift F).map₂ h
  simp only [PrelaxFunctor.map₂_comp, Functor.id_map] at hh
  erw [Functor.comp_map, PrelaxFunctor.mapFunctor_map,
    eqToHom_map _ (Discrete.ext (normalizeAux_congr Path.nil η)),
    PrelaxFunctor.map₂_eqToHom] at hh
  -- The free-bicategory object synonym obstructs projection reduction at rewrite transparency.
  change ((inclusionEvalIso F (normalizeAux Path.nil f)).hom ≫
      (lift F).map₂ ((normalizeUnitIso (B := Q) a b).inv.app f)) ≫ (lift F).map₂ η =
    eqToHom _ ≫ ((inclusionEvalIso F (normalizeAux Path.nil g)).hom ≫
      (lift F).map₂ ((normalizeUnitIso (B := Q) a b).inv.app g))
  erw [Category.assoc, ← hh, ← Category.assoc]
  erw [eqToHom_iso_hom_naturality (inclusionEvalIso F) (normalizeAux_congr Path.nil η)]
  exact Category.assoc _ _ _

/-- `evalNormalizeIso` turns formal composition into `Quiver.Path.evalComp` followed by
whiskering the two component comparisons. -/
theorem evalNormalizeIso_comp {a b c : FreeBicategory Q} (f : a ⟶ b) (g : b ⟶ c) :
    evalNormalizeIso F (f ≫ g) =
      eqToIso (congrArg Quiver.Path.eval
        ((congrArg F.mapPath (normalizeAux_nil_comp f g)).trans
          (F.mapPath_comp (normalizeAux Path.nil f) (normalizeAux Path.nil g)))) ≪≫
      Quiver.Path.evalComp (F.mapPath (normalizeAux Path.nil f))
        (F.mapPath (normalizeAux Path.nil g)) ≪≫
      whiskerRightIso (evalNormalizeIso F f)
        (F.mapPath (normalizeAux Path.nil g)).eval ≪≫
      whiskerLeftIso (liftHom F f) (evalNormalizeIso F g) := by
  let p := normalizeAux Path.nil f
  let q := normalizeAux Path.nil g
  let u : f ≅ (preinclusion Q).map ⟨p⟩ := (normalizeUnitIso (B := Q) a b).app f
  let v : g ≅ (preinclusion Q).map ⟨q⟩ := (normalizeUnitIso (B := Q) b c).app g
  let w : f ≫ g ≅ (preinclusion Q).map ⟨normalizeAux Path.nil (f ≫ g)⟩ :=
    (normalizeUnitIso (B := Q) a c).app (f ≫ g)
  have hfree :
      (inclusionMapCompAux p q).hom ≫
          (u.symm.hom ▷ (preinclusion Q).map ⟨q⟩) ≫ (f ◁ v.symm.hom) =
        eqToHom (congrArg (fun r ↦ (inclusionPathAux r : a ⟶ c))
          (normalizeAux_nil_comp f g).symm) ≫ w.symm.hom :=
    @Subsingleton.elim _ (FreeBicategory.locally_thin _ _) _ _
  have hmap := congrArg (lift F).map₂ hfree
  -- `(lift F)` is a `Pseudofunctor`, so `erw` matches `PrelaxFunctor.map₂_comp`.
  erw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp,
    PrelaxFunctor.map₂_eqToHom, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, lift_mapComp, lift_mapComp, lift_mapComp] at hmap
  simp only [Iso.refl_hom, Iso.refl_inv] at hmap
  erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id] at hmap
  have hcomp := inclusionEvalIso_comp_hom F p q
  apply Iso.ext
  dsimp only [evalNormalizeIso]
  conv_lhs =>
    erw [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_inv]
  -- `normalizeAux Path.nil (f ≫ g)` uses `CategoryStruct.comp` while `normalizeAux_nil_comp`
  -- uses `FreeBicategory.Hom.comp`, so `erw` aligns them at default transparency.
  erw [congrArg Iso.hom (inclusionEvalIso_congr F (normalizeAux_nil_comp (B := Q) f g))]
  conv_lhs =>
    erw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, Category.assoc, Category.assoc]
  -- `hmap` and `hcomp` involve `FreeBicategory` object/hom synonyms from `lift F`,
  -- so `erw` aligns them before simplifying the associativity/whiskering composite.
  erw [← hmap]
  conv_lhs =>
    rhs
    erw [← Category.assoc, hcomp]
  repeat erw [Category.assoc]
  erw [eqToHom_trans_assoc]
  conv_lhs =>
    rhs; rhs; rhs
    erw [whisker_exchange_assoc]
  erw [← comp_whiskerRight_assoc, ← whiskerLeft_comp]
  conv_rhs =>
    erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_inv, eqToIso.hom]
  rfl

/-- Conjugating path-evaluation horizontal pasting along `evalNormalizeIso` recovers
ordinary horizontal pasting on the original `FreeBicategory` bracketings. -/
theorem homCongr_evalNormalizeIso_hcomp {a b c : FreeBicategory Q}
    {f f' : a ⟶ b} {g g' : b ⟶ c}
    (α : (F.mapPath (normalizeAux Path.nil f)).eval ⟶
      (F.mapPath (normalizeAux Path.nil f')).eval)
    (β : (F.mapPath (normalizeAux Path.nil g)).eval ⟶
      (F.mapPath (normalizeAux Path.nil g')).eval) :
    Iso.homCongr (evalNormalizeIso F (f ≫ g)) (evalNormalizeIso F (f' ≫ g'))
        (eqToHom (congrArg Quiver.Path.eval
            ((congrArg F.mapPath (normalizeAux_nil_comp f g)).trans (F.mapPath_comp _ _))) ≫
          (Quiver.Path.whiskerRightEval α (F.mapPath (normalizeAux Path.nil g)) ≫
            (F.mapPath (normalizeAux Path.nil f')).whiskerLeftEval β) ≫
          eqToHom (congrArg Quiver.Path.eval
            ((congrArg F.mapPath (normalizeAux_nil_comp f' g')).trans (F.mapPath_comp _ _))).symm) =
      Iso.homCongr (evalNormalizeIso F f) (evalNormalizeIso F f') α ▷ liftHom F g ≫
        liftHom F f' ◁ Iso.homCongr (evalNormalizeIso F g) (evalNormalizeIso F g') β := by
  -- `liftHom F` introduces `FreeBicategory` object synonyms at implicit transparency.
  have h0 : liftHom F f ◁ (evalNormalizeIso F g).inv ≫
      (evalNormalizeIso F f).inv ▷ (F.mapPath (normalizeAux Path.nil g)).eval =
      (evalNormalizeIso F f).inv ▷ liftHom F g ≫
        (F.mapPath (normalizeAux Path.nil f)).eval ◁ (evalNormalizeIso F g).inv :=
    whisker_exchange _ _
  have h1 : (F.mapPath (normalizeAux Path.nil f)).eval ◁ (evalNormalizeIso F g).inv ≫
      α ▷ (F.mapPath (normalizeAux Path.nil g)).eval =
      α ▷ liftHom F g ≫
        (F.mapPath (normalizeAux Path.nil f')).eval ◁ (evalNormalizeIso F g).inv :=
    whisker_exchange _ _
  have h2 : (F.mapPath (normalizeAux Path.nil f')).eval ◁ β ≫
      (evalNormalizeIso F f').hom ▷ (F.mapPath (normalizeAux Path.nil g')).eval =
      (evalNormalizeIso F f').hom ▷ (F.mapPath (normalizeAux Path.nil g)).eval ≫
        liftHom F f' ◁ β :=
    whisker_exchange _ _
  have h3 : (F.mapPath (normalizeAux Path.nil f')).eval ◁ (evalNormalizeIso F g).inv ≫
      (evalNormalizeIso F f').hom ▷ (F.mapPath (normalizeAux Path.nil g)).eval =
      (evalNormalizeIso F f').hom ▷ liftHom F g ≫
        liftHom F f' ◁ (evalNormalizeIso F g).inv :=
    whisker_exchange _ _
  conv_lhs =>
    erw [Iso.homCongr_apply, evalNormalizeIso_comp, evalNormalizeIso_comp]
    dsimp only [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv]
    erw [whiskerLeftIso_inv, whiskerRightIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom]
    rw [Quiver.Path.whiskerRightEval_def, Quiver.Path.whiskerLeftEval_def]
    repeat erw [Category.assoc]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc]
    erw [Iso.inv_hom_id_assoc]
    erw [reassoc_of% h0, reassoc_of% h1, reassoc_of% h2, reassoc_of% h3,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  conv_rhs =>
    erw [Iso.homCongr_apply, Iso.homCongr_apply]
  simp only [Category.assoc]
  rfl

/-- Conjugating `Quiver.Path.whiskerLeftEval` along `evalNormalizeIso` recovers ordinary left
whiskering on the original `FreeBicategory` bracketing. -/
theorem homCongr_evalNormalizeIso_whiskerLeftEval {a b c : FreeBicategory Q}
    (f : a ⟶ b) {g g' : b ⟶ c}
    (β : (F.mapPath (normalizeAux Path.nil g)).eval ⟶
      (F.mapPath (normalizeAux Path.nil g')).eval) :
    Iso.homCongr (evalNormalizeIso F (f ≫ g)) (evalNormalizeIso F (f ≫ g'))
        (eqToHom (congrArg Quiver.Path.eval
            ((congrArg F.mapPath (normalizeAux_nil_comp f g)).trans (F.mapPath_comp _ _))) ≫
          (F.mapPath (normalizeAux Path.nil f)).whiskerLeftEval β ≫
          eqToHom (congrArg Quiver.Path.eval
            ((congrArg F.mapPath (normalizeAux_nil_comp f g')).trans (F.mapPath_comp _ _))).symm) =
      liftHom F f ◁ Iso.homCongr (evalNormalizeIso F g) (evalNormalizeIso F g') β := by
  have h := homCongr_evalNormalizeIso_hcomp F (𝟙 (F.mapPath (normalizeAux Path.nil f)).eval) β
  simpa only [Quiver.Path.id_whiskerRightEval, Category.id_comp, Iso.homCongr_apply,
    Iso.inv_hom_id, Category.comp_id, id_whiskerRight] using h

/-- Conjugating `Quiver.Path.whiskerRightEval` along `evalNormalizeIso` recovers ordinary right
whiskering on the original `FreeBicategory` bracketing. -/
theorem homCongr_evalNormalizeIso_whiskerRightEval {a b c : FreeBicategory Q}
    {f f' : a ⟶ b}
    (α : (F.mapPath (normalizeAux Path.nil f)).eval ⟶
      (F.mapPath (normalizeAux Path.nil f')).eval)
    (g : b ⟶ c) :
    Iso.homCongr (evalNormalizeIso F (f ≫ g)) (evalNormalizeIso F (f' ≫ g))
        (eqToHom (congrArg Quiver.Path.eval
            ((congrArg F.mapPath (normalizeAux_nil_comp f g)).trans (F.mapPath_comp _ _))) ≫
          Quiver.Path.whiskerRightEval α (F.mapPath (normalizeAux Path.nil g)) ≫
          eqToHom (congrArg Quiver.Path.eval
            ((congrArg F.mapPath (normalizeAux_nil_comp f' g)).trans (F.mapPath_comp _ _))).symm) =
      Iso.homCongr (evalNormalizeIso F f) (evalNormalizeIso F f') α ▷ liftHom F g := by
  have h := homCongr_evalNormalizeIso_hcomp F α (𝟙 (F.mapPath (normalizeAux Path.nil g)).eval)
  simpa only [Quiver.Path.whiskerLeftEval_id, Category.comp_id, Iso.homCongr_apply,
    Iso.inv_hom_id, Category.id_comp, whiskerLeft_id] using h

/-- The canonical change of bracketing between two formal composites with the same
normalized path. It includes unit insertions and deletions. -/
def rebracketIso {a b : FreeBicategory Q} {f g : a ⟶ b}
    (h : normalizeAux Path.nil f = normalizeAux Path.nil g) :
    liftHom F f ≅ liftHom F g :=
  (evalNormalizeIso F f).symm ≪≫
    eqToIso (congrArg (fun p ↦ (F.mapPath p).eval) h) ≪≫ evalNormalizeIso F g

/-- Unfolding `rebracketIso` as a composite of `evalNormalizeIso` comparisons. -/
theorem rebracketIso_eq {a b : FreeBicategory Q} {f g : a ⟶ b}
    (h : normalizeAux Path.nil f = normalizeAux Path.nil g) :
    rebracketIso F h = (evalNormalizeIso F f).symm ≪≫
      eqToIso (congrArg (fun p ↦ (F.mapPath p).eval) h) ≪≫ evalNormalizeIso F g :=
  (rfl)

/-- Evaluating any coherence isomorphism gives the canonical bracketing comparison. -/
theorem rebracketIso_eq_map₂Iso {a b : FreeBicategory Q} {f g : a ⟶ b} (e : f ≅ g) :
    rebracketIso F (normalizeAux_congr Path.nil e.hom) = (lift F).map₂Iso e := by
  apply Iso.ext
  dsimp only [rebracketIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  rw [← evalNormalizeIso_naturality F e.hom]
  exact Iso.inv_hom_id_assoc _ _

variable {a b c d : FreeBicategory Q}

/-- Rebracketing a composite to itself is the identity comparison. -/
@[simp]
theorem rebracketIso_refl (f : a ⟶ b) :
    rebracketIso F (f := f) rfl = Iso.refl (liftHom F f) := by
  simp [rebracketIso]

/-- Reversing the equality of paths reverses the canonical comparison. -/
theorem rebracketIso_symm {f g : a ⟶ b}
    (h : normalizeAux Path.nil f = normalizeAux Path.nil g) :
    rebracketIso F h.symm = (rebracketIso F h).symm := by
  ext
  simp [rebracketIso]

/-- Successive changes of bracketing give the comparison of their composite equality. -/
@[simp]
theorem rebracketIso_trans {f g k : a ⟶ b}
    (h : normalizeAux Path.nil f = normalizeAux Path.nil g)
    (h' : normalizeAux Path.nil g = normalizeAux Path.nil k) :
    rebracketIso F h ≪≫ rebracketIso F h' = rebracketIso F (h.trans h') := by
  ext
  simp [rebracketIso]

/-- Changing a left-unit bracketing gives the left unitor of the evaluated composite. -/
@[simp]
theorem rebracketIso_id_comp (f : a ⟶ b) :
    rebracketIso F (f := 𝟙 a ≫ f) (g := f) rfl = λ_ (liftHom F f) := by
  exact (rebracketIso_eq_map₂Iso F (λ_ f)).trans (by rfl)

/-- Changing a right-unit bracketing gives the right unitor of the evaluated composite. -/
@[simp]
theorem rebracketIso_comp_id (f : a ⟶ b) :
    rebracketIso F (f := f ≫ 𝟙 b) (g := f) rfl = ρ_ (liftHom F f) := by
  exact (rebracketIso_eq_map₂Iso F (ρ_ f)).trans (by rfl)

/-- The canonical comparison between the two bracketings of three composites is their
associator, without any strictness assumption on the target bicategory. -/
@[simp]
theorem rebracketIso_assoc (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    rebracketIso F (f := (f ≫ g) ≫ h) (g := f ≫ g ≫ h) rfl =
      α_ (liftHom F f) (liftHom F g) (liftHom F h) := by
  exact (rebracketIso_eq_map₂Iso F (α_ f g h)).trans (by rfl)

/-- Rebracketing two adjacent composites is horizontal composition of their canonical
comparisons. The equality of normalized paths is obtained by concatenating the two
given equalities. -/
theorem rebracketIso_comp {f f' : a ⟶ b} {g g' : b ⟶ c}
    (hf : normalizeAux Path.nil f = normalizeAux Path.nil f')
    (hg : normalizeAux Path.nil g = normalizeAux Path.nil g') :
    rebracketIso F ((normalizeAux_nil_comp f g).trans
      ((congrArg₂ Path.comp hf hg).trans (normalizeAux_nil_comp f' g').symm)) =
      whiskerRightIso (rebracketIso F hf) (liftHom F g) ≪≫
        whiskerLeftIso (liftHom F f') (rebracketIso F hg) := by
  let e : f ≅ f' := (normalizeEquiv (B := Q) a b).fullyFaithfulFunctor.preimageIso
    (eqToIso (Discrete.ext hf))
  let e' : g ≅ g' := (normalizeEquiv (B := Q) b c).fullyFaithfulFunctor.preimageIso
    (eqToIso (Discrete.ext hg))
  rw [rebracketIso_eq_map₂Iso F (whiskerRightIso e g ≪≫ whiskerLeftIso f' e'),
    rebracketIso_eq_map₂Iso F e, rebracketIso_eq_map₂Iso F e']
  ext
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, lift_mapComp, Iso.refl_hom, Iso.refl_inv]
  -- The free-object synonym requires reduction when matching the mapped identities.
  erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  rfl

/-- Canonical changes of all four bracketings commute with horizontal pasting of
arbitrary 2-cells in the target bicategory. Vertical pasting is covered by
`Iso.homCongr_comp`. -/
theorem homCongr_rebracketIso_hcomp
    {f f' g g' : a ⟶ b} {i i' j j' : b ⟶ c}
    (hf : normalizeAux Path.nil f = normalizeAux Path.nil f')
    (hg : normalizeAux Path.nil g = normalizeAux Path.nil g')
    (hi : normalizeAux Path.nil i = normalizeAux Path.nil i')
    (hj : normalizeAux Path.nil j = normalizeAux Path.nil j')
    (α : liftHom F f ⟶ liftHom F g) (β : liftHom F i ⟶ liftHom F j) :
    Iso.homCongr
        (rebracketIso F ((normalizeAux_nil_comp f i).trans
          ((congrArg₂ Path.comp hf hi).trans (normalizeAux_nil_comp f' i').symm)))
        (rebracketIso F ((normalizeAux_nil_comp g j).trans
          ((congrArg₂ Path.comp hg hj).trans (normalizeAux_nil_comp g' j').symm)))
        (α ▷ liftHom F i ≫ liftHom F g ◁ β) =
      (Iso.homCongr (rebracketIso F hf) (rebracketIso F hg) α) ▷ liftHom F i' ≫
        liftHom F g' ◁ (Iso.homCongr (rebracketIso F hi) (rebracketIso F hj) β) := by
  let C := Functor.uncurry.obj (Bicategory.precomposing (F.obj a) (F.obj b) (F.obj c))
  have h := C.map_homCongr
    (Iso.prod (rebracketIso F hf) (rebracketIso F hi))
    (Iso.prod (rebracketIso F hg) (rebracketIso F hj)) (Prod.mkHom α β)
  have hs : C.mapIso (Iso.prod (rebracketIso F hf) (rebracketIso F hi)) =
      rebracketIso F ((normalizeAux_nil_comp f i).trans
        ((congrArg₂ Path.comp hf hi).trans (normalizeAux_nil_comp f' i').symm)) := by
    rw [rebracketIso_comp F hf hi]
    apply Iso.ext
    rfl
  have ht : C.mapIso (Iso.prod (rebracketIso F hg) (rebracketIso F hj)) =
      rebracketIso F ((normalizeAux_nil_comp g j).trans
        ((congrArg₂ Path.comp hg hj).trans (normalizeAux_nil_comp g' j').symm)) := by
    rw [rebracketIso_comp F hg hj]
    apply Iso.ext
    rfl
  rw [hs, ht] at h
  exact h.symm

/-- Canonical changes of bracketing commute with left whiskering of arbitrary 2-cells
in the target bicategory. -/
theorem homCongr_rebracketIso_whiskerLeft
    (f : a ⟶ b) {i i' j j' : b ⟶ c}
    (hi : normalizeAux Path.nil i = normalizeAux Path.nil i')
    (hj : normalizeAux Path.nil j = normalizeAux Path.nil j')
    (β : liftHom F i ⟶ liftHom F j) :
    Iso.homCongr
        (rebracketIso F ((normalizeAux_nil_comp f i).trans
          ((congrArg (Path.comp _) hi).trans (normalizeAux_nil_comp f i').symm)))
        (rebracketIso F ((normalizeAux_nil_comp f j).trans
          ((congrArg (Path.comp _) hj).trans (normalizeAux_nil_comp f j').symm)))
        (liftHom F f ◁ β) =
      liftHom F f ◁ Iso.homCongr (rebracketIso F hi) (rebracketIso F hj) β := by
  have h := homCongr_rebracketIso_hcomp F rfl rfl hi hj (𝟙 (liftHom F f)) β
  rw [rebracketIso_refl, Iso.homCongr_refl] at h
  -- `liftHom F (f ≫ i)` is `liftHom F f ≫ liftHom F i` at default transparency.
  erw [id_whiskerRight, Category.id_comp] at h
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- Canonical changes of bracketing commute with right whiskering of arbitrary 2-cells
in the target bicategory. -/
theorem homCongr_rebracketIso_whiskerRight
    {f f' g g' : a ⟶ b}
    (hf : normalizeAux Path.nil f = normalizeAux Path.nil f')
    (hg : normalizeAux Path.nil g = normalizeAux Path.nil g')
    (α : liftHom F f ⟶ liftHom F g) (i : b ⟶ c) :
    Iso.homCongr
        (rebracketIso F ((normalizeAux_nil_comp f i).trans
          ((congrArg (fun p ↦ p.comp (normalizeAux Path.nil i)) hf).trans
            (normalizeAux_nil_comp f' i).symm)))
        (rebracketIso F ((normalizeAux_nil_comp g i).trans
          ((congrArg (fun p ↦ p.comp (normalizeAux Path.nil i)) hg).trans
            (normalizeAux_nil_comp g' i).symm)))
        (α ▷ liftHom F i) =
      Iso.homCongr (rebracketIso F hf) (rebracketIso F hg) α ▷ liftHom F i := by
  have h := homCongr_rebracketIso_hcomp F hf hg rfl rfl α (𝟙 (liftHom F i))
  rw [rebracketIso_refl, Iso.homCongr_refl] at h
  -- `liftHom F (g ≫ i)` is `liftHom F g ≫ liftHom F i` at default transparency.
  erw [whiskerLeft_id, Category.comp_id] at h
  rw [whiskerLeft_id, Category.comp_id] at h
  exact h

/-- Conjugating by `rebracketIso` after `evalNormalizeIso` agrees with conjugating by
`evalNormalizeIso` at the target bracketing up to path equality transports. -/
theorem homCongr_rebracketIso_homCongr_evalNormalizeIso
    {f f' g g' : a ⟶ b}
    (hf : normalizeAux Path.nil f = normalizeAux Path.nil f')
    (hg : normalizeAux Path.nil g = normalizeAux Path.nil g')
    (θ : (F.mapPath (normalizeAux Path.nil f)).eval ⟶
      (F.mapPath (normalizeAux Path.nil g)).eval) :
    Iso.homCongr (rebracketIso F hf) (rebracketIso F hg)
        (Iso.homCongr (evalNormalizeIso F f) (evalNormalizeIso F g) θ) =
      Iso.homCongr (evalNormalizeIso F f') (evalNormalizeIso F g')
        (eqToHom (congrArg (fun p ↦ (F.mapPath p).eval) hf.symm) ≫ θ ≫
          eqToHom (congrArg (fun p ↦ (F.mapPath p).eval) hg)) := by
  simp [rebracketIso, Iso.homCongr_apply, Category.assoc]

end CategoryTheory.Prefunctor
