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

The comparison is natural for every coherence cell of the free bicategory. Consequently
`rebracketIso` agrees with evaluation of any coherence isomorphism between the specified
bracketings. It applies to genuine, arbitrary 2-cells of `B` by `Iso.homCongr`; no quotient
of those 2-cells is involved. Moreover, `evalNormalizeIso` factors on composites `f ≫ g`
through `Quiver.Path.evalComp` (`evalNormalizeIso_comp`), so conjugating by `evalNormalizeIso`
transports path whiskering and horizontal pasting (`Quiver.Path.whiskerLeftEval`,
`Quiver.Path.whiskerRightEval`) to the corresponding operations on `FreeBicategory.liftHom`,
compatibly with `rebracketIso`.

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

private theorem evalCons_hom_congr {x y z : B} {p p' : Path x y} (h : p = p') (f : y ⟶ z) :
    (Path.evalCons p f).hom =
      eqToHom (congrArg (fun r ↦ (r.cons f).eval) h) ≫ (Path.evalCons p' f).hom ≫
        eqToHom (congrArg Path.eval h.symm) ▷ f := by
  subst h
  simp

private theorem inclusionEvalIso_cons {a b c : Q} (p : Path a b) (f : b ⟶ c) :
    inclusionEvalIso F (p.cons f) =
      Path.evalCons (F.mapPath p) (F.map f) ≪≫
        whiskerRightIso (inclusionEvalIso F p) (F.map f) := by
  cases p with
  | nil =>
    ext
    simp [inclusionEvalIso, Path.evalCons_nil]
  | cons _ _ =>
    ext
    simp [inclusionEvalIso]

private theorem inclusionEvalIso_comp_cons {a b c d : Q} (p : Path a b) (q₁ : Path b c)
    (g : c ⟶ d)
    (ih : inclusionEvalIso F (p.comp q₁) ≪≫ (lift F).map₂Iso (inclusionMapCompAux p q₁) =
      eqToIso (congrArg Path.eval (F.mapPath_comp p q₁)) ≪≫
        Path.evalComp (F.mapPath p) (F.mapPath q₁) ≪≫
        whiskerRightIso (inclusionEvalIso F p) (F.mapPath q₁).eval ≪≫
        whiskerLeftIso (liftHom F (inclusionPathAux p)) (inclusionEvalIso F q₁)) :
    inclusionEvalIso F (p.comp (q₁.cons g)) ≪≫
        (lift F).map₂Iso (inclusionMapCompAux p (q₁.cons g)) =
      eqToIso (congrArg Path.eval (F.mapPath_comp p (q₁.cons g))) ≪≫
        Path.evalComp (F.mapPath p) (F.mapPath (q₁.cons g)) ≪≫
        whiskerRightIso (inclusionEvalIso F p) (F.mapPath (q₁.cons g)).eval ≪≫
        whiskerLeftIso (liftHom F (inclusionPathAux p)) (inclusionEvalIso F (q₁.cons g)) := by
  apply Iso.ext
  have hih : (inclusionEvalIso F (p.comp q₁)).hom ≫
      (lift F).map₂ (inclusionMapCompAux p q₁).hom =
      eqToHom (congrArg Path.eval (F.mapPath_comp p q₁)) ≫
        (Path.evalComp (F.mapPath p) (F.mapPath q₁)).hom ≫
        (inclusionEvalIso F p).hom ▷ (F.mapPath q₁).eval ≫
        liftHom F (inclusionPathAux p) ◁ (inclusionEvalIso F q₁).hom :=
    congrArg Iso.hom ih
  -- `p.comp (q₁.cons g)` is `(p.comp q₁).cons g` definitionally, and `preinclusion Q`
  -- wraps objects in `FreeBicategory Q`.
  change (inclusionEvalIso F ((p.comp q₁).cons g)).hom ≫
      (lift F).map₂ (inclusionMapCompAux p (q₁.cons g)).hom = _
  dsimp only [inclusionMapCompAux]
  erw [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator]
  repeat erw [lift_mapComp]
  simp only [Iso.refl_hom, Iso.refl_inv]
  repeat (first | erw [whiskerLeft_id] | erw [id_whiskerRight] |
    erw [Category.id_comp] | erw [Category.comp_id])
  -- Normalize the endpoints wrapped by `preinclusion Q` to `liftHom F (inclusionPathAux _)`.
  change (inclusionEvalIso F ((p.comp q₁).cons g)).hom ≫
      ((lift F).map₂ (inclusionMapCompAux p q₁).hom ▷ F.map g ≫
        (α_ (liftHom F (inclusionPathAux p))
          (liftHom F (inclusionPathAux q₁)) (F.map g)).hom) = _
  erw [inclusionEvalIso_cons, inclusionEvalIso_cons, Path.evalComp_cons]
  repeat (first | erw [Iso.trans_hom] | erw [whiskerRightIso_hom] |
    erw [whiskerLeftIso_hom] | erw [eqToIso.hom] | erw [Iso.symm_hom])
  erw [Category.assoc, ← Category.assoc ((inclusionEvalIso F (p.comp q₁)).hom ▷ F.map g),
    ← comp_whiskerRight, hih]
  erw [evalCons_hom_congr (F.mapPath_comp p q₁) (F.map g)]
  repeat (first | erw [comp_whiskerRight] | erw [whiskerLeft_comp] | erw [Category.assoc])
  erw [← Category.assoc (eqToHom (congrArg Path.eval (F.mapPath_comp p q₁)).symm ▷ F.map g),
    ← comp_whiskerRight, eqToHom_trans, eqToHom_refl, id_whiskerRight, Category.id_comp]
  erw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp]
  erw [associator_naturality_middle, associator_naturality_left_assoc]
  rfl

private theorem inclusionEvalIso_comp {a b : Q} (p : Path a b) :
    ∀ {c : Q} (q : Path b c),
      inclusionEvalIso F (p.comp q) ≪≫ (lift F).map₂Iso (inclusionMapCompAux p q) =
        eqToIso (congrArg Path.eval (F.mapPath_comp p q)) ≪≫
          Path.evalComp (F.mapPath p) (F.mapPath q) ≪≫
          whiskerRightIso (inclusionEvalIso F p) (F.mapPath q).eval ≪≫
          whiskerLeftIso (liftHom F (inclusionPathAux p)) (inclusionEvalIso F q)
  | _, .nil => by
    apply Iso.ext
    -- `p.comp .nil` is `p` definitionally, `F.mapPath .nil` is `.nil`, and `lift F`
    -- maps the formal right unitor inverse to the target right unitor inverse by definition.
    erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
      Category.id_comp, Path.evalComp_nil, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      inclusionEvalIso, Iso.refl_hom, whiskerLeft_id, Category.comp_id]
    change (inclusionEvalIso F p).hom ≫ (ρ_ (liftHom F (inclusionPathAux p))).inv =
      (ρ_ (F.mapPath p).eval).inv ≫ (inclusionEvalIso F p).hom ▷ 𝟙 (F.obj b)
    simp
  | _, .cons q₁ g => inclusionEvalIso_comp_cons F p q₁ g (inclusionEvalIso_comp p q₁)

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

/-- The canonical change of bracketing between two formal composites with the same
normalized path. It includes unit insertions and deletions. -/
def rebracketIso {a b : FreeBicategory Q} {f g : a ⟶ b}
    (h : normalizeAux Path.nil f = normalizeAux Path.nil g) :
    liftHom F f ≅ liftHom F g :=
  (evalNormalizeIso F f).symm ≪≫
    eqToIso (congrArg (fun p ↦ (F.mapPath p).eval) h) ≪≫ evalNormalizeIso F g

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

/-! ### Compatibility of `evalNormalizeIso` with path composition and cell operations -/

/-- Mapping the normalized path of a formal composite agrees with concatenating the mapped
normalized paths of its factors. -/
theorem mapPath_normalizeAux_nil_comp (f : a ⟶ b) (g : b ⟶ c) :
    F.mapPath (normalizeAux Path.nil (f ≫ g)) =
      (F.mapPath (normalizeAux Path.nil f)).comp (F.mapPath (normalizeAux Path.nil g)) :=
  (congrArg F.mapPath (normalizeAux_nil_comp f g)).trans
    (F.mapPath_comp (normalizeAux Path.nil f) (normalizeAux Path.nil g))

/-- Comparing normalized path evaluation with a composite formal bracketing `f ≫ g` factors
through `Quiver.Path.evalComp` followed by the comparisons for `f` and `g`. -/
theorem evalNormalizeIso_comp (f : a ⟶ b) (g : b ⟶ c) :
    evalNormalizeIso F (f ≫ g) =
      eqToIso (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g)) ≪≫
        Path.evalComp (F.mapPath (normalizeAux Path.nil f))
          (F.mapPath (normalizeAux Path.nil g)) ≪≫
        whiskerRightIso (evalNormalizeIso F f)
          (F.mapPath (normalizeAux Path.nil g)).eval ≪≫
        whiskerLeftIso (liftHom F f) (evalNormalizeIso F g) := by
  apply Iso.ext
  let p := normalizeAux Path.nil f
  let q := normalizeAux Path.nil g
  let ef := (normalizeUnitIso (B := Q) a b).app f
  let eg := (normalizeUnitIso (B := Q) b c).app g
  let efg := (normalizeUnitIso (B := Q) a c).app (f ≫ g)
  have heq : eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g)) =
      eqToHom (congrArg (fun r ↦ (F.mapPath r).eval) (normalizeAux_nil_comp f g)) ≫
        eqToHom (congrArg Path.eval (F.mapPath_comp p q)) := by
    erw [eqToHom_trans]
  have hcomp := congrArg Iso.hom (inclusionEvalIso_comp F p q)
  simp only [Iso.trans_hom, eqToIso.hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    ← Category.assoc] at hcomp
  have hnat := eqToHom_iso_hom_naturality (inclusionEvalIso F) (normalizeAux_nil_comp f g)
  -- Unfold `Iso` operations across the `FreeBicategory Q` object synonym.
  change (inclusionEvalIso F (normalizeAux Path.nil (f ≫ g))).hom ≫ (lift F).map₂ efg.inv =
    eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g)) ≫
      (Path.evalComp (F.mapPath p) (F.mapPath q)).hom ≫
      ((inclusionEvalIso F p).hom ≫ (lift F).map₂ ef.inv) ▷ (F.mapPath q).eval ≫
      liftHom F f ◁ ((inclusionEvalIso F q).hom ≫ (lift F).map₂ eg.inv)
  erw [heq, comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc,
    ← whisker_exchange_assoc,
    ← Category.assoc (eqToHom (congrArg Path.eval (F.mapPath_comp p q))),
    ← Category.assoc (eqToHom (congrArg Path.eval (F.mapPath_comp p q)) ≫ _),
    ← Category.assoc ((eqToHom (congrArg Path.eval (F.mapPath_comp p q)) ≫ _) ≫ _),
    ← hcomp]
  have heq₂ :
      eqToHom (congrArg (fun r ↦ liftHom F (inclusionPathAux r)) (normalizeAux_nil_comp f g)) =
        (lift F).map₂ (eqToHom (congrArg inclusionPathAux (normalizeAux_nil_comp f g))) := by
    erw [(lift F).toPrelaxFunctor.map₂_eqToHom]
    rfl
  erw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
    ← Category.assoc (eqToHom (congrArg (fun r ↦ (F.mapPath r).eval) (normalizeAux_nil_comp f g))),
    ← Category.assoc (eqToHom (congrArg (fun r ↦ (F.mapPath r).eval) (normalizeAux_nil_comp f g))),
    ← hnat, Category.assoc, Category.assoc, heq₂]
  have hfree : (lift F).map₂ efg.inv =
      (lift F).map₂ (eqToHom (congrArg inclusionPathAux (normalizeAux_nil_comp f g))) ≫
        (lift F).map₂ (inclusionMapCompAux p q).hom ≫
        (lift F).map₂ ef.inv ▷ liftHom F (inclusionPathAux q) ≫
        liftHom F f ◁ (lift F).map₂ eg.inv := by
    have hr : efg.inv =
        eqToHom (congrArg inclusionPathAux (normalizeAux_nil_comp f g)) ≫
          (inclusionMapCompAux p q).hom ≫ ef.inv ▷ inclusionPathAux q ≫ f ◁ eg.inv :=
      Subsingleton.elim _ _
    rw [hr]
    erw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp,
      Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left]
    repeat erw [lift_mapComp]
    simp only [Iso.refl_hom, Iso.refl_inv]
    repeat (first | erw [Category.id_comp] | erw [Category.comp_id])
    rfl
  erw [← hfree]
  rfl

/-- Appending a generating arrow on the right acts on `evalNormalizeIso` by `Quiver.Path.evalCons`
and right whiskering. -/
theorem evalNormalizeIso_comp_of {a : FreeBicategory Q} {b c : Q}
    (f : a ⟶ (b : FreeBicategory Q)) (g : b ⟶ c) :
    evalNormalizeIso F (f ≫ Hom.of g) =
      Path.evalCons (F.mapPath (normalizeAux Path.nil f)) (F.map g) ≪≫
        whiskerRightIso (evalNormalizeIso F f) (F.map g) := by
  have h := evalNormalizeIso_comp F f (Hom.of g)
  erw [evalNormalizeIso_of] at h
  -- `normalizeAux Path.nil (Hom.of g)` is `g.toPath`, whose `mapPath` is `(F.map g).toPath`.
  change evalNormalizeIso F (f ≫ Hom.of g) =
      Iso.refl _ ≪≫ Path.evalComp (F.mapPath (normalizeAux Path.nil f)) (F.map g).toPath ≪≫
        whiskerRightIso (evalNormalizeIso F f) (F.map g) ≪≫
        whiskerLeftIso (liftHom F f) (Iso.refl (F.map g)) at h
  erw [Path.evalComp_toPath] at h
  rw [h]
  ext
  -- Align `FreeBicategory Q` and `Q` endpoints when cancelling the flanking `Iso.refl`s.
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom,
    whiskerLeft_id, Category.comp_id, Category.id_comp]
  rfl

/-- A binary composite of generating arrows needs no bracketing comparison. -/
@[simp]
theorem evalNormalizeIso_of_comp_of {a b c : Q} (f : a ⟶ b) (g : b ⟶ c) :
    evalNormalizeIso F (Hom.of f ≫ Hom.of g) = Iso.refl (F.map f ≫ F.map g) := by
  erw [evalNormalizeIso_comp_of]
  erw [evalNormalizeIso_of]
  ext
  -- Expose the length-one mapped path `(F.map f).toPath` for `Path.evalCons_cons`.
  change (Path.evalCons (Path.nil.cons (F.map f)) (F.map g)).hom ≫
      (Iso.refl (F.map f) ▷ᵢ F.map g).hom = 𝟙 (F.map f ≫ F.map g)
  erw [Path.evalCons_cons]
  simp

/-- A left-associated triple composite of generating arrows needs no bracketing comparison. -/
@[simp]
theorem evalNormalizeIso_of_comp_of_comp_of_left {a b c d : Q}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    evalNormalizeIso F ((Hom.of f ≫ Hom.of g) ≫ Hom.of h) =
      Iso.refl ((F.map f ≫ F.map g) ≫ F.map h) := by
  erw [evalNormalizeIso_comp_of, evalNormalizeIso_of_comp_of]
  ext
  -- Expose the length-two mapped path for `Path.evalCons_cons`.
  change (Path.evalCons ((Path.nil.cons (F.map f)).cons (F.map g)) (F.map h)).hom ≫
      (Iso.refl (F.map f ≫ F.map g) ▷ᵢ F.map h).hom = 𝟙 ((F.map f ≫ F.map g) ≫ F.map h)
  erw [Path.evalCons_cons]
  simp

/-- For a right-associated triple composite of generating arrows, `evalNormalizeIso` is the
associator. -/
@[simp]
theorem evalNormalizeIso_of_comp_of_comp_of_right {a b c d : Q}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    evalNormalizeIso F (Hom.of f ≫ (Hom.of g ≫ Hom.of h)) = α_ (F.map f) (F.map g) (F.map h) := by
  have hc := evalNormalizeIso_comp F (Hom.of f) (Hom.of g ≫ Hom.of h)
  erw [evalNormalizeIso_of, evalNormalizeIso_of_comp_of] at hc
  -- `normalizeAux Path.nil` maps `Hom.of f` and `Hom.of g ≫ Hom.of h` to `[f]` and `[g, h]`.
  change evalNormalizeIso F (Hom.of f ≫ (Hom.of g ≫ Hom.of h)) =
      Iso.refl _ ≪≫
        Path.evalComp (Path.nil.cons (F.map f)) ((Path.nil.cons (F.map g)).cons (F.map h)) ≪≫
        whiskerRightIso (Iso.refl _) (F.map g ≫ F.map h) ≪≫
        whiskerLeftIso (F.map f) (Iso.refl _) at hc
  erw [Path.evalComp_cons_toPath_cons Path.nil (F.map f) (F.map g) (F.map h)] at hc
  rw [hc]
  ext
  simp

/-- Conjugating left path whiskering by `evalNormalizeIso` yields left whiskering on
`FreeBicategory.liftHom`. -/
theorem homCongr_evalNormalizeIso_whiskerLeftEval
    (f : a ⟶ b) {g g' : b ⟶ c}
    (θ : (F.mapPath (normalizeAux Path.nil g)).eval ⟶
      (F.mapPath (normalizeAux Path.nil g')).eval) :
    Iso.homCongr (evalNormalizeIso F (f ≫ g)) (evalNormalizeIso F (f ≫ g'))
        (eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g)) ≫
          Path.whiskerLeftEval (F.mapPath (normalizeAux Path.nil f)) θ ≫
          eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g')).symm) =
      liftHom F f ◁ Iso.homCongr (evalNormalizeIso F g) (evalNormalizeIso F g') θ := by
  -- The `FreeBicategory Q` object synonym requires `erw` to match `evalNormalizeIso_comp`.
  rw [Iso.homCongr_apply, Iso.homCongr_apply]
  conv_lhs =>
    erw [evalNormalizeIso_comp, evalNormalizeIso_comp,
      Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_inv, Iso.trans_inv, Iso.trans_inv,
      eqToIso.hom, eqToIso.inv, whiskerRightIso_hom, whiskerRightIso_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Path.evalComp_hom_naturality_right_assoc, Iso.inv_hom_id_assoc,
    ← whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ← whiskerLeft_comp, ← whiskerLeft_comp]

/-- Conjugating right path whiskering by `evalNormalizeIso` yields right whiskering on
`FreeBicategory.liftHom`. -/
theorem homCongr_evalNormalizeIso_whiskerRightEval
    {f f' : a ⟶ b}
    (η : (F.mapPath (normalizeAux Path.nil f)).eval ⟶
      (F.mapPath (normalizeAux Path.nil f')).eval)
    (g : b ⟶ c) :
    Iso.homCongr (evalNormalizeIso F (f ≫ g)) (evalNormalizeIso F (f' ≫ g))
        (eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g)) ≫
          Path.whiskerRightEval η (F.mapPath (normalizeAux Path.nil g)) ≫
          eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f' g)).symm) =
      Iso.homCongr (evalNormalizeIso F f) (evalNormalizeIso F f') η ▷ liftHom F g := by
  -- The `FreeBicategory Q` object synonym requires `erw` to match `evalNormalizeIso_comp`.
  rw [Iso.homCongr_apply, Iso.homCongr_apply]
  conv_lhs =>
    erw [evalNormalizeIso_comp, evalNormalizeIso_comp,
      Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_inv, Iso.trans_inv, Iso.trans_inv,
      eqToIso.hom, eqToIso.inv, whiskerRightIso_hom, whiskerRightIso_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Path.evalComp_hom_naturality_left_assoc, Iso.inv_hom_id_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id, ← comp_whiskerRight,
    ← comp_whiskerRight]

/-- Conjugating horizontal pasting of path 2-cells by `evalNormalizeIso` yields horizontal pasting
on `FreeBicategory.liftHom`. -/
theorem homCongr_evalNormalizeIso_hcomp
    {f f' : a ⟶ b} {g g' : b ⟶ c}
    (α : (F.mapPath (normalizeAux Path.nil f)).eval ⟶
      (F.mapPath (normalizeAux Path.nil f')).eval)
    (β : (F.mapPath (normalizeAux Path.nil g)).eval ⟶
      (F.mapPath (normalizeAux Path.nil g')).eval) :
    Iso.homCongr (evalNormalizeIso F (f ≫ g)) (evalNormalizeIso F (f' ≫ g'))
        (eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g)) ≫
          (Path.whiskerRightEval α (F.mapPath (normalizeAux Path.nil g)) ≫
            Path.whiskerLeftEval (F.mapPath (normalizeAux Path.nil f')) β) ≫
          eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f' g')).symm) =
      Iso.homCongr (evalNormalizeIso F f) (evalNormalizeIso F f') α ▷ liftHom F g ≫
        liftHom F f' ◁ Iso.homCongr (evalNormalizeIso F g) (evalNormalizeIso F g') β := by
  have hsplit :
      eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g)) ≫
          (Path.whiskerRightEval α (F.mapPath (normalizeAux Path.nil g)) ≫
            Path.whiskerLeftEval (F.mapPath (normalizeAux Path.nil f')) β) ≫
          eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f' g')).symm =
        (eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g)) ≫
            Path.whiskerRightEval α (F.mapPath (normalizeAux Path.nil g)) ≫
            eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f' g)).symm) ≫
          (eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f' g)) ≫
            Path.whiskerLeftEval (F.mapPath (normalizeAux Path.nil f')) β ≫
            eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f' g')).symm) := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hsplit]
  -- Match `Iso.homCongr_comp` across the `FreeBicategory Q` object synonym.
  erw [Iso.homCongr_comp _ (evalNormalizeIso F (f' ≫ g)),
    homCongr_evalNormalizeIso_whiskerRightEval, homCongr_evalNormalizeIso_whiskerLeftEval]
  rfl

/-- Inverse `evalNormalizeIso` conjugation turns left whiskering on `FreeBicategory.liftHom` into
left path whiskering. -/
theorem homCongr_evalNormalizeIso_symm_whiskerLeft
    (f : a ⟶ b) {g g' : b ⟶ c} (θ : liftHom F g ⟶ liftHom F g') :
    (Iso.homCongr (evalNormalizeIso F (f ≫ g)) (evalNormalizeIso F (f ≫ g'))).symm
        (liftHom F f ◁ θ) =
      eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g)) ≫
        Path.whiskerLeftEval (F.mapPath (normalizeAux Path.nil f))
          ((Iso.homCongr (evalNormalizeIso F g) (evalNormalizeIso F g')).symm θ) ≫
        eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g')).symm := by
  erw [Equiv.symm_apply_eq, homCongr_evalNormalizeIso_whiskerLeftEval, Equiv.apply_symm_apply]

/-- Inverse `evalNormalizeIso` conjugation turns right whiskering on `FreeBicategory.liftHom` into
right path whiskering. -/
theorem homCongr_evalNormalizeIso_symm_whiskerRight
    {f f' : a ⟶ b} (η : liftHom F f ⟶ liftHom F f') (g : b ⟶ c) :
    (Iso.homCongr (evalNormalizeIso F (f ≫ g)) (evalNormalizeIso F (f' ≫ g))).symm
        (η ▷ liftHom F g) =
      eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g)) ≫
        Path.whiskerRightEval
          ((Iso.homCongr (evalNormalizeIso F f) (evalNormalizeIso F f')).symm η)
          (F.mapPath (normalizeAux Path.nil g)) ≫
        eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f' g)).symm := by
  erw [Equiv.symm_apply_eq, homCongr_evalNormalizeIso_whiskerRightEval, Equiv.apply_symm_apply]

/-- Inverse `evalNormalizeIso` conjugation turns horizontal pasting on `FreeBicategory.liftHom`
into horizontal pasting of path 2-cells. -/
theorem homCongr_evalNormalizeIso_symm_hcomp
    {f f' : a ⟶ b} {g g' : b ⟶ c}
    (α : liftHom F f ⟶ liftHom F f') (β : liftHom F g ⟶ liftHom F g') :
    (Iso.homCongr (evalNormalizeIso F (f ≫ g)) (evalNormalizeIso F (f' ≫ g'))).symm
        (α ▷ liftHom F g ≫ liftHom F f' ◁ β) =
      eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f g)) ≫
        (Path.whiskerRightEval
            ((Iso.homCongr (evalNormalizeIso F f) (evalNormalizeIso F f')).symm α)
            (F.mapPath (normalizeAux Path.nil g)) ≫
          Path.whiskerLeftEval (F.mapPath (normalizeAux Path.nil f'))
            ((Iso.homCongr (evalNormalizeIso F g) (evalNormalizeIso F g')).symm β)) ≫
        eqToHom (congrArg Path.eval (mapPath_normalizeAux_nil_comp F f' g')).symm := by
  erw [Equiv.symm_apply_eq, homCongr_evalNormalizeIso_hcomp,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- Rebracketing after conjugating by `evalNormalizeIso` agrees with conjugating by
`evalNormalizeIso` at the rebracketed endpoints. -/
theorem homCongr_rebracketIso_homCongr_evalNormalizeIso
    {f f' g g' : a ⟶ b}
    (hf : normalizeAux Path.nil f = normalizeAux Path.nil f')
    (hg : normalizeAux Path.nil g = normalizeAux Path.nil g')
    (α : (F.mapPath (normalizeAux Path.nil f)).eval ⟶
      (F.mapPath (normalizeAux Path.nil g)).eval) :
    Iso.homCongr (rebracketIso F hf) (rebracketIso F hg)
        (Iso.homCongr (evalNormalizeIso F f) (evalNormalizeIso F g) α) =
      Iso.homCongr (evalNormalizeIso F f') (evalNormalizeIso F g')
        (eqToHom (congrArg (fun p ↦ (F.mapPath p).eval) hf.symm) ≫ α ≫
          eqToHom (congrArg (fun p ↦ (F.mapPath p).eval) hg)) := by
  simp [rebracketIso, Iso.homCongr_apply, Category.assoc]

/-- Canonical changes of bracketings commute with left whiskering of arbitrary 2-cells in the
target bicategory. -/
theorem homCongr_rebracketIso_whiskerLeft
    {f f' : a ⟶ b} {i i' j j' : b ⟶ c}
    (hf : normalizeAux Path.nil f = normalizeAux Path.nil f')
    (hi : normalizeAux Path.nil i = normalizeAux Path.nil i')
    (hj : normalizeAux Path.nil j = normalizeAux Path.nil j')
    (β : liftHom F i ⟶ liftHom F j) :
    Iso.homCongr
        (rebracketIso F ((normalizeAux_nil_comp f i).trans
          ((congrArg₂ Path.comp hf hi).trans (normalizeAux_nil_comp f' i').symm)))
        (rebracketIso F ((normalizeAux_nil_comp f j).trans
          ((congrArg₂ Path.comp hf hj).trans (normalizeAux_nil_comp f' j').symm)))
        (liftHom F f ◁ β) =
      liftHom F f' ◁ Iso.homCongr (rebracketIso F hi) (rebracketIso F hj) β := by
  have h := homCongr_rebracketIso_hcomp F hf hf hi hj (𝟙 (liftHom F f)) β
  simpa using h

/-- Canonical changes of bracketings commute with right whiskering of arbitrary 2-cells in the
target bicategory. -/
theorem homCongr_rebracketIso_whiskerRight
    {f f' g g' : a ⟶ b} {i i' : b ⟶ c}
    (hf : normalizeAux Path.nil f = normalizeAux Path.nil f')
    (hg : normalizeAux Path.nil g = normalizeAux Path.nil g')
    (hi : normalizeAux Path.nil i = normalizeAux Path.nil i')
    (α : liftHom F f ⟶ liftHom F g) :
    Iso.homCongr
        (rebracketIso F ((normalizeAux_nil_comp f i).trans
          ((congrArg₂ Path.comp hf hi).trans (normalizeAux_nil_comp f' i').symm)))
        (rebracketIso F ((normalizeAux_nil_comp g i).trans
          ((congrArg₂ Path.comp hg hi).trans (normalizeAux_nil_comp g' i').symm)))
        (α ▷ liftHom F i) =
      Iso.homCongr (rebracketIso F hf) (rebracketIso F hg) α ▷ liftHom F i' := by
  have h := homCongr_rebracketIso_hcomp F hf hg hi hi α (𝟙 (liftHom F i))
  simpa using h

end CategoryTheory.Prefunctor
