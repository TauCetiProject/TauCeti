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
of those 2-cells is involved.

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

end CategoryTheory.Prefunctor
