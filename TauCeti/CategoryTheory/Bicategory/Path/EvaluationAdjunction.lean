/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Transport
public import TauCeti.CategoryTheory.Bicategory.Path.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Path.Functor

/-!
# Specified adjunctions under path evaluation

An adjunction between arbitrary paths corresponds to an adjunction between their evaluated
1-cells. Evaluation inserts the concatenation comparison in the unit and its inverse in the
counit. Conversely, these comparisons lift a specified adjunction to the paths. Both round
trips recover the full unit and counit, even when one of the paths is empty.

The inverse first transfers the adjunction to singleton paths, then changes both adjoints
along their representation isomorphisms. No strictness of the ambient bicategory is assumed.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.5 and comparisons 2.7, 2.9–2.10.
-/

public section

open CategoryTheory CategoryTheory.Bicategory Quiver

universe w v u

namespace TauCeti.Bicategory.Paths

variable {B : Type u} [Bicategory.{w, v} B] {a b : Paths B}
  (p : a ⟶ b) (q : b ⟶ a)

/-- Lift an adjunction of evaluated arrows to the given paths, using the identity
2-cells comparing each path with its singleton representative. -/
def liftAdjunction (adj : p.eval ⊣ q.eval) : p ⊣ q :=
  (adj.toPaths.ofIsoLeft (representationIso p).symm).ofIsoRight (representationIso q).symm

/-- The lifted unit inserts the inverse concatenation comparison. -/
@[simp]
theorem liftAdjunction_unit (adj : p.eval ⊣ q.eval) :
    (liftAdjunction p q adj).unit = adj.unit ≫ (Path.evalComp p q).inv := by
  -- Normalize the singleton pseudofunctor in the dependent types of the comparison isomorphisms.
  dsimp only [liftAdjunction, singleton]
  erw [Adjunction.ofIsoRight_unit, Adjunction.ofIsoLeft_unit,
    Iso.symm_hom, Iso.symm_hom, representationIso_inv, representationIso_inv]
  rw [Adjunction.toPaths_unit]
  erw [comp₂_def, comp₂_def, whiskerRight_def, whiskerLeft_def]
  erw [Path.whiskerRightEval_def, Path.whiskerLeftEval_def]
  -- Re-elaborate the evaluated composites in B rather than in a path hom-category.
  change (adj.unit ≫ (Path.evalComp p.eval.toPath q.eval.toPath).hom ≫
    𝟙 p.eval ▷ q.eval.toPath.eval ≫ (Path.evalComp p q.eval.toPath).inv) ≫
      (Path.evalComp p q.eval.toPath).hom ≫ p.eval ◁ 𝟙 q.eval ≫ (Path.evalComp p q).inv = _
  erw [Path.evalComp_toPath p.eval.toPath q.eval, Path.evalCons_cons]
  simp [Category.assoc]

/-- The lifted counit inserts the concatenation comparison. -/
@[simp]
theorem liftAdjunction_counit (adj : p.eval ⊣ q.eval) :
    (liftAdjunction p q adj).counit = (Path.evalComp q p).hom ≫ adj.counit := by
  -- Normalize the singleton pseudofunctor before rewriting the path transport.
  dsimp only [liftAdjunction, singleton]
  erw [Adjunction.ofIsoRight_counit, Adjunction.ofIsoLeft_counit,
    Iso.symm_inv, Iso.symm_inv, representationIso_hom, representationIso_hom]
  rw [Adjunction.toPaths_counit]
  erw [comp₂_def, comp₂_def, whiskerRight_def, whiskerLeft_def]
  erw [Path.whiskerRightEval_def, Path.whiskerLeftEval_def]
  -- Re-elaborate the evaluated composites in the ambient hom-category.
  change ((Path.evalComp q p).hom ≫ 𝟙 q.eval ▷ p.eval ≫
    (Path.evalComp q.eval.toPath p).inv) ≫
      (((Path.evalComp q.eval.toPath p).hom ≫ q.eval.toPath.eval ◁ 𝟙 p.eval ≫
        (Path.evalComp q.eval.toPath p.eval.toPath).inv) ≫ adj.counit) = _
  erw [Path.evalComp_toPath q.eval.toPath p.eval, Path.evalCons_cons]
  -- Name the counit at the comparison's target so the category instance is fixed before simp.
  let ε : q.eval.toPath.eval ≫ p.eval ⟶ 𝟙 b.as := adj.counit
  change ((Path.evalComp q p).hom ≫ 𝟙 q.eval ▷ p.eval ≫
    (Path.evalComp q.eval.toPath p).inv) ≫
      (((Path.evalComp q.eval.toPath p).hom ≫ q.eval.toPath.eval ◁ 𝟙 p.eval ≫
        𝟙 (q.eval ≫ p.eval)) ≫ ε) = (Path.evalComp q p).hom ≫ ε
  simp only [id_whiskerRight, Path.eval_toPath, Category.id_comp, whiskerLeft_id,
    Category.comp_id, Category.assoc]
  erw [Iso.inv_hom_id_assoc]

/-- Evaluation and lifting are inverse on the full specified adjunction data. -/
def evaluationAdjunctionEquiv : (p ⊣ q) ≃ (p.eval ⊣ q.eval) where
  toFun := (evaluation B).mapAdjunction
  invFun := liftAdjunction p q
  left_inv adj := by
    -- Name the unit and counit with their ambient types to normalize path composition.
    let η : 𝟙 a.as ⟶ Path.eval (p.comp q) := adj.unit
    let ε : Path.eval (q.comp p) ⟶ 𝟙 b.as := adj.counit
    ext
    · erw [liftAdjunction_unit, Pseudofunctor.mapAdjunction_unit]
      change (𝟙 (𝟙 a.as) ≫ η ≫ (Path.evalComp p q).hom) ≫ (Path.evalComp p q).inv = η
      simp
    · erw [liftAdjunction_counit, Pseudofunctor.mapAdjunction_counit]
      change (Path.evalComp q p).hom ≫ (Path.evalComp q p).inv ≫ ε ≫ 𝟙 (𝟙 b.as) = ε
      simp
  right_inv adj := by
    ext
    · erw [Pseudofunctor.mapAdjunction_unit, liftAdjunction_unit]
      -- Evaluation is the identity on ambient cells; normalize its dependent source type.
      change 𝟙 (𝟙 a.as) ≫ (adj.unit ≫ (Path.evalComp p q).inv) ≫
        (Path.evalComp p q).hom = adj.unit
      simp
    · erw [Pseudofunctor.mapAdjunction_counit, liftAdjunction_counit]
      -- The same normalization identifies the two ambient counits.
      change (Path.evalComp q p).inv ≫ ((Path.evalComp q p).hom ≫ adj.counit) ≫
        𝟙 (𝟙 b.as) = adj.counit
      simp

/-- Evaluation acts by Mathlib's pseudofunctor action on adjunctions. -/
@[simp]
theorem evaluationAdjunctionEquiv_apply (adj : p ⊣ q) :
    evaluationAdjunctionEquiv p q adj = (evaluation B).mapAdjunction adj := (rfl)

/-- The inverse correspondence is the specified lift to the original paths. -/
@[simp]
theorem evaluationAdjunctionEquiv_symm_apply (adj : p.eval ⊣ q.eval) :
    (evaluationAdjunctionEquiv p q).symm adj = liftAdjunction p q adj := (rfl)

end TauCeti.Bicategory.Paths
