/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.RigidObject.Pairing

/-!
# Naturality of the normalization comparison in the generators

Let `C` be a rigid monoidal category and `f g : α → C` two assignments of objects to generators,
related by isomorphisms `e a : f a ≅ g a`. These extend letterwise to isomorphisms
`TauCeti.WindingWord.evalIso e L : eval f L ≅ eval g L` between the evaluations of every winding
word: the letter `(a, n)` is sent to the iterated dual isomorphism
`TauCeti.iteratedDualMapIso n (e a)`. This is the word-level counterpart of the extension
`TauCeti.RigidObject.evalIso` to formal rigid objects.

The structure comparisons of word evaluation are natural for these extensions:

* `TauCeti.WindingWord.evalAppendIso_hom_naturality`: splitting the evaluation of a concatenation;
* `TauCeti.WindingWord.rightMate_evalIso_inv` and `TauCeti.WindingWord.leftMate_evalIso_inv`:
  on a dual word, the extension is the mate of the inverse extension with respect to the nested
  pairings, so the nested cups and caps are respected;
* `TauCeti.WindingWord.evalRightDualIso_hom_naturality` and
  `TauCeti.WindingWord.evalLeftDualIso_hom_naturality`: the comparison of the chosen dual of an
  evaluated word with the evaluated dual word.

Consequently (`TauCeti.RigidObject.normalizeIso_hom_naturality`) the normalization comparison
`TauCeti.RigidObject.normalizeIso f X : eval f X ≅ eval f X.normalize` is natural in `f`: it
intertwines the extensions of `e` to the formal rigid object `X` and to its winding word.

## References

* A. Joyal and R. Street, *Planar diagrams and tensor algebra*, unpublished manuscript (1988), §2.
-/

public section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Whiskering a naturality square on the left by a morphism, through the inverse associator. -/
private theorem whiskerLeft_comp_associator_inv_comp_tensorHom {I I' P Q Q' R R' P' : C}
    (φ : I ⟶ I') {a : P ⟶ Q ⊗ R} {b : Q ⟶ Q'} {c : R ⟶ R'} {d : P ⟶ P'} {a' : P' ⟶ Q' ⊗ R'}
    (h : a ≫ (b ⊗ₘ c) = d ≫ a') :
    (I ◁ a ≫ (α_ I Q R).inv) ≫ ((φ ⊗ₘ b) ⊗ₘ c) = (φ ⊗ₘ d) ≫ I' ◁ a' ≫ (α_ I' Q' R').inv := by
  rw [Category.assoc, ← associator_inv_naturality, whiskerLeft_comp_tensorHom_assoc, h,
    tensorHom_comp_whiskerLeft_assoc]

variable [RigidCategory C]

namespace WindingWord

variable {α : Type w} {f g h : α → C}

/-- Isomorphisms `e a : f a ≅ g a` between the images of the generators extend letterwise to
isomorphisms between the evaluations of every winding word: the letter `(a, n)` is sent to the
iterated dual isomorphism `iteratedDualMapIso n (e a)`. -/
def evalIso (e : ∀ a, f a ≅ g a) : (L : WindingWord α) → eval f L ≅ eval g L
  | [] => Iso.refl _
  | p :: L => iteratedDualMapIso p.2 (e p.1) ⊗ᵢ evalIso e L

@[simp] theorem evalIso_nil (e : ∀ a, f a ≅ g a) : evalIso e [] = Iso.refl (eval f []) := (rfl)

@[simp] theorem evalIso_cons (e : ∀ a, f a ≅ g a) (p : α × ℤ) (L : WindingWord α) :
    evalIso e (p :: L) = iteratedDualMapIso p.2 (e p.1) ⊗ᵢ evalIso e L := (rfl)

/-- The extension of the identity isomorphisms is the identity. -/
@[simp] theorem evalIso_refl (L : WindingWord α) :
    evalIso (fun a ↦ Iso.refl (f a)) L = Iso.refl (eval f L) := by
  induction L with
  | nil => rfl
  | cons p L ih => ext; simp [ih]

/-- The extension of composite isomorphisms is the composite of the extensions. -/
@[simp] theorem evalIso_trans (e : ∀ a, f a ≅ g a) (e' : ∀ a, g a ≅ h a) (L : WindingWord α) :
    evalIso (fun a ↦ e a ≪≫ e' a) L = evalIso e L ≪≫ evalIso e' L := by
  induction L with
  | nil => ext; simp
  | cons p L ih => ext; simp [ih]

/-- The extension of inverse isomorphisms is the inverse of the extension. -/
@[simp] theorem evalIso_symm (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    evalIso (fun a ↦ (e a).symm) L = (evalIso e L).symm := by
  induction L with
  | nil => ext; simp
  | cons p L ih => ext; simp [ih]

/-- Equal words give the same extension, up to the identifications of their evaluations. -/
theorem evalIso_hom_congr (e : ∀ a, f a ≅ g a) {L M : WindingWord α} (h : L = M) :
    (evalIso e L).hom = eqToHom (by rw [h]) ≫ (evalIso e M).hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The splitting of the evaluation of a concatenation is natural in the generators. -/
@[reassoc]
theorem evalAppendIso_hom_naturality (e : ∀ a, f a ≅ g a) (L M : WindingWord α) :
    (evalAppendIso f L M).hom ≫ ((evalIso e L).hom ⊗ₘ (evalIso e M).hom) =
      (evalIso e (L ++ M)).hom ≫ (evalAppendIso g L M).hom := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.cons_append, evalAppendIso_cons, Iso.trans_hom, whiskerLeftIso_hom,
      Iso.symm_hom, evalIso_cons, tensorIso_hom]
    exact whiskerLeft_comp_associator_inv_comp_tensorHom _ ih

/-- The splitting of the evaluation of a concatenation is natural in the generators, in its
inverse form. -/
@[reassoc]
theorem evalAppendIso_inv_naturality (e : ∀ a, f a ≅ g a) (L M : WindingWord α) :
    ((evalIso e L).hom ⊗ₘ (evalIso e M).hom) ≫ (evalAppendIso g L M).inv =
      (evalAppendIso f L M).inv ≫ (evalIso e (L ++ M)).hom := by
  rw [Iso.comp_inv_eq, Category.assoc, ← evalAppendIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- Appending one letter, split off through the right unitor, is natural in the generators. -/
@[reassoc]
theorem evalAppendIso_singleton_hom_naturality (e : ∀ a, f a ≅ g a) (L : WindingWord α)
    (q : α × ℤ) :
    (evalAppendIso f L [q] ≪≫ whiskerLeftIso (Y := eval f [q]) (eval f L) (ρ_ _)).hom ≫
        ((evalIso e L).hom ⊗ₘ (iteratedDualMapIso q.2 (e q.1)).hom) =
      (evalIso e (L ++ [q])).hom ≫
        (evalAppendIso g L [q] ≪≫ whiskerLeftIso (Y := eval g [q]) (eval g L) (ρ_ _)).hom := by
  have h := evalAppendIso_hom_naturality_assoc e L [q]
    (eval g L ◁ (ρ_ (iteratedDual q.2 (g q.1))).hom)
  rw [evalIso_cons, evalIso_nil] at h
  dsimp only [eval_cons, eval_nil] at h
  rw [tensorIso_hom, Iso.refl_hom, tensorHom_id, tensorHom_comp_whiskerLeft,
    rightUnitor_naturality, ← whiskerLeft_comp_tensorHom] at h
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc]
  exact h

/-- The extension of isomorphisms to a right dual word is the mate of the inverse of the
extension to the word, with respect to the nested pairings. -/
theorem rightMate_evalIso_inv (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    ExactPairing.rightMate (rightDualExactPairing g L) (rightDualExactPairing f L)
      (evalIso e L).inv = (evalIso e L.rightDual).hom := by
  induction L with
  | nil =>
    rw [rightDualExactPairing_nil, rightDualExactPairing_nil]
    refine (ExactPairing.rightMate_exactPairingCongrRight _ _ _ _ _).trans ?_
    rw [evalIso_hom_congr e rightDual_nil]
    simp only [evalIso_nil, Iso.refl_inv, eqToIso.hom, eqToIso.inv, Iso.refl_hom]
    dsimp only [eval_nil]
    rw [ExactPairing.rightMate_id]
  | cons p L ih =>
    rw [rightDualExactPairing_cons, rightDualExactPairing_cons]
    refine (ExactPairing.rightMate_exactPairingCongrRight
      (X := iteratedDual p.2 (g p.1) ⊗ eval g L) (Y := iteratedDual p.2 (f p.1) ⊗ eval f L)
      _ _ _ _ _).trans ?_
    rw [evalIso_cons, tensorIso_inv, ExactPairing.rightMate_tensorHom, ih,
      rightMate_iteratedDualMapIso_inv, evalIso_hom_congr e (rightDual_cons p L), Iso.trans_hom,
      Iso.trans_inv, Category.assoc, reassoc_of% (evalAppendIso_singleton_hom_naturality e
        (rightDual L) (p.1, p.2 + 1)), Iso.hom_inv_id_assoc]
    rfl

/-- The extension of isomorphisms to a left dual word is the left mate of the inverse of the
extension to the word, with respect to the nested pairings. -/
theorem leftMate_evalIso_inv (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    ExactPairing.leftMate (leftDualExactPairing g L) (leftDualExactPairing f L)
      (evalIso e L).inv = (evalIso e L.leftDual).hom := by
  induction L with
  | nil =>
    rw [leftDualExactPairing_nil, leftDualExactPairing_nil]
    refine (ExactPairing.leftMate_exactPairingCongrLeft _ _ _ _ _).trans ?_
    rw [evalIso_hom_congr e leftDual_nil]
    simp only [evalIso_nil, Iso.refl_inv, eqToIso.hom, eqToIso.inv, Iso.refl_hom]
    dsimp only [eval_nil]
    rw [ExactPairing.leftMate_id]
  | cons p L ih =>
    rw [leftDualExactPairing_cons, leftDualExactPairing_cons]
    refine (ExactPairing.leftMate_exactPairingCongrLeft
      (X := iteratedDual p.2 (g p.1) ⊗ eval g L) (Y := iteratedDual p.2 (f p.1) ⊗ eval f L)
      _ _ _ _ _).trans ?_
    rw [evalIso_cons, tensorIso_inv, ExactPairing.leftMate_tensorHom, ih,
      leftMate_iteratedDualMapIso_inv, evalIso_hom_congr e (leftDual_cons p L), Iso.trans_hom,
      Iso.trans_inv, Category.assoc, reassoc_of% (evalAppendIso_singleton_hom_naturality e
        (leftDual L) (p.1, p.2 - 1)), Iso.hom_inv_id_assoc]
    rfl

/-- The comparison between the chosen right dual of an evaluated word and the evaluated right
dual word is natural in the generators: on the chosen duals, isomorphisms act by the adjoint mate
of the inverse. -/
@[reassoc]
theorem evalRightDualIso_hom_naturality (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    (evalRightDualIso f L).hom ≫ (evalIso e L.rightDual).hom =
      (evalIso e L).invᘁ ≫ (evalRightDualIso g L).hom := by
  rw [evalRightDualIso_eq_rightDualIso, evalRightDualIso_eq_rightDualIso, ← rightMate_evalIso_inv,
    ExactPairing.rightDualIso_hom, ExactPairing.rightDualIso_hom, rightAdjointMate_eq_rightMate,
    ← ExactPairing.comp_rightMate, ← ExactPairing.comp_rightMate, Category.comp_id,
    Category.id_comp]

/-- The comparison between the chosen left dual of an evaluated word and the evaluated left dual
word is natural in the generators: on the chosen duals, isomorphisms act by the left adjoint mate
of the inverse. -/
@[reassoc]
theorem evalLeftDualIso_hom_naturality (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    (evalLeftDualIso f L).hom ≫ (evalIso e L.leftDual).hom =
      (ᘁ(evalIso e L).inv) ≫ (evalLeftDualIso g L).hom := by
  rw [evalLeftDualIso_eq_leftDualIso, evalLeftDualIso_eq_leftDualIso, ← leftMate_evalIso_inv,
    ExactPairing.leftDualIso_hom, ExactPairing.leftDualIso_hom, leftAdjointMate_eq_leftMate,
    ← ExactPairing.comp_leftMate, ← ExactPairing.comp_leftMate, Category.comp_id,
    Category.id_comp]

end WindingWord

namespace RigidObject

variable {α : Type w} {f g : α → C}

variable {α : Type w} {f g : α → C}

/-- The normalization comparison is natural in the generators: isomorphisms `e a : f a ≅ g a`
act on a formal rigid object by `RigidObject.evalIso` and on its winding word by
`WindingWord.evalIso`, and the normalization comparisons intertwine the two actions. -/
@[reassoc]
theorem normalizeIso_hom_naturality (e : ∀ a, f a ≅ g a) (X : RigidObject α) :
    (normalizeIso f X).hom ≫ (WindingWord.evalIso e X.normalize).hom =
      (evalIso e X).hom ≫ (normalizeIso g X).hom := by
  induction X with
  | of a =>
    rw [normalizeIso_of, normalizeIso_of, evalIso_of,
      WindingWord.evalIso_hom_congr e (normalize_of a)]
    dsimp only [eval_of]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
    dsimp only [eval_of, WindingWord.eval_cons, WindingWord.eval_nil, iteratedDual_zero]
    simp
  | unit =>
    rw [normalizeIso_unit, normalizeIso_unit, evalIso_unit,
      WindingWord.evalIso_hom_congr e normalize_unit]
    simp only [eqToIso.hom, WindingWord.evalIso_nil, Iso.refl_hom]
    simp only [eval_unit, WindingWord.eval_nil, Category.id_comp]
    -- The remaining composite of transports passes through `WindingWord.eval f []` and `𝟙_ C`,
    -- which agree only by definition, so the transports are merged by a term rather than `rw`.
    exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans _ _)
  | tensor X Y ihX ihY =>
    rw [normalizeIso_tensor, normalizeIso_tensor, evalIso_tensor,
      WindingWord.evalIso_hom_congr e (normalize_tensor X Y)]
    dsimp only [eval_tensor]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, tensorIso_hom, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Category.assoc]
    rw [← WindingWord.evalAppendIso_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc, ihX, ihY,
      ← tensorHom_comp_tensorHom_assoc]
  | rightDual X ih =>
    have h := congrArg Iso.inv (Iso.ext ih : normalizeIso f X ≪≫ WindingWord.evalIso e X.normalize =
      evalIso e X ≪≫ normalizeIso g X)
    simp only [Iso.trans_inv] at h
    rw [normalizeIso_rightDual, normalizeIso_rightDual, evalIso_rightDual,
      WindingWord.evalIso_hom_congr e (normalize_rightDual X)]
    dsimp only [eval_rightDual]
    simp only [Iso.trans_hom, Iso.rightAdjointMate_hom, Iso.symm_hom, eqToIso.hom,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
    rw [WindingWord.evalRightDualIso_hom_naturality_assoc, ← comp_rightAdjointMate_assoc, h,
      comp_rightAdjointMate_assoc]
  | leftDual X ih =>
    have h := congrArg Iso.inv (Iso.ext ih : normalizeIso f X ≪≫ WindingWord.evalIso e X.normalize =
      evalIso e X ≪≫ normalizeIso g X)
    simp only [Iso.trans_inv] at h
    rw [normalizeIso_leftDual, normalizeIso_leftDual, evalIso_leftDual,
      WindingWord.evalIso_hom_congr e (normalize_leftDual X)]
    dsimp only [eval_leftDual]
    simp only [Iso.trans_hom, Iso.leftAdjointMate_hom, Iso.symm_hom, eqToIso.hom,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
    rw [WindingWord.evalLeftDualIso_hom_naturality_assoc, ← comp_leftAdjointMate_assoc, h,
      comp_leftAdjointMate_assoc]
end RigidObject

end TauCeti
