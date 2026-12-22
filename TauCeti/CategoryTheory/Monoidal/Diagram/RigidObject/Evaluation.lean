/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.RigidObject.Substitution
public import TauCeti.CategoryTheory.Monoidal.EqToHom
public import TauCeti.CategoryTheory.Monoidal.ListTensor
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
public import TauCeti.CategoryTheory.Monoidal.Rigid.IteratedDual
public import TauCeti.CategoryTheory.Monoidal.Rigid.LeftDualFunctor

/-!
# Evaluating rigid objects and the normalization comparison

Let `C` be a rigid monoidal category and `f : α → C` an assignment of objects to generators.
A formal rigid object `X : RigidObject α` evaluates to `RigidObject.eval f X`, reading the
formal tensor, unit and duals as those of `C`, with the duals chosen by its rigid structure.
A winding word evaluates letterwise: the letter `(a, n)` becomes `TauCeti.iteratedDual n (f a)`
(from `TauCeti.CategoryTheory.Monoidal.Rigid.IteratedDual`), the `n`-fold right dual of `f a`
when `n ≥ 0` and the `-n`-fold left dual when `n < 0`, and a word is the right-associated
tensor product of its letters, closed by the unit (`WindingWord.eval`): the ordered tensor
product `TauCeti.listTensor` of the family of letters. The canonical
expression `RigidObject.ofWord L` of a word evaluates to `WindingWord.eval f L`
(`RigidObject.eval_ofWord`).

This file constructs the comparison isomorphism
`RigidObject.normalizeIso f X : RigidObject.eval f X ≅ WindingWord.eval f X.normalize`
from a formal expression to its normalized winding word. It is assembled from
the structural isomorphisms of `C`:

* `WindingWord.evalAppendIso`: concatenation of words is the tensor product, through
  associators and the left unitor;
* `WindingWord.evalRightDualIso` and `WindingWord.evalLeftDualIso`: the dual of an evaluated word
  is the evaluated dual word. The tensor order is reversed by Mathlib's `rightDualTensorIso` and
  `leftDualTensorIso`, the dual of the unit is identified with the unit, and on letters the level
  changes by one (`TauCeti.iteratedDualRightDualIso`, `TauCeti.iteratedDualLeftDualIso`). A mixed
  double dual `(ᘁY)ᘁ` or `ᘁ(Yᘁ)` is identified with `Y` by Mathlib's comparisons `rightDualIso`
  and `leftDualIso` between two duals; two duals of the same handedness are never identified, so
  the integer levels are kept.

As a consequence, two formal objects with the same normalization have isomorphic evaluations
(`RigidObject.evalIsoOfNormalizeEq`). For instance `ᘁ(Xᘁ)` and `X` do, whereas `Xᘁᘁ` and `X` have
different normalizations (`RigidObject.normalize_rightDual_rightDual_ne`), and no comparison
between them is produced. No pivotal structure is used.

Isomorphisms `e a : f a ≅ g a` between the images of the generators extend to isomorphisms
`RigidObject.evalIso e X : RigidObject.eval f X ≅ RigidObject.eval g X`, through the adjoint
mate of the inverse at a dual; this extension respects identities, composites and inverses.
On winding words they extend letterwise, to `WindingWord.evalIso e L`, which sends the letter
`(a, n)` to `TauCeti.iteratedDualMapIso n (e a)`; this extension also respects identities,
composites and inverses, and the splitting `WindingWord.evalAppendIso` is natural for it
(`WindingWord.evalAppendIso_hom_naturality`).

Evaluation is compatible with substitution: `RigidObject.eval_subst` for formal objects, and
`WindingWord.evalSubstIso` for words, which transports each replacing word through the
integer dual level of its occurrence using `WindingWord.evalDualPowIso`. On a concatenation it
is the tensor product of the comparisons of the factors (`WindingWord.evalSubstIso_append_hom`),
and on a single letter it is the comparison of the dual power of the replacing word
(`WindingWord.evalSubstIso_singleton_hom`). The splitting `WindingWord.evalAppendIso` is
associative (`WindingWord.evalAppendIso_hom_assoc`) and unital
(`WindingWord.evalAppendIso_nil_hom`, `WindingWord.evalAppendIso_nil_right_hom`).

The integer-level convention is that of Joyal and Street, *Planar diagrams and tensor
algebra*, §2: the right dual of a letter at level `n` is at level `n + 1`.
-/

public section

open CategoryTheory MonoidalCategory

universe v u w w'

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

namespace WindingWord

variable {α : Type w} {β : Type w'}

/-- Evaluate a winding word in a rigid monoidal category: the letter `(a, n)` becomes the
iterated dual `iteratedDual n (f a)`, and the word is the right-associated tensor product of its
letters, closed by the unit. In particular the empty word evaluates to `𝟙_ C`. This is the
ordered tensor product `TauCeti.listTensor` of the family of letters. -/
@[expose]
def eval (f : α → C) : WindingWord α → C :=
  listTensor fun p ↦ iteratedDual p.2 (f p.1)

@[simp] theorem eval_nil (f : α → C) : eval f [] = 𝟙_ C := rfl

@[simp] theorem eval_cons (f : α → C) (p : α × ℤ) (L : WindingWord α) :
    eval f (p :: L) = iteratedDual p.2 (f p.1) ⊗ eval f L := rfl

/-- The evaluation of a concatenation is the tensor product of the evaluations: the splitting
`TauCeti.listTensorAppendIso` of the ordered tensor product of the letters. -/
def evalAppendIso (f : α → C) (L M : WindingWord α) : eval f (L ++ M) ≅ eval f L ⊗ eval f M :=
  listTensorAppendIso _ L M

/-- The splitting of the evaluation of a concatenation is the splitting of the ordered tensor
product of the letters, so the `TauCeti.listTensorAppendIso` API applies to it. -/
theorem evalAppendIso_eq_listTensorAppendIso (f : α → C) (L M : WindingWord α) :
    evalAppendIso f L M = listTensorAppendIso (fun p : α × ℤ ↦ iteratedDual p.2 (f p.1)) L M :=
  (rfl)

@[simp] theorem evalAppendIso_nil (f : α → C) (M : WindingWord α) :
    evalAppendIso f [] M = (λ_ (eval f M)).symm :=
  listTensorAppendIso_nil _ M

@[simp] theorem evalAppendIso_cons (f : α → C) (p : α × ℤ) (L M : WindingWord α) :
    evalAppendIso f (p :: L) M =
      whiskerLeftIso (iteratedDual p.2 (f p.1)) (evalAppendIso f L M) ≪≫ (α_ _ _ _).symm :=
  listTensorAppendIso_cons _ p L M

section EvalIso

variable {f g h : α → C}

/-- Isomorphisms `e a : f a ≅ g a` between the images of the generators extend letterwise to
isomorphisms between the evaluations of every winding word: the letter `(a, n)` is sent to the
iterated dual isomorphism `iteratedDualMapIso n (e a)`, and the extension is their ordered tensor
product `TauCeti.listTensorMapIso`. -/
def evalIso (e : ∀ a, f a ≅ g a) (L : WindingWord α) : eval f L ≅ eval g L :=
  listTensorMapIso (fun p : α × ℤ ↦ iteratedDualMapIso p.2 (e p.1)) L

/-- The component of the extension is the ordered tensor product of the components on the
letters. -/
theorem evalIso_hom (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    (evalIso e L).hom = listTensorMap (fun p : α × ℤ ↦ (iteratedDualMapIso p.2 (e p.1)).hom) L :=
  listTensorMapIso_hom _ L

/-- The inverse of the extension is the ordered tensor product of the inverses on the letters. -/
theorem evalIso_inv (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    (evalIso e L).inv = listTensorMap (fun p : α × ℤ ↦ (iteratedDualMapIso p.2 (e p.1)).inv) L :=
  listTensorMapIso_inv _ L

@[simp] theorem evalIso_nil (e : ∀ a, f a ≅ g a) : evalIso e [] = Iso.refl (eval f []) :=
  listTensorMapIso_nil _

@[simp] theorem evalIso_cons (e : ∀ a, f a ≅ g a) (p : α × ℤ) (L : WindingWord α) :
    evalIso e (p :: L) = iteratedDualMapIso p.2 (e p.1) ⊗ᵢ evalIso e L :=
  listTensorMapIso_cons _ p L

/-- The extension of the identity isomorphisms is the identity. -/
@[simp] theorem evalIso_refl (L : WindingWord α) :
    evalIso (fun a ↦ Iso.refl (f a)) L = Iso.refl (eval f L) := by
  simp only [evalIso, iteratedDualMapIso_refl]
  exact listTensorMapIso_refl _ L

/-- The extension of composite isomorphisms is the composite of the extensions. -/
@[simp] theorem evalIso_trans (e : ∀ a, f a ≅ g a) (e' : ∀ a, g a ≅ h a) (L : WindingWord α) :
    evalIso (fun a ↦ e a ≪≫ e' a) L = evalIso e L ≪≫ evalIso e' L := by
  simp only [evalIso, iteratedDualMapIso_trans]
  exact listTensorMapIso_trans _ _ L

/-- The extension of inverse isomorphisms is the inverse of the extension. -/
@[simp] theorem evalIso_symm (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    evalIso (fun a ↦ (e a).symm) L = (evalIso e L).symm := by
  simp only [evalIso, iteratedDualMapIso_symm]
  exact listTensorMapIso_symm _ L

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
  rw [evalIso_hom, evalIso_hom, evalIso_hom]
  exact (listTensorAppendIso_hom_naturality _ L M).symm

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

end EvalIso

/-- The chosen right dual of an evaluated word is the evaluation of its right dual word: the
tensor order is reversed, the dual of the unit is the unit, and each level rises by one. -/
noncomputable def evalRightDualIso (f : α → C) :
    (L : WindingWord α) → (eval f L)ᘁ ≅ eval f (rightDual L)
  | [] => rightDualUnitIso C ≪≫ eqToIso (by simp)
  | p :: L =>
    rightDualTensorIso _ _ ≪≫
      (evalRightDualIso f L ⊗ᵢ (iteratedDualRightDualIso p.2 (f p.1) ≪≫ (ρ_ _).symm)) ≪≫
      (evalAppendIso f (rightDual L) [(p.1, p.2 + 1)]).symm ≪≫
      eqToIso (congrArg (eval f) (rightDual_cons p L).symm)

/-- The chosen left dual of an evaluated word is the evaluation of its left dual word: the
tensor order is reversed, the dual of the unit is the unit, and each level falls by one. -/
noncomputable def evalLeftDualIso (f : α → C) :
    (L : WindingWord α) → (ᘁ(eval f L) : C) ≅ eval f (leftDual L)
  | [] => leftDualUnitIso C ≪≫ eqToIso (by simp)
  | p :: L =>
    leftDualTensorIso _ _ ≪≫
      (evalLeftDualIso f L ⊗ᵢ (iteratedDualLeftDualIso p.2 (f p.1) ≪≫ (ρ_ _).symm)) ≪≫
      (evalAppendIso f (leftDual L) [(p.1, p.2 - 1)]).symm ≪≫
      eqToIso (congrArg (eval f) (leftDual_cons p L).symm)

@[simp] theorem evalRightDualIso_nil (f : α → C) :
    evalRightDualIso f [] =
      rightDualUnitIso C ≪≫ eqToIso (by simp) := (rfl)

@[simp] theorem evalRightDualIso_cons (f : α → C) (p : α × ℤ) (L : WindingWord α) :
    evalRightDualIso f (p :: L) =
      rightDualTensorIso _ _ ≪≫
        (evalRightDualIso f L ⊗ᵢ (iteratedDualRightDualIso p.2 (f p.1) ≪≫ (ρ_ _).symm)) ≪≫
        (evalAppendIso f (rightDual L) [(p.1, p.2 + 1)]).symm ≪≫
        eqToIso (congrArg (eval f) (rightDual_cons p L).symm) := (rfl)

@[simp] theorem evalLeftDualIso_nil (f : α → C) :
    evalLeftDualIso f [] =
      leftDualUnitIso C ≪≫ eqToIso (by simp) := (rfl)

@[simp] theorem evalLeftDualIso_cons (f : α → C) (p : α × ℤ) (L : WindingWord α) :
    evalLeftDualIso f (p :: L) =
      leftDualTensorIso _ _ ≪≫
        (evalLeftDualIso f L ⊗ᵢ (iteratedDualLeftDualIso p.2 (f p.1) ≪≫ (ρ_ _).symm)) ≪≫
        (evalAppendIso f (leftDual L) [(p.1, p.2 - 1)]).symm ≪≫
        eqToIso (congrArg (eval f) (leftDual_cons p L).symm) := (rfl)

/-- The evaluation of the `n`-th right dual word is the `n`-fold iterated right dual. -/
noncomputable def evalRightDualPowIso (f : α → C) :
    (n : ℕ) → (L : WindingWord α) → eval f (dualPow (n : ℤ) L) ≅ iteratedRightDual n (eval f L)
  | 0, L => eqToIso (by simp)
  | n + 1, L =>
    eqToIso (by simp) ≪≫
      (evalRightDualIso f (dualPow (n : ℤ) L)).symm ≪≫
      (evalRightDualPowIso f n L).symm.rightAdjointMate

/-- The evaluation of the `n`-th left dual word is the `n`-fold iterated left dual. -/
noncomputable def evalLeftDualPowIso (f : α → C) :
    (n : ℕ) → (L : WindingWord α) → eval f (dualPow (-(n : ℤ)) L) ≅ iteratedLeftDual n (eval f L)
  | 0, L => eqToIso (by simp)
  | n + 1, L =>
    eqToIso (congrArg (eval f)
        (by rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega, dualPow_sub_one])) ≪≫
      (evalLeftDualIso f (dualPow (-(n : ℤ)) L)).symm ≪≫
      (evalLeftDualPowIso f n L).symm.leftAdjointMate

/-- The evaluation of an integer dual power of a word is the iterated dual at that level. -/
noncomputable def evalDualPowIso (f : α → C) :
    (n : ℤ) → (L : WindingWord α) → eval f (dualPow n L) ≅ iteratedDual n (eval f L)
  | .ofNat n, L => evalRightDualPowIso f n L
  | .negSucc n, L =>
    eqToIso (congrArg (fun k ↦ eval f (dualPow k L))
        (by omega : Int.negSucc n = -((n + 1 : ℕ) : ℤ))) ≪≫
      evalLeftDualPowIso f (n + 1) L

/-- Substituting words for generators and then evaluating agrees, up to isomorphism, with
evaluating at the evaluated replacing words: the replacing word at level `n` is evaluated
through `n` duals (`evalDualPowIso`). -/
noncomputable def evalSubstIso (g : β → C) (F : α → WindingWord β) :
    (L : WindingWord α) → eval g (subst F L) ≅ eval (fun a ↦ eval g (F a)) L
  | [] => eqToIso (by simp)
  | p :: L =>
    eqToIso (congrArg (eval g) (subst_cons F p L)) ≪≫
      evalAppendIso g (dualPow p.2 (F p.1)) (subst F L) ≪≫
      (evalDualPowIso g p.2 (F p.1) ⊗ᵢ evalSubstIso g F L)

@[simp] theorem evalRightDualPowIso_zero (f : α → C) (L : WindingWord α) :
    evalRightDualPowIso f 0 L = eqToIso (by simp) := (rfl)

@[simp] theorem evalRightDualPowIso_succ (f : α → C) (n : ℕ) (L : WindingWord α) :
    evalRightDualPowIso f (n + 1) L =
      eqToIso (by simp) ≪≫ (evalRightDualIso f (dualPow (n : ℤ) L)).symm ≪≫
        (evalRightDualPowIso f n L).symm.rightAdjointMate := (rfl)

@[simp] theorem evalLeftDualPowIso_zero (f : α → C) (L : WindingWord α) :
    evalLeftDualPowIso f 0 L = eqToIso (by simp) := (rfl)

@[simp] theorem evalLeftDualPowIso_succ (f : α → C) (n : ℕ) (L : WindingWord α) :
    evalLeftDualPowIso f (n + 1) L =
      eqToIso (congrArg (eval f)
          (by rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega, dualPow_sub_one])) ≪≫
        (evalLeftDualIso f (dualPow (-(n : ℤ)) L)).symm ≪≫
        (evalLeftDualPowIso f n L).symm.leftAdjointMate := (rfl)

@[simp] theorem evalDualPowIso_natCast (f : α → C) (n : ℕ) (L : WindingWord α) :
    evalDualPowIso f (n : ℤ) L = evalRightDualPowIso f n L := (rfl)

@[simp] theorem evalDualPowIso_negSucc (f : α → C) (n : ℕ) (L : WindingWord α) :
    evalDualPowIso f (.negSucc n) L =
      eqToIso (congrArg (fun k ↦ eval f (dualPow k L))
          (by omega : Int.negSucc n = -((n + 1 : ℕ) : ℤ))) ≪≫
        evalLeftDualPowIso f (n + 1) L := (rfl)

@[simp] theorem evalSubstIso_nil (g : β → C) (F : α → WindingWord β) :
    evalSubstIso g F [] = eqToIso (by simp) := (rfl)

@[simp] theorem evalSubstIso_cons (g : β → C) (F : α → WindingWord β) (p : α × ℤ)
    (L : WindingWord α) :
    evalSubstIso g F (p :: L) =
      eqToIso (congrArg (eval g) (subst_cons F p L)) ≪≫
        evalAppendIso g (dualPow p.2 (F p.1)) (subst F L) ≪≫
        (evalDualPowIso g p.2 (F p.1) ⊗ᵢ evalSubstIso g F L) := (rfl)

/-- The splitting of the evaluation of `L ++ M` only depends on `M` up to transport. -/
theorem evalAppendIso_hom_congr_right (f : α → C) (L : WindingWord α) {M M' : WindingWord α}
    (h : M = M') :
    (evalAppendIso f L M).hom =
      eqToHom (by rw [h]) ≫ (evalAppendIso f L M').hom ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The splitting of the evaluation of `L ++ M` only depends on `L` up to transport. -/
theorem evalAppendIso_hom_congr_left (f : α → C) {L L' : WindingWord α} (M : WindingWord α)
    (h : L = L') :
    (evalAppendIso f L M).hom =
      eqToHom (by rw [h]) ≫ (evalAppendIso f L' M).hom ≫ eqToHom (by rw [h]) ▷ eval f M := by
  subst h
  simp

/-- Splitting the evaluation of a triple concatenation is associative up to the associator. -/
theorem evalAppendIso_hom_assoc (f : α → C) (L M N : WindingWord α) :
    (evalAppendIso f (L ++ M) N).hom ≫ (evalAppendIso f L M).hom ▷ eval f N ≫
        (α_ (eval f L) (eval f M) (eval f N)).hom =
      eqToHom (by rw [List.append_assoc]) ≫ (evalAppendIso f L (M ++ N)).hom ≫
        eval f L ◁ (evalAppendIso f M N).hom := by
  simp only [evalAppendIso_eq_listTensorAppendIso]
  exact listTensorAppendIso_hom_assoc _ L M N

/-- Splitting off `L` and then splitting `M ++ N` is splitting off `L ++ M` and then splitting
`L ++ M`, followed by the associator. -/
theorem evalAppendIso_hom_whiskerLeft_evalAppendIso_hom (f : α → C) (L M N : WindingWord α) :
    (evalAppendIso f L (M ++ N)).hom ≫ eval f L ◁ (evalAppendIso f M N).hom =
      eqToHom (by rw [List.append_assoc]) ≫ (evalAppendIso f (L ++ M) N).hom ≫
        (evalAppendIso f L M).hom ▷ eval f N ≫ (α_ (eval f L) (eval f M) (eval f N)).hom := by
  rw [evalAppendIso_hom_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Splitting off `N` and then splitting `L ++ M` is splitting off `L` and then splitting
`M ++ N`, followed by the inverse associator. -/
@[reassoc]
theorem evalAppendIso_hom_whiskerRight_evalAppendIso_hom (f : α → C) (L M N : WindingWord α) :
    (evalAppendIso f (L ++ M) N).hom ≫ (evalAppendIso f L M).hom ▷ eval f N =
      eqToHom (by rw [List.append_assoc]) ≫ (evalAppendIso f L (M ++ N)).hom ≫
        eval f L ◁ (evalAppendIso f M N).hom ≫ (α_ (eval f L) (eval f M) (eval f N)).inv := by
  rw [← reassoc_of% evalAppendIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Splitting off the empty word on the left is the inverse left unitor. -/
theorem evalAppendIso_nil_hom (f : α → C) (M : WindingWord α) :
    (evalAppendIso f [] M).hom = (λ_ (eval f M)).inv ≫ eqToHom (by rw [eval_nil]) := by
  rw [evalAppendIso_nil, Iso.symm_hom]
  erw [eqToHom_refl, Category.comp_id]

/-- Splitting off the empty word on the right is the inverse right unitor. -/
theorem evalAppendIso_nil_right_hom (f : α → C) (L : WindingWord α) :
    (evalAppendIso f L []).hom =
      eqToHom (by rw [List.append_nil]) ≫ (ρ_ (eval f L)).inv ≫
        eqToHom (by rw [eval_nil]) := by
  have h := listTensorAppendIso_nil_right_hom (fun p : α × ℤ ↦ iteratedDual p.2 (f p.1)) L
  rw [← Iso.eq_comp_inv] at h
  rw [evalAppendIso_eq_listTensorAppendIso, h]
  erw [eqToHom_refl, Category.comp_id]
  rfl

/-- The splitting of a concatenation commutes with transports of its two factors. -/
@[reassoc]
theorem evalAppendIso_hom_comp_eqToHom_comp_tensorHom (f : α → C) {A A' B B' : WindingWord α}
    (hA : A = A') (hB : B = B') {X Y : C} (φ : eval f A' ⟶ X) (ψ : eval f B' ⟶ Y) :
    (evalAppendIso f A B).hom ≫
        ((eqToHom (congrArg (eval f) hA) ≫ φ) ⊗ₘ (eqToHom (congrArg (eval f) hB) ≫ ψ)) =
      eqToHom (by rw [hA, hB]) ≫ (evalAppendIso f A' B').hom ≫ (φ ⊗ₘ ψ) := by
  subst hA hB
  simp

/-- The splitting of a concatenation commutes with a transport of its right factor. -/
@[reassoc]
theorem evalAppendIso_hom_comp_tensorHom_eqToHom_comp (f : α → C) (A : WindingWord α)
    {B B' : WindingWord α} (hB : B = B') {X Y : C} (φ : eval f A ⟶ X) (ψ : eval f B' ⟶ Y) :
    (evalAppendIso f A B).hom ≫ (φ ⊗ₘ (eqToHom (congrArg (eval f) hB) ≫ ψ)) =
      eqToHom (by rw [hB]) ≫ (evalAppendIso f A B').hom ≫ (φ ⊗ₘ ψ) := by
  subst hB
  simp

/-- Joining two words and splitting the transported concatenation is the tensor product of the
transports of the factors. -/
@[reassoc]
theorem evalAppendIso_inv_comp_eqToHom_comp_hom (f : α → C) {A A' B B' : WindingWord α}
    (hA : A = A') (hB : B = B') :
    (evalAppendIso f A B).inv ≫ eqToHom (by rw [hA, hB]) ≫ (evalAppendIso f A' B').hom =
      eqToHom (congrArg (eval f) hA) ⊗ₘ eqToHom (congrArg (eval f) hB) := by
  subst hA hB
  simp

/-- The comparison of the chosen right dual of an evaluated word with its evaluated right dual
word only depends on the word up to transport. -/
theorem evalRightDualIso_hom_congr (f : α → C) {L M : WindingWord α} (h : L = M) :
    (evalRightDualIso f L).hom =
      eqToHom (congrArg (fun L ↦ (eval f L)ᘁ) h) ≫ (evalRightDualIso f M).hom ≫
        eqToHom (congrArg (fun L ↦ eval f (rightDual L)) h.symm) := by
  subst h
  simp

/-- The comparison of the chosen left dual of an evaluated word with its evaluated left dual word
only depends on the word up to transport. -/
theorem evalLeftDualIso_hom_congr (f : α → C) {L M : WindingWord α} (h : L = M) :
    (evalLeftDualIso f L).hom =
      eqToHom (congrArg (fun L ↦ (ᘁ(eval f L) : C)) h) ≫ (evalLeftDualIso f M).hom ≫
        eqToHom (congrArg (fun L ↦ eval f (leftDual L)) h.symm) := by
  subst h
  simp

/-- At level zero the evaluation of a dual power is the transport along `dualPow_zero`. -/
@[simp] theorem evalDualPowIso_zero (f : α → C) (L : WindingWord α) :
    evalDualPowIso f 0 L = eqToIso (by simp) :=
  (evalDualPowIso_natCast f 0 L).trans (evalRightDualPowIso_zero f L)

/-- The evaluation of a dual power only depends on the level up to transport. -/
theorem evalDualPowIso_hom_congr (g : β → C) {m n : ℤ} (h : m = n) (W : WindingWord β) :
    (evalDualPowIso g m W).hom =
      eqToHom (congrArg (fun k ↦ eval g (dualPow k W)) h) ≫ (evalDualPowIso g n W).hom ≫
        eqToHom (congrArg (fun k ↦ iteratedDual k (eval g W)) h.symm) := by
  subst h
  simp

/-- At level `-(m + 1) + 1 = -m` the evaluation of a dual power is the `m`-fold left dual
comparison, up to transport. -/
theorem evalDualPowIso_negSucc_add_one_hom (g : β → C) (m : ℕ) (W : WindingWord β) :
    (evalDualPowIso g (.negSucc m + 1) W).hom =
      eqToHom (congrArg (fun k ↦ eval g (dualPow k W)) (by omega)) ≫
        (evalLeftDualPowIso g m W).hom ≫
        eqToHom (by cases m <;> rfl) := by
  cases m with
  | zero =>
    rw [evalDualPowIso_hom_congr g (show Int.negSucc 0 + 1 = ((0 : ℕ) : ℤ) from rfl),
      evalDualPowIso_natCast]
    simp only [evalLeftDualPowIso_zero, evalRightDualPowIso_zero, eqToIso.hom, eqToHom_trans]
    exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans _ _)
  | succ j =>
    rw [evalDualPowIso_hom_congr g (show Int.negSucc (j + 1) + 1 = .negSucc j from rfl),
      evalDualPowIso_negSucc, Iso.trans_hom, eqToIso.hom]
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (eqToHom_trans_assoc _ _ _)

/-- The substitution comparison only depends on the word up to transport. -/
theorem evalSubstIso_hom_congr (g : β → C) (F : α → WindingWord β) {L M : WindingWord α}
    (h : L = M) :
    (evalSubstIso g F L).hom =
      eqToHom (congrArg (fun L ↦ eval g (subst F L)) h) ≫ (evalSubstIso g F M).hom ≫
        eqToHom (congrArg (eval (fun a ↦ eval g (F a))) h.symm) := by
  subst h
  simp

/-- The inverse substitution comparison only depends on the word up to transport. -/
theorem evalSubstIso_inv_congr (g : β → C) (F : α → WindingWord β) {L M : WindingWord α}
    (h : L = M) :
    (evalSubstIso g F L).inv =
      eqToHom (congrArg (eval (fun a ↦ eval g (F a))) h) ≫ (evalSubstIso g F M).inv ≫
        eqToHom (congrArg (fun L ↦ eval g (subst F L)) h.symm) := by
  subst h
  simp

/-- On a single letter at level `n`, the substitution comparison is the comparison of the `n`-th
dual power of the replacing word followed by the inverse right unitor. -/
theorem evalSubstIso_singleton_hom (g : β → C) (F : α → WindingWord β) (a : α) (n : ℤ) :
    (evalSubstIso g F [(a, n)]).hom =
      eqToHom (congrArg (eval g) (by simp : subst F [(a, n)] = dualPow n (F a))) ≫
        (evalDualPowIso g n (F a)).hom ≫ (ρ_ _).inv ≫ eqToHom (by rw [eval_cons, eval_nil]) := by
  rw [evalSubstIso_cons]
  simp only [Iso.trans_hom, eqToIso.hom, tensorIso_hom, evalSubstIso_nil]
  rw [evalAppendIso_hom_congr_right g _ (subst_nil F), evalAppendIso_nil_right_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, tensorHom_def, whiskerLeft_eqToHom]
  rw [eqToHom_comp_whiskerRight_assoc
    (h := (eval_nil g).symm.trans (congrArg (eval g) (subst_nil F).symm))]
  rw [← rightUnitor_inv_naturality_assoc]
  simp only [eqToHom_trans]
  rfl

/-- On a single letter at level `n`, the substitution comparison followed by the right unitor is
the comparison of the `n`-th dual power of the replacing word. -/
theorem evalSubstIso_singleton_hom_comp_rightUnitor_hom (g : β → C) (F : α → WindingWord β)
    (a : α) (n : ℤ) :
    (evalSubstIso g F [(a, n)]).hom ≫ (ρ_ (iteratedDual n (eval g (F a)))).hom =
      eqToHom (congrArg (eval g) (by simp : subst F [(a, n)] = dualPow n (F a))) ≫
        (evalDualPowIso g n (F a)).hom := by
  rw [evalSubstIso_singleton_hom]
  dsimp only [eval_cons, eval_nil]
  simp

/-- The substitution comparison of a concatenation is the tensor product of the substitution
comparisons of its factors, through the splittings of both evaluations. -/
theorem evalSubstIso_append_hom (g : β → C) (F : α → WindingWord β) (L M : WindingWord α) :
    (evalSubstIso g F (L ++ M)).hom ≫ (evalAppendIso (fun a ↦ eval g (F a)) L M).hom =
      eqToHom (congrArg (eval g) (subst_append F L M)) ≫
        (evalAppendIso g (subst F L) (subst F M)).hom ≫
        ((evalSubstIso g F L).hom ⊗ₘ (evalSubstIso g F M).hom) := by
  induction L with
  | nil =>
    dsimp only [List.nil_append]
    rw [evalAppendIso_hom_congr_left g _ (subst_nil F), evalAppendIso_nil_hom,
      evalAppendIso_nil_hom, evalSubstIso_nil]
    simp only [eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, tensorHom_def,
      eqToHom_whiskerRight]
    rw [eqToHom_comp_whiskerLeft (h := (eval_nil _).symm)]
    erw [eqToHom_refl, Category.id_comp, ← leftUnitor_inv_naturality_assoc]
  | cons p L ih =>
    dsimp only [List.cons_append]
    simp only [evalSubstIso_cons, evalAppendIso_cons, Iso.trans_hom, eqToIso.hom, tensorIso_hom,
      whiskerLeftIso_hom, Iso.symm_hom]
    rw [evalAppendIso_hom_congr_left g (subst F M) (subst_cons F p L),
      evalAppendIso_hom_congr_right g (dualPow p.2 (F p.1)) (subst_append F L M)]
    dsimp only [eval_cons]
    simp only [Category.assoc, tensorHom_comp_whiskerLeft_assoc, ih]
    simp only [tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, evalAppendIso_hom_whiskerRight_evalAppendIso_hom_assoc]
    rw [eqToHom_comp_whiskerRight_assoc (h := congrArg (eval g) (subst_append F L M).symm),
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← whisker_exchange_assoc]
    monoidal

end WindingWord

namespace RigidObject

variable {α : Type w} {β : Type w'}

/-- Evaluate a formal rigid object in a rigid monoidal category, reading the formal tensor,
unit and duals as those of `C`; the duals are the ones chosen by the rigid structure. -/
@[expose]
def eval (f : α → C) : RigidObject α → C
  | .of a => f a
  | .unit => 𝟙_ C
  | .tensor X Y => eval f X ⊗ eval f Y
  | .rightDual X => (eval f X)ᘁ
  | .leftDual X => (ᘁ(eval f X) : C)

@[simp] theorem eval_of (f : α → C) (a : α) : eval f (.of a) = f a := rfl

@[simp] theorem eval_unit (f : α → C) : eval f (.unit : RigidObject α) = 𝟙_ C := rfl

@[simp] theorem eval_tensor (f : α → C) (X Y : RigidObject α) :
    eval f (X.tensor Y) = eval f X ⊗ eval f Y := rfl

@[simp] theorem eval_rightDual (f : α → C) (X : RigidObject α) :
    eval f X.rightDual = (eval f X)ᘁ := rfl

@[simp] theorem eval_leftDual (f : α → C) (X : RigidObject α) :
    eval f X.leftDual = (ᘁ(eval f X) : C) := rfl

/-- Evaluation commutes with substitution of formal objects for generators. -/
@[simp] theorem eval_subst (g : β → C) (F : α → RigidObject β) (X : RigidObject α) :
    eval g (subst F X) = eval (fun a ↦ eval g (F a)) X := by
  induction X with
  | of a => rw [subst_of, eval_of]
  | unit => rw [subst_unit, eval_unit, eval_unit]
  | tensor X Y ihX ihY => rw [subst_tensor, eval_tensor, eval_tensor, ihX, ihY]
  | rightDual X ih => rw [subst_rightDual, eval_rightDual, eval_rightDual, ih]
  | leftDual X ih => rw [subst_leftDual, eval_leftDual, eval_leftDual, ih]

section EvalIso

variable {f g h : α → C}

/-- Isomorphisms `e a : f a ≅ g a` between the images of the generators extend to isomorphisms
between the evaluations of every formal rigid object: tensor products go to tensor products of
isomorphisms and the unit to its identity, and at a right or left dual the isomorphism is the
adjoint mate of the inverse of the isomorphism at the object. -/
def evalIso (e : ∀ a, f a ≅ g a) : (X : RigidObject α) → eval f X ≅ eval g X
  | .of a => e a
  | .unit => Iso.refl (𝟙_ C)
  | .tensor X Y => evalIso e X ⊗ᵢ evalIso e Y
  | .rightDual X => (evalIso e X).symm.rightAdjointMate
  | .leftDual X => (evalIso e X).symm.leftAdjointMate

@[simp] theorem evalIso_of (e : ∀ a, f a ≅ g a) (a : α) : evalIso e (.of a) = e a := (rfl)

@[simp] theorem evalIso_unit (e : ∀ a, f a ≅ g a) :
    evalIso e (.unit : RigidObject α) = Iso.refl (𝟙_ C) := (rfl)

@[simp] theorem evalIso_tensor (e : ∀ a, f a ≅ g a) (X Y : RigidObject α) :
    evalIso e (X.tensor Y) = evalIso e X ⊗ᵢ evalIso e Y := (rfl)

@[simp] theorem evalIso_rightDual (e : ∀ a, f a ≅ g a) (X : RigidObject α) :
    evalIso e X.rightDual = (evalIso e X).symm.rightAdjointMate := (rfl)

@[simp] theorem evalIso_leftDual (e : ∀ a, f a ≅ g a) (X : RigidObject α) :
    evalIso e X.leftDual = (evalIso e X).symm.leftAdjointMate := (rfl)

/-- The extension of the identity isomorphisms is the identity. -/
@[simp] theorem evalIso_refl (X : RigidObject α) :
    evalIso (fun a ↦ Iso.refl (f a)) X = Iso.refl (eval f X) := by
  induction X with
  | of a => rfl
  | unit => rfl
  | tensor X Y ihX ihY => ext; simp [ihX, ihY]
  | rightDual X ih => ext; simp [ih]
  | leftDual X ih => ext; simp [ih]

/-- The extension of composite isomorphisms is the composite of the extensions. -/
@[simp] theorem evalIso_trans (e : ∀ a, f a ≅ g a) (e' : ∀ a, g a ≅ h a) (X : RigidObject α) :
    evalIso (fun a ↦ e a ≪≫ e' a) X = evalIso e X ≪≫ evalIso e' X := by
  induction X with
  | of a => rfl
  | unit => ext; simp
  | tensor X Y ihX ihY => ext; simp [ihX, ihY]
  | rightDual X ih => ext; simp [ih, comp_rightAdjointMate]
  | leftDual X ih => ext; simp [ih, comp_leftAdjointMate]

/-- The extension of inverse isomorphisms is the inverse of the extension. -/
@[simp] theorem evalIso_symm (e : ∀ a, f a ≅ g a) (X : RigidObject α) :
    evalIso (fun a ↦ (e a).symm) X = (evalIso e X).symm := by
  induction X with
  | of a => rfl
  | unit => ext; simp
  | tensor X Y ihX ihY => ext; simp [ihX, ihY]
  | rightDual X ih => ext; simp [ih]
  | leftDual X ih => ext; simp [ih]

end EvalIso

private theorem eval_rightDual_iterate (f : α → C) (n : ℕ) (X : RigidObject α) :
    eval f (rightDual^[n] X) = iteratedRightDual n (eval f X) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', eval_rightDual, ih, iteratedRightDual_succ]

private theorem eval_leftDual_iterate (f : α → C) (n : ℕ) (X : RigidObject α) :
    eval f (leftDual^[n] X) = iteratedLeftDual n (eval f X) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', eval_leftDual, ih, iteratedLeftDual_succ]

/-- The formal atom at level `n` evaluates to the iterated dual at level `n`. -/
@[simp] theorem eval_atLevel (f : α → C) (a : α) (n : ℤ) :
    eval f (atLevel a n) = iteratedDual n (f a) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, atLevel_natCast, eval_rightDual_iterate, eval_of,
      iteratedDual_natCast]
  | negSucc n =>
    rw [atLevel_negSucc, eval_leftDual_iterate, eval_of, iteratedDual_negSucc]

/-- The canonical expression realizing a winding word evaluates to that word. -/
@[simp] theorem eval_ofWord (f : α → C) (L : WindingWord α) :
    eval f (ofWord L) = WindingWord.eval f L := by
  induction L with
  | nil => rw [ofWord_nil, eval_unit, WindingWord.eval_nil]
  | cons p L ih => rcases p with ⟨a, n⟩; simp [ih]

/-- The comparison isomorphism from a formal rigid object to its normalized winding word. It is
built from the unitors and associators (`WindingWord.evalAppendIso`) and the dual comparisons
`WindingWord.evalRightDualIso` and `WindingWord.evalLeftDualIso`; no pivotal structure is
involved. -/
noncomputable def normalizeIso (f : α → C) :
    (X : RigidObject α) → eval f X ≅ WindingWord.eval f X.normalize
  | .of a => (ρ_ (f a)).symm ≪≫ eqToIso (by simp)
  | .unit => eqToIso (by simp)
  | .tensor X Y =>
    (normalizeIso f X ⊗ᵢ normalizeIso f Y) ≪≫
      (WindingWord.evalAppendIso f X.normalize Y.normalize).symm ≪≫
      eqToIso (congrArg (WindingWord.eval f) (normalize_tensor X Y).symm)
  | .rightDual X =>
    (normalizeIso f X).symm.rightAdjointMate ≪≫ WindingWord.evalRightDualIso f X.normalize ≪≫
      eqToIso (congrArg (WindingWord.eval f) (normalize_rightDual X).symm)
  | .leftDual X =>
    (normalizeIso f X).symm.leftAdjointMate ≪≫ WindingWord.evalLeftDualIso f X.normalize ≪≫
      eqToIso (congrArg (WindingWord.eval f) (normalize_leftDual X).symm)

@[simp] theorem normalizeIso_of (f : α → C) (a : α) :
    normalizeIso f (.of a) =
      (ρ_ (f a)).symm ≪≫ eqToIso (by simp) := (rfl)

@[simp] theorem normalizeIso_unit (f : α → C) :
    normalizeIso f (.unit : RigidObject α) =
      eqToIso (by simp) := (rfl)

@[simp] theorem normalizeIso_tensor (f : α → C) (X Y : RigidObject α) :
    normalizeIso f (X.tensor Y) =
      (normalizeIso f X ⊗ᵢ normalizeIso f Y) ≪≫
        (WindingWord.evalAppendIso f X.normalize Y.normalize).symm ≪≫
        eqToIso (congrArg (WindingWord.eval f) (normalize_tensor X Y).symm) := (rfl)

@[simp] theorem normalizeIso_rightDual (f : α → C) (X : RigidObject α) :
    normalizeIso f X.rightDual =
      (normalizeIso f X).symm.rightAdjointMate ≪≫ WindingWord.evalRightDualIso f X.normalize ≪≫
        eqToIso (congrArg (WindingWord.eval f) (normalize_rightDual X).symm) := (rfl)

@[simp] theorem normalizeIso_leftDual (f : α → C) (X : RigidObject α) :
    normalizeIso f X.leftDual =
      (normalizeIso f X).symm.leftAdjointMate ≪≫ WindingWord.evalLeftDualIso f X.normalize ≪≫
        eqToIso (congrArg (WindingWord.eval f) (normalize_leftDual X).symm) := (rfl)

/-- Formal rigid objects with the same normalization have isomorphic evaluations, through their
normalization comparisons. -/
noncomputable def evalIsoOfNormalizeEq (f : α → C) {X Y : RigidObject α}
    (h : X.normalize = Y.normalize) : eval f X ≅ eval f Y :=
  normalizeIso f X ≪≫ eqToIso (congrArg (WindingWord.eval f) h) ≪≫ (normalizeIso f Y).symm

@[simp] theorem evalIsoOfNormalizeEq_hom (f : α → C) {X Y : RigidObject α}
    (h : X.normalize = Y.normalize) :
    (evalIsoOfNormalizeEq f h).hom =
      (normalizeIso f X).hom ≫ eqToHom (congrArg (WindingWord.eval f) h) ≫
        (normalizeIso f Y).inv := (rfl)

@[simp] theorem evalIsoOfNormalizeEq_inv (f : α → C) {X Y : RigidObject α}
    (h : X.normalize = Y.normalize) :
    (evalIsoOfNormalizeEq f h).inv =
      (normalizeIso f Y).hom ≫ eqToHom (congrArg (WindingWord.eval f) h.symm) ≫
        (normalizeIso f X).inv := by
  simp [evalIsoOfNormalizeEq]

@[simp] theorem evalIsoOfNormalizeEq_refl (f : α → C) (X : RigidObject α) :
    evalIsoOfNormalizeEq f (rfl : X.normalize = X.normalize) = Iso.refl _ := by
  ext; simp [evalIsoOfNormalizeEq]

@[simp] theorem evalIsoOfNormalizeEq_symm (f : α → C) {X Y : RigidObject α}
    (h : X.normalize = Y.normalize) :
    (evalIsoOfNormalizeEq f h).symm = evalIsoOfNormalizeEq f h.symm := by
  ext; simp [evalIsoOfNormalizeEq]

@[simp] theorem evalIsoOfNormalizeEq_trans (f : α → C) {X Y Z : RigidObject α}
    (h : X.normalize = Y.normalize) (h' : Y.normalize = Z.normalize) :
    evalIsoOfNormalizeEq f h ≪≫ evalIsoOfNormalizeEq f h' =
      evalIsoOfNormalizeEq f (h.trans h') := by
  ext; simp [evalIsoOfNormalizeEq]

end RigidObject

end TauCeti

