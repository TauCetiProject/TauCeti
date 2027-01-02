/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.RigidObject.Evaluation
public import TauCeti.CategoryTheory.Monoidal.ListTensor.Reindex
public import TauCeti.CategoryTheory.Monoidal.Pivotal.IteratedDual
import Mathlib.Algebra.CharP.Two
import TauCeti.Data.List.Map
import TauCeti.Data.ZMod.Two

/-!
# Pivotal reduction of winding words

In a pivotal category, a full turn changes a strand's integer level by two. Its interpretation
is the pivotal isomorphism followed by the comparisons for the two changes of level. This gives
a comparison from every winding level to its representative at level zero or one. Tensoring
these comparisons reduces a whole boundary word, and conjugation transports maps between
arbitrary evaluated boundaries via `CategoryTheory.Iso.homCongr`. At the level of words,
reduction commutes with substitution.

A parity word is evaluated by its canonical winding representative. In particular, the
normalization uses the same concatenation constraint on both boundaries of a coupon.
-/

public section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Boundaries in the pivotal calculus carry a generator and a parity at each port. -/
abbrev ParityWord (α : Type w) := List (α × ZMod 2)

variable {α : Type w}

namespace ParityWord

/-- The dual of a parity word reverses its ports and switches every parity. -/
def dual (L : ParityWord α) : ParityWord α :=
  L.reverse.map fun p ↦ (p.1, p.2 + 1)

/-- Duality reverses the list and adds one to each port's parity. -/
theorem dual_def (L : ParityWord α) :
    L.dual = L.reverse.map (fun p ↦ (p.1, p.2 + 1)) :=
  (rfl)

/-- Membership in the dual is membership at the opposite parity in the original word. -/
@[simp] theorem mem_dual_iff (p : α × ZMod 2) (L : ParityWord α) :
    p ∈ L.dual ↔ (p.1, p.2 + 1) ∈ L := by
  have flip : Function.Involutive (fun q : α × ZMod 2 ↦ (q.1, q.2 + 1)) :=
    Function.Involutive.prodMap (f := id) (g := (· + 1)) (fun _ ↦ rfl)
      (fun q ↦ CharTwo.add_cancel_right q 1)
  rw [dual_def, List.mem_map_of_involutive flip, List.mem_reverse]

@[simp] theorem dual_nil : dual ([] : ParityWord α) = [] := (rfl)

@[simp] theorem dual_cons (p : α × ZMod 2) (L : ParityWord α) :
    dual (p :: L) = dual L ++ [(p.1, p.2 + 1)] := by
  simp [dual]

@[simp] theorem dual_append (L M : ParityWord α) : dual (L ++ M) = dual M ++ dual L := by
  simp [dual]

@[simp] theorem length_dual (L : ParityWord α) : L.dual.length = L.length := by
  simp [dual]

@[simp] theorem dual_dual (L : ParityWord α) : dual (dual L) = L := by
  simp only [dual_def, ← List.map_reverse, List.reverse_reverse]
  exact (Function.Involutive.prodMap (f := @id α) (g := fun p : ZMod 2 ↦ p + 1)
    (fun _ ↦ rfl) (fun p ↦ CharTwo.add_cancel_right p 1)).list_map L

/-- Apply the dual operation according to the parity of a port. -/
def dualPow (p : ZMod 2) (L : ParityWord α) : ParityWord α :=
  if p = 0 then L else L.dual

/-- An even power fixes the word and an odd power takes its dual. -/
theorem dualPow_def (p : ZMod 2) (L : ParityWord α) :
    dualPow p L = if p = 0 then L else L.dual :=
  (rfl)

@[simp] theorem dualPow_zero (L : ParityWord α) : dualPow 0 L = L := by
  simp [dualPow]

@[simp] theorem dualPow_one (L : ParityWord α) : dualPow 1 L = L.dual := by
  simp [dualPow]

@[simp] theorem length_dualPow (p : ZMod 2) (L : ParityWord α) :
    (dualPow p L).length = L.length := by
  rcases p.eq_zero_or_eq_one with rfl | rfl <;> simp

/-- A dual power shifts the parity used to test membership. -/
@[simp] theorem mem_dualPow_iff (q : α × ZMod 2) (p : ZMod 2) (L : ParityWord α) :
    q ∈ dualPow p L ↔ (q.1, q.2 + p) ∈ L := by
  rcases p.eq_zero_or_eq_one with rfl | rfl <;> simp

/-- Every dual power fixes the empty word. -/
@[simp] theorem dualPow_nil (p : ZMod 2) : dualPow p ([] : ParityWord α) = [] := by
  simp [dualPow]

/-- A dual power of a singleton just shifts its parity. -/
@[simp] theorem dualPow_singleton (p : ZMod 2) (q : α × ZMod 2) :
    dualPow p [q] = [(q.1, q.2 + p)] := by
  rcases p.eq_zero_or_eq_one with rfl | rfl <;> simp

/-- Adding parity powers corresponds to composing their actions on a word. -/
theorem dualPow_add (p q : ZMod 2) (L : ParityWord α) :
    dualPow (p + q) L = dualPow p (dualPow q L) := by
  have h : (1 + 1 : ZMod 2) = 0 := CharTwo.add_self_eq_zero 1
  rcases p.eq_zero_or_eq_one with rfl | rfl <;>
    rcases q.eq_zero_or_eq_one with rfl | rfl <;> simp [h]

variable {β : Type*}

/-- Substitute a parity word for each generator, dualizing the replacing word at odd ports. -/
def subst (f : α → ParityWord β) (L : ParityWord α) : ParityWord β :=
  L.flatMap fun p ↦ dualPow p.2 (f p.1)

/-- Substitution concatenates the replacement words after applying each port's dual power. -/
theorem subst_def (f : α → ParityWord β) (L : ParityWord α) :
    subst f L = L.flatMap (fun p ↦ dualPow p.2 (f p.1)) :=
  (rfl)

/-- Every output port comes from a replacement word at the parity shifted by its source port. -/
@[simp] theorem mem_subst_iff (q : β × ZMod 2) (f : α → ParityWord β) (L : ParityWord α) :
    q ∈ subst f L ↔ ∃ p ∈ L, (q.1, q.2 + p.2) ∈ f p.1 := by
  simp [subst_def]

@[simp] theorem subst_nil (f : α → ParityWord β) : subst f [] = [] := (rfl)

@[simp] theorem subst_cons (f : α → ParityWord β) (p : α × ZMod 2) (L : ParityWord α) :
    subst f (p :: L) = dualPow p.2 (f p.1) ++ subst f L := (rfl)

@[simp] theorem subst_append (f : α → ParityWord β) (L M : ParityWord α) :
    subst f (L ++ M) = subst f L ++ subst f M := by
  simp [subst]

end ParityWord

namespace WindingWord

/-- Reduce every port's integer level modulo two, preserving the order and labels of ports.
The body computes the target index list for `evalParityIso`. -/
@[expose] def toParity (L : WindingWord α) : ParityWord α :=
  L.map fun p ↦ (p.1, (p.2 : ZMod 2))

/-- Membership in the reduction is witnessed by a port with that label and residue. -/
@[simp] theorem mem_toParity_iff (q : α × ZMod 2) (L : WindingWord α) :
    q ∈ L.toParity ↔ ∃ n : ℤ, (q.1, n) ∈ L ∧ (n : ZMod 2) = q.2 := by
  exact List.mem_map_prodMap_id_iff (fun n : ℤ ↦ (n : ZMod 2)) q L

@[simp] theorem toParity_nil : toParity ([] : WindingWord α) = [] := (rfl)

@[simp] theorem toParity_cons (p : α × ℤ) (L : WindingWord α) :
    toParity (p :: L) = (p.1, (p.2 : ZMod 2)) :: toParity L := (rfl)

@[simp] theorem toParity_append (L M : WindingWord α) :
    toParity (L ++ M) = toParity L ++ toParity M := by simp [toParity]

@[simp] theorem length_toParity (L : WindingWord α) : L.toParity.length = L.length := by
  simp [toParity]

/-- Reducing a level shift adds the residue of the shift to every port's parity. -/
theorem toParity_shift (n : ℤ) (L : WindingWord α) :
    toParity (shift n L) = L.toParity.map (fun p ↦ (p.1, p.2 + (n : ZMod 2))) := by
  induction L with
  | nil => simp only [shift_nil, toParity_nil, List.map_nil]
  | cons p L ih => simp only [shift_cons, toParity_cons, List.map_cons, Int.cast_add, ih]

@[simp] theorem toParity_rightDual (L : WindingWord α) :
    toParity L.rightDual = ParityWord.dual (toParity L) := by
  rw [rightDual_eq_shift_reverse, toParity_shift, ParityWord.dual_def]
  simp only [toParity, List.map_reverse, Int.cast_one]

@[simp] theorem toParity_leftDual (L : WindingWord α) :
    toParity L.leftDual = ParityWord.dual (toParity L) := by
  rw [leftDual_eq_shift_reverse, toParity_shift, ParityWord.dual_def]
  simp only [toParity, List.map_reverse, Int.cast_neg, Int.cast_one, CharTwo.neg_eq]

/-- Every parity word is the reduction of some winding word. -/
theorem toParity_surjective : Function.Surjective (toParity (α := α)) :=
  (Function.surjective_id.prodMap (ZMod.intCast_surjective (n := 2))).list_map

/-- Shifting by an even number of levels leaves the parity at every port unchanged. -/
@[simp]
theorem toParity_shift_two_mul (k : ℤ) (L : WindingWord α) :
    toParity (shift (2 * k) L) = toParity L := by
  have hk : ((2 * k : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_mul, Int.cast_two, CharTwo.two_eq_zero (R := ZMod 2), zero_mul]
  simp [toParity_shift, hk]

/-- Taking any integer number of duals projects to the corresponding parity action. -/
@[simp]
theorem toParity_dualPow (n : ℤ) (L : WindingWord α) :
    toParity (dualPow n L) = ParityWord.dualPow n L.toParity := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · simp [dualPow_two_mul, Int.cast_mul, CharTwo.two_eq_zero (R := ZMod 2)]
  · simp [dualPow_add_one, dualPow_two_mul, Int.cast_add, Int.cast_mul,
      CharTwo.two_eq_zero (R := ZMod 2)]

/-- Reducing after winding-word substitution agrees with substituting the parity reductions. -/
@[simp]
theorem toParity_subst {β : Type*} (f : α → WindingWord β) (L : WindingWord α) :
    toParity (subst f L) = ParityWord.subst (fun a ↦ (f a).toParity) L.toParity := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih]

end WindingWord

namespace ParityWord

/-- The canonical winding representative uses level zero for an even port and level one for
an odd port. -/
def toWinding (L : ParityWord α) : WindingWord α :=
  L.map fun p ↦ (p.1, (p.2.val : ℤ))

/-- The canonical representative preserves labels and takes the value of each parity. -/
theorem toWinding_def (L : ParityWord α) :
    L.toWinding = L.map (fun p ↦ (p.1, (p.2.val : ℤ))) := (rfl)

/-- Membership in the representative is witnessed by a port with that label and value. -/
@[simp] theorem mem_toWinding_iff (q : α × ℤ) (L : ParityWord α) :
    q ∈ L.toWinding ↔ ∃ p : ZMod 2, (q.1, p) ∈ L ∧ (p.val : ℤ) = q.2 := by
  exact List.mem_map_prodMap_id_iff (fun p : ZMod 2 ↦ (p.val : ℤ)) q L

@[simp] theorem length_toWinding (L : ParityWord α) : L.toWinding.length = L.length := by
  rw [toWinding_def, List.length_map]

@[simp] theorem toWinding_nil : toWinding ([] : ParityWord α) = [] := (rfl)

@[simp] theorem toWinding_cons (p : α × ZMod 2) (L : ParityWord α) :
    toWinding (p :: L) = (p.1, (p.2.val : ℤ)) :: toWinding L := (rfl)

@[simp] theorem toWinding_append (L M : ParityWord α) :
    toWinding (L ++ M) = toWinding L ++ toWinding M := by simp [toWinding]

/-- Reducing the canonical representative recovers the original parity word. -/
@[simp] theorem toParity_toWinding (L : ParityWord α) : L.toWinding.toParity = L := by
  have h : Function.RightInverse (fun p : ZMod 2 ↦ (p.val : ℤ)) (fun n : ℤ ↦ (n : ZMod 2)) :=
    fun p ↦ by simpa only [ZMod.cast_eq_val] using ZMod.intCast_rightInverse (n := 2) p
  exact (Function.RightInverse.prodMap (f₁ := @id α) (f₂ := id) (fun _ ↦ rfl) h).list_map L

variable {β γ : Type*}

/-- Substitution commutes with the reversal and parity change of a dual boundary. -/
@[simp]
theorem subst_dual (f : α → ParityWord β) (L : ParityWord α) :
    subst f L.dual = (subst f L).dual := by
  obtain ⟨K, rfl⟩ := WindingWord.toParity_surjective L
  obtain ⟨g, rfl⟩ := WindingWord.toParity_surjective.comp_left f
  simpa only [WindingWord.toParity_subst, WindingWord.toParity_rightDual,
    Function.comp_def] using
    congrArg WindingWord.toParity (WindingWord.subst_rightDual g K)

/-- Substitution commutes with a dual power at any parity. -/
@[simp] theorem subst_dualPow (f : α → ParityWord β) (p : ZMod 2) (L : ParityWord α) :
    subst f (dualPow p L) = dualPow p (subst f L) := by
  rcases p.eq_zero_or_eq_one with rfl | rfl <;> simp

/-- Substituting the original generator at parity zero is the identity. -/
@[simp]
theorem subst_self (L : ParityWord α) : subst (fun a ↦ [(a, 0)]) L = L := by
  obtain ⟨K, rfl⟩ := WindingWord.toParity_surjective L
  simpa only [WindingWord.toParity_subst, WindingWord.toParity_cons, Int.cast_zero,
    WindingWord.toParity_nil] using congrArg WindingWord.toParity (WindingWord.subst_self K)

/-- Successive parity substitutions compose by substituting in each replacement word. -/
@[simp]
theorem subst_subst (g : β → ParityWord γ) (f : α → ParityWord β) (L : ParityWord α) :
    subst g (subst f L) = subst (fun a ↦ subst g (f a)) L := by
  obtain ⟨K, rfl⟩ := WindingWord.toParity_surjective L
  obtain ⟨f', rfl⟩ := WindingWord.toParity_surjective.comp_left f
  obtain ⟨g', rfl⟩ := WindingWord.toParity_surjective.comp_left g
  simpa only [WindingWord.toParity_subst, Function.comp_def] using
    congrArg WindingWord.toParity (WindingWord.subst_subst g' f' K)

end ParityWord

namespace ParityWord

section Eval

variable [RightRigidCategory C]

/-- Evaluate a parity word by the ordered tensor product of the levels zero and one it
represents. Evaluation computes on cons so the comparison morphisms can be typed as tensor
products. -/
@[expose, implicit_reducible]
def eval (f : α → C) (L : ParityWord α) : C :=
  listTensor (fun p : α × ZMod 2 ↦ iteratedRightDual p.2.val (f p.1)) L

@[simp] theorem eval_nil (f : α → C) : eval f [] = 𝟙_ C := (rfl)

@[simp] theorem eval_cons (f : α → C) (p : α × ZMod 2) (L : ParityWord α) :
    eval f (p :: L) = iteratedRightDual p.2.val (f p.1) ⊗ eval f L := (rfl)

variable {f g h : α → C}

/-- The ordered tensor of the isomorphisms induced on the parity representatives. -/
def evalIso (e : ∀ a, f a ≅ g a) (L : ParityWord α) : eval f L ≅ eval g L :=
  listTensorMapIso (fun p : α × ZMod 2 ↦ iteratedRightDualMapIso p.2.val (e p.1)) L

/-- Generator transport is the ordered tensor of the isomorphisms on each parity representative. -/
theorem evalIso_eq_listTensorMapIso (e : ∀ a, f a ≅ g a) (L : ParityWord α) :
    evalIso e L =
      listTensorMapIso (fun p : α × ZMod 2 ↦ iteratedRightDualMapIso p.2.val (e p.1)) L :=
  (rfl)

/-- The forward map is the ordered tensor of the forward maps on the parity representatives. -/
theorem evalIso_hom (e : ∀ a, f a ≅ g a) (L : ParityWord α) :
    (evalIso e L).hom =
      listTensorMap (fun p : α × ZMod 2 ↦ (iteratedRightDualMapIso p.2.val (e p.1)).hom) L :=
  listTensorMapIso_hom _ L

/-- The inverse map is the ordered tensor of the inverse maps on the parity representatives. -/
theorem evalIso_inv (e : ∀ a, f a ≅ g a) (L : ParityWord α) :
    (evalIso e L).inv =
      listTensorMap (fun p : α × ZMod 2 ↦ (iteratedRightDualMapIso p.2.val (e p.1)).inv) L :=
  listTensorMapIso_inv _ L

@[simp] theorem evalIso_nil (e : ∀ a, f a ≅ g a) : evalIso e [] = Iso.refl (𝟙_ C) :=
  listTensorMapIso_nil _

@[simp] theorem evalIso_cons (e : ∀ a, f a ≅ g a) (p : α × ZMod 2) (L : ParityWord α) :
    evalIso e (p :: L) = iteratedRightDualMapIso p.2.val (e p.1) ⊗ᵢ evalIso e L :=
  listTensorMapIso_cons _ p L

/-- Transport along identity isomorphisms fixes the evaluation of a parity word. -/
@[simp] theorem evalIso_refl (L : ParityWord α) :
    evalIso (fun a ↦ Iso.refl (f a)) L = Iso.refl (eval f L) := by
  simp only [evalIso_eq_listTensorMapIso, iteratedRightDualMapIso_refl, listTensorMapIso_refl, eval]

/-- Transport along composite isomorphisms composes the two parity-word transports. -/
@[simp] theorem evalIso_trans (e : ∀ a, f a ≅ g a) (e' : ∀ a, g a ≅ h a) (L : ParityWord α) :
    evalIso (fun a ↦ e a ≪≫ e' a) L = evalIso e L ≪≫ evalIso e' L := by
  simp only [evalIso_eq_listTensorMapIso, iteratedRightDualMapIso_trans, listTensorMapIso_trans]

/-- Transport along inverse isomorphisms inverts the parity-word transport. -/
@[simp] theorem evalIso_symm (e : ∀ a, f a ≅ g a) (L : ParityWord α) :
    evalIso (fun a ↦ (e a).symm) L = (evalIso e L).symm := by
  simp only [evalIso_eq_listTensorMapIso, iteratedRightDualMapIso_symm, listTensorMapIso_symm]

/-- The tensor comparison for concatenation of evaluated parity words. -/
def evalAppendIso (f : α → C) (L M : ParityWord α) :
    eval f (L ++ M) ≅ eval f L ⊗ eval f M :=
  listTensorAppendIso _ L M

/-- Splitting the evaluation of a concatenation is ordered-tensor splitting. -/
theorem evalAppendIso_eq_listTensorAppendIso (f : α → C) (L M : ParityWord α) :
    evalAppendIso f L M =
      listTensorAppendIso (fun p : α × ZMod 2 ↦ iteratedRightDual p.2.val (f p.1)) L M :=
  (rfl)

@[simp] theorem evalAppendIso_nil (f : α → C) (M : ParityWord α) :
    evalAppendIso f [] M = (λ_ (eval f M)).symm :=
  listTensorAppendIso_nil _ M

@[simp] theorem evalAppendIso_cons (f : α → C) (p : α × ZMod 2) (L M : ParityWord α) :
    evalAppendIso f (p :: L) M =
      whiskerLeftIso (iteratedRightDual p.2.val (f p.1)) (evalAppendIso f L M) ≪≫
        (α_ _ _ _).symm :=
  listTensorAppendIso_cons _ p L M

/-- Splitting off an empty parity word on the right inserts the inverse right unitor. -/
theorem evalAppendIso_nil_right_hom (f : α → C) (L : ParityWord α) :
    (evalAppendIso f L []).hom =
      eqToHom (congrArg (eval f) (List.append_nil L)) ≫ (ρ_ (eval f L)).inv := by
  rw [evalAppendIso_eq_listTensorAppendIso, Iso.eq_comp_inv]
  exact listTensorAppendIso_nil_right_hom _ L

/-- Splitting the evaluation of a parity-word concatenation commutes with generator transport. -/
@[reassoc]
theorem evalAppendIso_hom_naturality (e : ∀ a, f a ≅ g a) (L M : ParityWord α) :
    (evalAppendIso f L M).hom ≫ ((evalIso e L).hom ⊗ₘ (evalIso e M).hom) =
      (evalIso e (L ++ M)).hom ≫ (evalAppendIso g L M).hom := by
  simp only [evalIso_hom]
  exact (listTensorAppendIso_hom_naturality _ L M).symm

/-- Combining the evaluations of two parity words commutes with generator transport. -/
@[reassoc]
theorem evalAppendIso_inv_naturality (e : ∀ a, f a ≅ g a) (L M : ParityWord α) :
    ((evalIso e L).hom ⊗ₘ (evalIso e M).hom) ≫ (evalAppendIso g L M).inv =
      (evalAppendIso f L M).inv ≫ (evalIso e (L ++ M)).hom :=
  (CommSq.horiz_inv ⟨evalAppendIso_hom_naturality e L M⟩).w.symm

end Eval

/-- Evaluating a parity word gives the evaluation of its canonical winding representative. -/
theorem eval_eq_eval_toWinding [RigidCategory C] (f : α → C) (L : ParityWord α) :
    eval f L = WindingWord.eval f L.toWinding := by
  rw [eval, WindingWord.eval, toWinding]
  simpa only [Function.comp_def, iteratedDual_natCast] using
    listTensor_map (fun p : α × ℤ ↦ iteratedDual p.2 (f p.1))
      (fun p : α × ZMod 2 ↦ (p.1, (p.2.val : ℤ))) L

end ParityWord

namespace WindingWord

variable [RigidCategory C] [PivotalCategory C]

/-- The ordered tensor of the pivotal reductions of the individual winding levels. -/
noncomputable def evalParityIso (f : α → C) :
    (L : WindingWord α) → eval f L ≅ ParityWord.eval f L.toParity :=
  listTensorMapIsoReindex (fun p : α × ℤ ↦ (p.1, (p.2 : ZMod 2)))
    (fun p ↦ iteratedDualParityIso p.2 (f p.1))

/-- The pivotal boundary comparison tensors the level comparisons and reindexes by parity. -/
theorem evalParityIso_eq_listTensorMapIsoReindex (f : α → C) (L : WindingWord α) :
    evalParityIso f L = listTensorMapIsoReindex (fun p : α × ℤ ↦ (p.1, (p.2 : ZMod 2)))
      (fun p ↦ iteratedDualParityIso p.2 (f p.1)) L :=
  (rfl)

@[simp] theorem evalParityIso_nil (f : α → C) :
    evalParityIso f [] = Iso.refl (𝟙_ C) :=
  listTensorMapIsoReindex_nil _ _

/-- Parity reduction on the first port tensors with parity reduction on the remaining ports. -/
@[simp] theorem evalParityIso_cons (f : α → C) (p : α × ℤ) (L : WindingWord α) :
    evalParityIso f (p :: L) = iteratedDualParityIso p.2 (f p.1) ⊗ᵢ evalParityIso f L :=
  listTensorMapIsoReindex_cons _ _ p L

/-- Parity reduction of a winding boundary commutes with isomorphisms of its generators. -/
@[reassoc]
theorem evalParityIso_hom_naturality {f g : α → C} (e : ∀ a, f a ≅ g a) (L : WindingWord α) :
    (evalParityIso f L).hom ≫ (ParityWord.evalIso e L.toParity).hom =
      (evalIso e L).hom ≫ (evalParityIso g L).hom := by
  simp only [evalParityIso_eq_listTensorMapIsoReindex, ParityWord.evalIso_hom, evalIso_hom,
    toParity]
  apply listTensorMapIsoReindex_hom_naturality
  intro p _
  have h := iteratedDualParityIso_hom_naturality p.2 (e p.1)
  rw [iteratedDualMapIso_natCast] at h
  exact h

/-- Parity reduction commutes with the tensor comparison for concatenation. -/
theorem evalParityIso_trans_evalAppendIso (f : α → C) (L M : WindingWord α) :
    evalParityIso f (L ++ M) ≪≫
        eqToIso (congrArg (ParityWord.eval f) (toParity_append L M)) ≪≫
        ParityWord.evalAppendIso f L.toParity M.toParity =
      evalAppendIso f L M ≪≫ (evalParityIso f L ⊗ᵢ evalParityIso f M) := by
  rw [evalAppendIso_eq_listTensorAppendIso, ParityWord.evalAppendIso_eq_listTensorAppendIso]
  exact listTensorMapIsoReindex_trans_listTensorAppendIso _ _ L M

end WindingWord

end TauCeti
