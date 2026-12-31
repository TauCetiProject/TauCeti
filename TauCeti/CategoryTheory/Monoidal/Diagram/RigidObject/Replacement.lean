/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.RigidObject.Parity
public import TauCeti.Data.ZMod.Two
import TauCeti.CategoryTheory.Monoidal.Diagram.RigidObject.Naturality

/-!
# Evaluating substitutions of pivotal boundaries

A port of odd parity reverses its replacement and switches the parity of each new port.
To compare this with taking the chosen right dual in the target, lift the replacement to
levels zero and one, use the winding-word dual comparison, then reduce by the pivotal
isomorphism. In particular a port at level one that turns again passes through level two.

The substitution comparison groups the new ports with `TauCeti.listTensorFlatMapIso`.
It is natural under changes of the objects assigned to the generators and respects splitting
the original boundary into two consecutive blocks, including empty blocks.
-/

public section

open CategoryTheory MonoidalCategory

universe v u w w'

namespace TauCeti.ParityWord

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {α : Type w} {β : Type w'}

variable [RigidCategory C] [PivotalCategory C] {f g : α → C}

private noncomputable def reduceIso (f : α → C) (W : WindingWord α) {L : ParityWord α}
    (h : W.toParity = L) : WindingWord.eval f W ≅ eval f L :=
  WindingWord.evalParityIso f W ≪≫ eqToIso (congrArg (eval f) h)

private theorem reduceIso_hom_naturality (e : ∀ a, f a ≅ g a) (W : WindingWord α)
    {L : ParityWord α} (h : W.toParity = L) :
    (reduceIso f W h).hom ≫ (evalIso e L).hom =
      (WindingWord.evalIso e W).hom ≫ (reduceIso g W h).hom := by
  subst L
  simpa [reduceIso] using WindingWord.evalParityIso_hom_naturality e W

/-- Compare the chosen right dual with the evaluation of the reversed, parity-switched word. -/
noncomputable def evalDualIso (f : α → C) (L : ParityWord α) :
    (eval f L)ᘁ ≅ eval f L.dual :=
  (reduceIso f L.toWinding (toParity_toWinding L)).rightAdjointMate ≪≫
    WindingWord.evalRightDualIso f L.toWinding ≪≫
    reduceIso f L.toWinding.rightDual (by simp)

/-- Dualizing a parity boundary uses the winding comparison followed by pivotal reduction. -/
theorem evalDualIso_def (f : α → C) (L : ParityWord α) :
    evalDualIso f L =
      (WindingWord.evalParityIso f L.toWinding ≪≫
        eqToIso (congrArg (eval f) (toParity_toWinding L))).rightAdjointMate ≪≫
        WindingWord.evalRightDualIso f L.toWinding ≪≫
        WindingWord.evalParityIso f L.toWinding.rightDual ≪≫
        eqToIso (congrArg (eval f) (by simp)) := (rfl)

private theorem reduceIso_cons (f : α → C) (p : α × ZMod 2) (W : WindingWord α)
    {L : ParityWord α} (h : W.toParity = L) :
    reduceIso f ((p.1, (p.2.val : ℤ)) :: W) (L := p :: L) (by
      rw [WindingWord.toParity_cons, h, Int.cast_natCast, ZMod.natCast_zmod_val]) =
      Iso.refl (iteratedRightDual p.2.val (f p.1)) ⊗ᵢ reduceIso f W h := by
  subst L
  obtain ⟨a, i⟩ := p
  -- At either residue, casting i.val to ℤ gives level zero or one definitionally.
  -- The index cast is then reflexive and the head comparison is the identity.
  rcases i.eq_zero_or_eq_one with rfl | rfl <;>
    simp only [reduceIso, WindingWord.evalParityIso_cons, eqToIso_refl, Iso.trans_refl]
  · erw [iteratedDualParityIso_zero, eqToIso_refl, Iso.trans_refl]
    rfl
  · erw [iteratedDualParityIso_one, eqToIso_refl, Iso.trans_refl]
    rfl

-- Allow both boundaries to be transported, in particular along reversal of a concatenation.
private theorem reduceIso_hom_append (f : α → C) {W A B : WindingWord α}
    {N L M : ParityWord α} (e : W = A ++ B) (h : W.toParity = N)
    (a : A.toParity = L) (b : B.toParity = M) :
    (reduceIso f W h).hom ≫
        eqToHom (congrArg (eval f) (by rw [← h, e, WindingWord.toParity_append, a, b])) ≫
        (evalAppendIso f L M).hom =
      eqToHom (congrArg (WindingWord.eval f) e) ≫ (WindingWord.evalAppendIso f A B).hom ≫
        ((reduceIso f A a).hom ⊗ₘ (reduceIso f B b).hom) := by
  subst W N L M
  simpa only [reduceIso, eqToIso_refl, Iso.trans_refl, eqToHom_refl, Category.id_comp,
    Iso.trans_hom, eqToIso.hom, tensorIso_hom, Category.assoc] using
    congrArg Iso.hom (WindingWord.evalParityIso_trans_evalAppendIso f A B)

-- The cons case inserts the singleton on the right, so use the inverse splittings.
private theorem reduceIso_append (f : α → C) (W M : WindingWord α)
    {L : ParityWord α} (h : W.toParity = L) :
    (WindingWord.evalAppendIso f W M).symm ≪≫
        reduceIso f (W ++ M) (L := L ++ M.toParity) (by rw [WindingWord.toParity_append, h]) =
      (reduceIso f W h ⊗ᵢ WindingWord.evalParityIso f M) ≪≫
        (evalAppendIso f L M.toParity).symm := by
  have ha := reduceIso_hom_append f (A := W) (B := M) (N := L ++ M.toParity) rfl
    (by rw [WindingWord.toParity_append, h]) h rfl
  simp only [eqToHom_refl, Category.id_comp] at ha
  apply Iso.ext
  rw [← cancel_mono (evalAppendIso f L M.toParity).hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ha, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, tensorIso_hom]
  simp only [reduceIso, eqToIso_refl, Iso.trans_refl]

private theorem evalDualIso_of_eq (f : α → C) (L : ParityWord α) (W : WindingWord α)
    (h : L.toWinding = W) :
    evalDualIso f L =
      (reduceIso f W (by rw [← h, toParity_toWinding])).rightAdjointMate ≪≫
        WindingWord.evalRightDualIso f W ≪≫
        reduceIso f W.rightDual (by rw [← h]; simp) := by
  subst W
  rfl

private theorem reduceIso_transport (f : α → C) {W M : WindingWord α}
    {L N : ParityWord α} (e : W = M) (h : M.toParity = L) (k : W.toParity = N) :
    eqToIso (congrArg (WindingWord.eval f) e) ≪≫ reduceIso f M h =
      reduceIso f W k ≪≫ eqToIso (congrArg (eval f) (k.symm.trans (e ▸ h))) := by
  subst M L N
  simp

@[simp] theorem evalDualIso_nil (f : α → C) :
    evalDualIso f [] = rightDualUnitIso C ≪≫ eqToIso (by simp) := by
  -- Both evaluations of [] unfold to the tensor unit, including under the chosen dual.
  erw [evalDualIso_of_eq f _ _ toWinding_nil, WindingWord.evalRightDualIso_nil,
    Iso.trans_assoc, reduceIso_transport f WindingWord.rightDual_nil.symm _ rfl]
  have empty : reduceIso f [] (L := []) rfl = Iso.refl (𝟙_ C) := by
    unfold reduceIso
    erw [WindingWord.evalParityIso_nil, eqToIso_refl, Iso.trans_refl]
  erw [empty, Iso.refl_trans]
  ext
  erw [Iso.trans_hom, @Iso.rightAdjointMate_hom, Iso.refl_hom, @rightAdjointMate_id,
    Category.id_comp]
  -- The remaining transports to the evaluation of the dual empty word agree by proof irrelevance.
  rfl

-- Separate the tensor calculation from the transports on winding and parity words.
omit [PivotalCategory C] [RigidCategory C] in
private theorem dualTensorFactors {X A B D E Y Z : C}
    [HasRightDual X] [HasRightDual A] [HasRightDual B]
    [HasRightDual (X ⊗ A)] [HasRightDual (X ⊗ B)]
    (e : A ≅ B) (d : Aᘁ ≅ D)
    (t : D ≅ E) (u : Xᘁ ≅ Y) (k : E ⊗ (Y ⊗ 𝟙_ C) ≅ Z) :
    (Iso.refl X ⊗ᵢ e).rightAdjointMate ≪≫ rightDualTensorIso X A ≪≫
      (d ⊗ᵢ (ρ_ _).symm) ≪≫ (t ⊗ᵢ (u ⊗ᵢ Iso.refl (𝟙_ C))) ≪≫ k =
    rightDualTensorIso X B ≪≫
      ((e.rightAdjointMate ≪≫ d ≪≫ t) ⊗ᵢ (u ≪≫ (ρ_ _).symm)) ≪≫ k := by
  ext
  simp only [Iso.trans_hom, Iso.rightAdjointMate_hom, tensorIso_hom, Iso.symm_hom,
    Iso.refl_hom]
  rw [rightDualTensorIso_hom_naturality_assoc]
  simp only [tensorHom_comp_tensorHom_assoc, rightAdjointMate_id, Category.id_comp]
  rw [tensorHom_id, rightUnitor_inv_naturality]

/-- Dualizing a cons reverses the tensor factors. The head advances one level, so an odd
head reduces from level two by the inverse pivotal isomorphism. -/
@[simp] theorem evalDualIso_cons (f : α → C) (p : α × ZMod 2) (L : ParityWord α) :
    evalDualIso f (p :: L) =
      rightDualTensorIso _ _ ≪≫
        (evalDualIso f L ⊗ᵢ (iteratedDualParityIso ((p.2.val : ℤ) + 1) (f p.1) ≪≫
          (ρ_ _).symm)) ≪≫
        (evalAppendIso f L.dual [(p.1, (((p.2.val : ℤ) + 1 : ℤ) : ZMod 2))]).symm ≪≫
        eqToIso (congrArg (eval f) (by simp)) := by
  let W := L.toWinding.rightDual
  let M : WindingWord α := [(p.1, (p.2.val : ℤ) + 1)]
  have h : W.toParity = L.dual := by simp [W]
  have ha := reduceIso_append f W M h
  rw [evalDualIso_of_eq f _ _ (toWinding_cons p L), reduceIso_cons f p _ (toParity_toWinding L),
    WindingWord.evalRightDualIso_cons]
  -- The winding evaluation of a cons unfolds to the tensor of the head and tail.
  erw [Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc]
  erw [reduceIso_transport f (WindingWord.rightDual_cons _ _).symm _
      (show (W ++ M).toParity = L.dual ++ M.toParity by rw [WindingWord.toParity_append, h]),
    ← Iso.trans_assoc (WindingWord.evalAppendIso f W M).symm, ha]
  -- After transporting the indices, naturality separates the two tensor factors.
  unfold M
  erw [iteratedDualRightDualIso_natCast, Iso.refl_trans]
  simp only [WindingWord.evalParityIso_cons, WindingWord.evalParityIso_nil, Iso.trans_assoc]
  -- The singleton evaluates to its head tensored with the unit. The tail composite
  -- is the definition of evalDualIso, with the same index casts by proof irrelevance.
  erw [dualTensorFactors]
  rfl

-- Transport the head map together with the singleton whose evaluation it determines.
private theorem transportDualHead (f : α → C) (a : α) (L : ParityWord α) {X : C}
    {i j : ZMod 2} (h : i = j) {N : ParityWord α}
    {hj : L.dual ++ [(a, j)] = N}
    (e : X ≅ iteratedDual (i.val : ℤ) (f a)) (d : X ≅ iteratedDual (j.val : ℤ) (f a))
    (he : e ≪≫ eqToIso (by rw [h]) = d) :
    (evalDualIso f L ⊗ᵢ (e ≪≫ (ρ_ _).symm)) ≪≫
        (evalAppendIso f L.dual [(a, i)]).symm ≪≫ eqToIso (congrArg (eval f) (by rw [h, hj])) =
      (evalDualIso f L ⊗ᵢ (d ≪≫ (ρ_ _).symm)) ≪≫
        (evalAppendIso f L.dual [(a, j)]).symm ≪≫ eqToIso (congrArg (eval f) hj) := by
  subst i
  rw [eqToIso_refl, Iso.trans_refl] at he
  rw [he]

/-- An even head turns into an odd port without a pivotal correction. -/
@[simp high] theorem evalDualIso_cons_zero (f : α → C) (a : α) (L : ParityWord α) :
    evalDualIso f ((a, 0) :: L) =
      rightDualTensorIso (f a) (eval f L) ≪≫
        (evalDualIso f L ⊗ᵢ (ρ_ _).symm) ≪≫
        (evalAppendIso f L.dual [(a, 1)]).symm ≪≫
        eqToIso (congrArg (eval f) (by simp)) := by
  have index : ((((0 : ZMod 2).val : ℤ) + 1 : ℤ) : ZMod 2) = 1 := by decide
  rw [evalDualIso_cons]
  congr 1
  conv_rhs => rw [← Iso.refl_trans (ρ_ (f a)ᘁ).symm]
  apply transportDualHead f a L index
  -- The successor of the integer lift of residue zero reduces to level one.
  · erw [eqToIso_refl, Iso.trans_refl, iteratedDualParityIso_one]
  · simp

/-- An odd head turns into an even port via the inverse pivotal isomorphism. -/
@[simp high] theorem evalDualIso_cons_one (f : α → C) (a : α) (L : ParityWord α) :
    evalDualIso f ((a, 1) :: L) =
      rightDualTensorIso (f a)ᘁ (eval f L) ≪≫
        (evalDualIso f L ⊗ᵢ ((pivotalIsoApp (f a)).symm ≪≫ (ρ_ _).symm)) ≪≫
        (evalAppendIso f L.dual [(a, 0)]).symm ≪≫
        eqToIso (congrArg (eval f) (by simp [show (1 : ZMod 2) + 1 = 0 by decide])) := by
  have level : ((1 : ZMod 2).val : ℤ) + 1 = 2 := by decide
  have residue : ((2 : ℤ) : ZMod 2) = 0 := by decide
  have index := (congrArg (Int.cast : ℤ → ZMod 2) level).trans residue
  rw [evalDualIso_cons]
  congr 1
  apply transportDualHead f a L index
  -- The successor of the integer lift of residue one reduces to level two.
  · erw [eqToIso_refl, Iso.trans_refl, iteratedDualParityIso_two]
  · simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- Generator isomorphisms act on chosen duals by the right adjoint mate of the inverse. -/
@[reassoc]
theorem evalDualIso_hom_naturality (e : ∀ a, f a ≅ g a) (L : ParityWord α) :
    (evalDualIso f L).hom ≫ (evalIso e L.dual).hom =
      (evalIso e L).invᘁ ≫ (evalDualIso g L).hom := by
  have h := reduceIso_hom_naturality (fun a ↦ (e a).symm) L.toWinding (toParity_toWinding L)
  rw [evalIso_symm, WindingWord.evalIso_symm, Iso.symm_hom, Iso.symm_hom] at h
  simp only [evalDualIso, Iso.trans_hom, Iso.rightAdjointMate_hom, Category.assoc]
  rw [reduceIso_hom_naturality, WindingWord.evalRightDualIso_hom_naturality_assoc,
    ← comp_rightAdjointMate_assoc, ← comp_rightAdjointMate_assoc, h]

/-- Dualizing a concatenation reverses its two blocks and dualizes each separately. -/
theorem evalDualIso_append (f : α → C) (L M : ParityWord α) :
    (evalAppendIso f L M).rightAdjointMate ≪≫ evalDualIso f (L ++ M) ≪≫
        eqToIso (congrArg (eval f) (dual_append L M)) ≪≫ evalAppendIso f M.dual L.dual =
      rightDualTensorIso _ _ ≪≫ (evalDualIso f M ⊗ᵢ evalDualIso f L) := by
  have h := reduceIso_hom_append f (N := L ++ M) (A := L.toWinding) (B := M.toWinding) rfl
    (by simp) (toParity_toWinding L) (toParity_toWinding M)
  simp only [eqToHom_refl, Category.id_comp] at h
  rw [evalDualIso_of_eq f _ _ (toWinding_append L M)]
  apply Iso.ext
  simp only [evalDualIso, Iso.trans_hom, Iso.rightAdjointMate_hom, eqToIso.hom,
    tensorIso_hom, Category.assoc]
  rw [reduceIso_hom_append f (WindingWord.rightDual_append _ _) _
      (show _ = M.dual by simp) (show _ = L.dual by simp),
    WindingWord.evalRightDualIso_hom_evalAppendIso_hom_assoc,
    ← comp_rightAdjointMate_assoc, h,
    ← comp_rightAdjointMate_assoc, Iso.inv_hom_id_assoc,
    rightDualTensorIso_hom_naturality_assoc]
  simp only [tensorHom_comp_tensorHom]

/-- Compare the evaluation of `dualPow p L` with the `p.val`-fold right dual of `eval f L`,
from the former to the latter. At odd parity this uses the inverse of `evalDualIso`. -/
noncomputable def evalDualPowIso (f : α → C) (p : ZMod 2) (L : ParityWord α) :
    eval f (dualPow p L) ≅ iteratedRightDual p.val (eval f L) :=
  if h : p = 0 then eqToIso (by subst p; rw [dualPow_zero]; rfl)
  else
    have hp := p.eq_zero_or_eq_one.resolve_left h
    eqToIso (congrArg (eval f) (by rw [hp, dualPow_one])) ≪≫
      (evalDualIso f L).symm ≪≫ eqToIso (by rw [hp]; rfl)

/-- At even parity the comparison is an index cast. At odd parity it is the inverse
of `evalDualIso` between two index casts. -/
theorem evalDualPowIso_def (f : α → C) (p : ZMod 2) (L : ParityWord α) :
    evalDualPowIso f p L =
      if h : p = 0 then eqToIso (by subst p; rw [dualPow_zero]; rfl)
      else
        have hp := p.eq_zero_or_eq_one.resolve_left h
        eqToIso (congrArg (eval f) (by rw [hp, dualPow_one])) ≪≫
          (evalDualIso f L).symm ≪≫ eqToIso (by rw [hp]; rfl) := (rfl)

@[simp] theorem evalDualPowIso_zero (f : α → C) (L : ParityWord α) :
    evalDualPowIso f 0 L = eqToIso (congrArg (eval f) (dualPow_zero L)) := by
  -- At residue zero the zeroth right dual reduces to the original object.
  rw [evalDualPowIso_def, dite_eq_left rfl]
  rfl

@[simp] theorem evalDualPowIso_one (f : α → C) (L : ParityWord α) :
    evalDualPowIso f 1 L =
      eqToIso (congrArg (eval f) (dualPow_one L)) ≪≫ (evalDualIso f L).symm := by
  -- At residue one the iterated right dual reduces to the chosen dual, so the
  -- final cast is reflexive and the initial casts differ only in their proofs.
  simp only [evalDualPowIso_def, dite_eq_right one_ne_zero]
  erw [eqToIso_refl, Iso.trans_refl]
  rfl

/-- Evaluating a dual power commutes with isomorphisms of the generators. -/
@[reassoc]
theorem evalDualPowIso_hom_naturality (e : ∀ a, f a ≅ g a) (p : ZMod 2) (L : ParityWord α) :
    (evalDualPowIso f p L).hom ≫ (iteratedRightDualMapIso p.val (evalIso e L)).hom =
      (evalIso e (dualPow p L)).hom ≫ (evalDualPowIso g p L).hom := by
  -- The values of the two residues reduce to 0 and 0 + 1, respectively, so the
  -- zero and successor rules for iteratedRightDualMapIso apply under the casts.
  rcases p.eq_zero_or_eq_one with rfl | rfl
  · rw [evalDualPowIso_zero, evalDualPowIso_zero, eqToIso.hom, eqToIso.hom]
    erw [iteratedRightDualMapIso_zero]
    exact (eqToHom_iso_hom_naturality (evalIso e) (dualPow_zero L)).symm
  · simp only [evalDualPowIso_one, Iso.trans_hom, eqToIso.hom, Iso.symm_hom]
    erw [eqToHom_iso_hom_naturality_assoc (evalIso e) (dualPow_one L),
      iteratedRightDualMapIso_succ 0, iteratedRightDualMapIso_zero,
      Iso.rightAdjointMate_hom, Iso.symm_hom, Category.assoc]
    congr 1
    exact (CommSq.horiz_inv ⟨evalDualIso_hom_naturality e L⟩).w

variable {k l : β → C}

/-- Group the ports of a substituted boundary and identify each group with the corresponding
dual power of the evaluated replacement. -/
noncomputable def evalSubstIso (k : β → C) (F : α → ParityWord β) (L : ParityWord α) :
    eval k (subst F L) ≅ eval (fun a ↦ eval k (F a)) L :=
  eqToIso (congrArg (eval k) (subst_def F L)) ≪≫
    listTensorFlatMapIso (fun q : β × ZMod 2 ↦ iteratedRightDual q.2.val (k q.1))
      (fun p : α × ZMod 2 ↦ dualPow p.2 (F p.1)) L ≪≫
    listTensorMapIso (fun p : α × ZMod 2 ↦ evalDualPowIso k p.2 (F p.1)) L

/-- The comparison groups factors using the ordered tensor comparison for `List.flatMap`. -/
theorem evalSubstIso_def (k : β → C) (F : α → ParityWord β) (L : ParityWord α) :
    evalSubstIso k F L =
      eqToIso (congrArg (eval k) (subst_def F L)) ≪≫
        listTensorFlatMapIso (fun q : β × ZMod 2 ↦ iteratedRightDual q.2.val (k q.1))
          (fun p : α × ZMod 2 ↦ dualPow p.2 (F p.1)) L ≪≫
        listTensorMapIso (fun p : α × ZMod 2 ↦ evalDualPowIso k p.2 (F p.1)) L :=
  (rfl)

/-- Grouping the substituted ports commutes with changes of generators. -/
@[reassoc]
theorem evalSubstIso_hom_naturality (e : ∀ b, k b ≅ l b) (F : α → ParityWord β)
    (L : ParityWord α) :
    (evalIso e (subst F L)).hom ≫ (evalSubstIso l F L).hom =
      (evalSubstIso k F L).hom ≫ (evalIso (fun a ↦ evalIso e (F a)) L).hom := by
  simp only [evalSubstIso_def, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [eqToHom_iso_hom_naturality_assoc (evalIso e) (subst_def F L)]
  simp only [evalIso_hom, listTensorMapIso_hom]
  rw [listTensorFlatMapIso_hom_naturality_assoc]
  congr 1
  congr 1
  dsimp only [eval]
  rw [listTensorMap_comp, listTensorMap_comp]
  congr 1
  funext p
  simpa only [evalIso_hom] using
    (evalDualPowIso_hom_naturality e p.2 (F p.1)).symm

/-- Splitting a boundary before or after grouping its replacements gives the same map. -/
@[reassoc]
theorem evalSubstIso_hom_evalAppendIso_hom (k : β → C) (F : α → ParityWord β)
    (L M : ParityWord α) :
    (evalSubstIso k F (L ++ M)).hom ≫ (evalAppendIso (fun a ↦ eval k (F a)) L M).hom =
      eqToHom (congrArg (eval k) (subst_append F L M)) ≫
        (evalAppendIso k (subst F L) (subst F M)).hom ≫
        ((evalSubstIso k F L).hom ⊗ₘ (evalSubstIso k F M).hom) := by
  simp only [evalSubstIso_def, Iso.trans_hom, eqToIso.hom, Category.assoc,
    evalAppendIso_eq_listTensorAppendIso, listTensorMapIso_hom]
  dsimp only [eval]
  rw [listTensorAppendIso_hom_naturality, listTensorFlatMapIso_hom_listTensorAppendIso_hom_assoc]
  simp only [← tensorHom_comp_tensorHom]
  rw [eqToHom_trans_assoc]
  rw [dcongr_arg (fun A ↦ (listTensorAppendIso (fun p : β × ZMod 2 ↦
    iteratedRightDual p.2.val (k p.1)) A (subst F M)).hom) (subst_def F L)]
  rw [dcongr_arg (fun A ↦ (listTensorAppendIso (fun p : β × ZMod 2 ↦
    iteratedRightDual p.2.val (k p.1)) _ A).hom) (subst_def F M)]
  simp only [eqToHom_tensorHom_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Substitution on the empty boundary is the identity on the unit up to the index cast. -/
@[simp] theorem evalSubstIso_nil (k : β → C) (F : α → ParityWord β) :
    evalSubstIso k F [] = eqToIso (by rw [subst_nil, eval_nil, eval_nil]) := by
  rw [evalSubstIso_def, listTensorFlatMapIso_nil, listTensorMapIso_nil]
  -- Both the empty flatMap and the empty parity evaluation reduce to the tensor unit.
  erw [Iso.refl_trans, Iso.trans_refl]

/-- The first block contributes the dual-power comparison and the remaining blocks
contribute the substitution comparison on the tail. -/
@[simp] theorem evalSubstIso_cons (k : β → C) (F : α → ParityWord β) (p : α × ZMod 2)
    (L : ParityWord α) :
    evalSubstIso k F (p :: L) =
      eqToIso (congrArg (eval k) (subst_cons F p L)) ≪≫
        evalAppendIso k (dualPow p.2 (F p.1)) (subst F L) ≪≫
        (evalDualPowIso k p.2 (F p.1) ⊗ᵢ evalSubstIso k F L) := by
  apply Iso.ext
  simp only [evalSubstIso_def, listTensorFlatMapIso_cons, listTensorMapIso_cons,
    evalAppendIso_eq_listTensorAppendIso, Iso.trans_hom, eqToIso.hom, tensorIso_hom,
    whiskerLeftIso_hom, Category.assoc]
  rw [dcongr_arg (fun A ↦ (listTensorAppendIso (fun q : β × ZMod 2 ↦
    iteratedRightDual q.2.val (k q.1)) _ A).hom) (subst_def F L)]
  simp only [Category.assoc, eqToHom_trans_assoc, tensorHom_def', whiskerLeft_comp,
    whiskerLeft_eqToHom, eqToHom_refl, Category.id_comp]
  -- Both sides now differ only by writing parity evaluation as its ordered tensor.
  rfl

/-- Removing the trailing unit after substituting one port leaves the comparison
for the dual power of its replacement. -/
theorem evalSubstIso_singleton_hom_comp_rightUnitor_hom (k : β → C) (F : α → ParityWord β)
    (a : α) (p : ZMod 2) :
    (evalSubstIso k F [(a, p)]).hom ≫ (ρ_ (iteratedRightDual p.val (eval k (F a)))).hom =
      eqToHom (congrArg (eval k) (by simp : subst F [(a, p)] = dualPow p (F a))) ≫
        (evalDualPowIso k p (F a)).hom := by
  simp only [evalSubstIso_def, Iso.trans_hom, eqToIso.hom, listTensorMapIso_cons,
    listTensorMapIso_nil, tensorIso_hom, Iso.refl_hom, Category.assoc]
  dsimp only [eval, listTensor_cons, listTensor_nil]
  rw [tensorHom_id, rightUnitor_naturality]
  rw [reassoc_of% listTensorFlatMapIso_singleton_hom_rightUnitor_hom, eqToHom_trans_assoc]

/-- On one port the dual-power comparison is followed by the inverse right unitor. -/
theorem evalSubstIso_singleton_hom (k : β → C) (F : α → ParityWord β) (a : α) (p : ZMod 2) :
    (evalSubstIso k F [(a, p)]).hom =
      eqToHom (congrArg (eval k) (by simp : subst F [(a, p)] = dualPow p (F a))) ≫
        (evalDualPowIso k p (F a)).hom ≫ (ρ_ _).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, evalSubstIso_singleton_hom_comp_rightUnitor_hom]

end TauCeti.ParityWord
