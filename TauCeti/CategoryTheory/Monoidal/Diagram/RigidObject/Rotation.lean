/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.RigidObject.Replacement

/-!
# Rotation of coupons with parity boundaries

A half-turn takes the right mate and identifies the chosen duals with the reversed,
parity-switched words via `TauCeti.ParityWord.evalDualIso`. We compare the second identification
with the mate of the first using the pivotal structure. Thus two turns of any coupon
recover its original map after transporting the two boundary words.
-/

public section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti.ParityWord

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategory C] {α : Type w} (f : α → C)

-- Keep the target word explicit so that splitting it does not require dependent rewriting.
private noncomputable def turn (L M : ParityWord α) (h : L.dual = M) :
    (eval f L)ᘁ ⟶ eval f M :=
  (evalDualIso f L).hom ≫ eqToHom (congrArg (eval f) h)

private theorem turn_append (L M A B : ParityWord α) (h : L.dual = A) (k : M.dual = B) :
    (evalAppendIso f L M).homᘁ ≫ turn f (L ++ M) (B ++ A) (by rw [dual_append, h, k]) ≫
        (evalAppendIso f B A).hom =
      (rightDualTensorIso _ _).hom ≫ (turn f M B k ⊗ₘ turn f L A h) := by
  subst A B
  simpa only [turn, eqToHom_refl, Category.comp_id, Iso.trans_hom, Iso.rightAdjointMate_hom,
    tensorIso_hom, eqToIso.hom, Category.assoc] using congrArg Iso.hom (evalDualIso_append f L M)

private theorem turn_nil : turn f [] [] dual_nil = (rightDualUnitIso C).hom := by
  unfold turn
  rw [evalDualIso_nil, Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans]
  -- Evaluation of the empty word computes to the unit.
  erw [eqToHom_refl, Category.comp_id]

private theorem turn_singleton (a : α) (p q : ZMod 2) (h : dual [(a, p)] = [(a, q)])
    (e : (iteratedRightDual p.val (f a))ᘁ ≅ iteratedRightDual q.val (f a))
    (d : evalDualIso f [(a, p)] =
      rightDualTensorIso (iteratedRightDual p.val (f a)) (eval f []) ≪≫
        (evalDualIso f [] ⊗ᵢ (e ≪≫ (ρ_ _).symm)) ≪≫
        (evalAppendIso f (dual []) [(a, q)]).symm ≪≫
        eqToIso (congrArg (eval f) (by rw [h, dual_nil, List.nil_append]))) :
    turn f [(a, p)] [(a, q)] h =
      (ρ_ (iteratedRightDual p.val (f a))).invᘁ ≫ e.hom ≫ (ρ_ _).inv := by
  unfold turn
  rw [d, evalDualIso_nil]
  rw! [dual_nil]
  -- The empty prefix evaluates to the unit, so the inverse append map is the left unitor.
  erw [evalAppendIso_nil]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, tensorIso_hom, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, Iso.symm_inv]
  let X := iteratedRightDual p.val (f a)
  have u := @rightDualTensorIso_rightUnitality C _ _ X _ (RightRigidCategory.rightDual _) _
  rw [← rightDualUnitIso_hom] at u
  rw [← cancel_epi (ρ_ X).rightAdjointMate.hom, Iso.rightAdjointMate_hom,
    tensorHom_def, Category.assoc]
  -- The singleton evaluates to X ⊗ 𝟙_ C, also under the chosen dual, and
  -- (eval f [])ᘁ reduces to the chosen dual of the unit in the unitality equation u.
  erw [leftUnitor_naturality]
  erw [← reassoc_of% u, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate_assoc,
    Iso.inv_hom_id, rightAdjointMate_id, Category.id_comp]

private theorem turn_append_mate (L M A B : ParityWord α) (h : L.dual = A) (k : M.dual = B)
    (ih : (turn f L A h)ᘁ = turn f A L (by rw [← h, dual_dual]) ≫
      (pivotalIsoApp (eval f L)).hom)
    (ik : (turn f M B k)ᘁ = turn f B M (by rw [← k, dual_dual]) ≫
      (pivotalIsoApp (eval f M)).hom) :
    (turn f (L ++ M) (B ++ A) (by rw [dual_append, h, k]))ᘁ =
      turn f (B ++ A) (L ++ M) (by rw [dual_append, ← h, ← k, dual_dual, dual_dual]) ≫
        (pivotalIsoApp (eval f (L ++ M))).hom := by
  have h' : A.dual = L := by rw [← h, dual_dual]
  have k' : B.dual = M := by rw [← k, dual_dual]
  have t := congrArg rightAdjointMate (turn_append f L M A B h k)
  simp only [comp_rightAdjointMate, Category.assoc] at t
  rw [← cancel_epi (evalAppendIso f B A).rightAdjointMate.hom,
    ← cancel_mono (evalAppendIso f L M).rightAdjointMate.rightAdjointMate.hom]
  simp only [Iso.rightAdjointMate_hom, Category.assoc]
  rw [t]
  rw [← pivotalIsoApp_hom_naturality, reassoc_of%
    (turn_append f B A M L k' h'), pivotalIsoApp_tensor_hom, doubleRightDualFunctor_μ]
  -- The tensor constraint has codomain written using the double dual functor.
  erw [tensorHom_comp_tensorHom_assoc, ← ih, ← ik,
    ← rightDualTensorIso_hom_naturality_assoc, Iso.hom_inv_id_assoc]

private theorem turn_singleton_mate (a : α) (p : ZMod 2) :
    (turn f [(a, p)] [(a, p + 1)] (by simp))ᘁ =
      turn f [(a, p + 1)] [(a, p)] (by simp [CharTwo.add_cancel_right]) ≫
        (pivotalIsoApp (eval f [(a, p)])).hom := by
  have z : turn f [(a, 0)] [(a, 1)] (by simp) =
      (ρ_ (f a)).invᘁ ≫ (ρ_ (f a)ᘁ).inv := by
    have d := evalDualIso_cons_zero f a []
    rw [← Iso.refl_trans (ρ_ (f a)ᘁ).symm] at d
    -- At residues zero and one, iteratedRightDual computes to f a and (f a)ᘁ.
    exact (turn_singleton f a 0 1 _ (Iso.refl _) d).trans
      (by erw [Iso.refl_hom, Category.id_comp]; rfl)
  have o : turn f [(a, 1)] [(a, 0)] (by simp [show (1 : ZMod 2) + 1 = 0 by decide]) =
      (ρ_ (f a)ᘁ).invᘁ ≫ (pivotalIsoApp (f a)).inv ≫ (ρ_ (f a)).inv :=
    turn_singleton f a 1 0 _ (pivotalIsoApp (f a)).symm (evalDualIso_cons_one f a [])
  rcases p.eq_zero_or_eq_one with rfl | rfl
  -- At levels zero and one the singleton tensors compute to X ⊗ 𝟙 and Xᘁ ⊗ 𝟙.
  · erw [z, o, comp_rightAdjointMate, Category.assoc (rightAdjointMate (ρ_ (f a)ᘁ).inv),
      Category.assoc (pivotalIsoApp (f a)).inv, pivotalIsoApp_hom_naturality (ρ_ (f a)).inv,
      Iso.inv_hom_id_assoc]
    rfl
  · erw [o, z, comp_rightAdjointMate, comp_rightAdjointMate,
      Category.assoc (rightAdjointMate (ρ_ (f a)).inv),
      Category.assoc (rightAdjointMate (ρ_ (f a)).inv),
      pivotalIsoApp_hom_naturality (ρ_ (f a)ᘁ).inv,
      pivotalIsoApp_rightDual (f a)]
    rfl

private theorem turn_mate (L A : ParityWord α) (h : L.dual = A) :
    (turn f L A h)ᘁ = turn f A L (by rw [← h, dual_dual]) ≫
      (pivotalIsoApp (eval f L)).hom := by
  induction L generalizing A with
  | nil =>
    rw [dual_nil] at h
    cases h
    rw [turn_nil]
    -- Use the rigid structure's dual of the unit throughout the unit constraint.
    erw [pivotalIsoApp_unit_hom, doubleRightDualFunctor_ε,
      ← rightDualUnitIso_inv, ← rightDualUnitIso_hom, Iso.hom_inv_id_assoc]
    exact rightAdjointMate_eq_rightMate _
  | cons p L ih =>
    rcases p with ⟨a, p⟩
    rw [dual_cons] at h
    cases h
    exact turn_append_mate f [(a, p)] L [(a, p + 1)] (dual L) (by simp) rfl
      (turn_singleton_mate f a p)
      (ih _ rfl)

/-- The mate of the boundary comparison is the comparison for the dual boundary
followed by the pivotal isomorphism, after identifying the twice-dual word. -/
@[reassoc]
theorem evalDualIso_hom_rightAdjointMate (L : ParityWord α) :
    (evalDualIso f L).homᘁ = (evalDualIso f L.dual).hom ≫
      eqToHom (congrArg (eval f) (dual_dual L)) ≫ (pivotalIsoApp (eval f L)).hom := by
  simpa only [turn, eqToHom_refl, Category.comp_id, Category.assoc] using
    turn_mate f L _ rfl

/-- A half-turn takes the right mate of a coupon from `L` to `M`. Via `evalDualIso` it maps
`M.dual` to `L.dual`, reversing each word and switching every port's parity. -/
noncomputable def halfTurn {L M : ParityWord α} (u : eval f L ⟶ eval f M) :
    eval f M.dual ⟶ eval f L.dual :=
  (evalDualIso f M).inv ≫ uᘁ ≫ (evalDualIso f L).hom

variable {L M N : ParityWord α}

/-- The map on the dual boundaries is the mate conjugated by the dual comparisons. -/
theorem halfTurn_def (u : eval f L ⟶ eval f M) :
    halfTurn f u = (evalDualIso f M).inv ≫ uᘁ ≫ (evalDualIso f L).hom := (rfl)

@[simp] theorem halfTurn_id (L : ParityWord α) :
    halfTurn f (𝟙 (eval f L)) = 𝟙 (eval f L.dual) := by
  simp [halfTurn_def]

/-- A half-turn transports a boundary equality in the opposite direction on dual words. -/
@[simp] theorem halfTurn_eqToHom (h : L = M) :
    halfTurn f (eqToHom (congrArg (eval f) h)) =
      eqToHom (congrArg (fun N ↦ eval f N.dual) h.symm) := by
  subst M
  simp

/-- Transporting a coupon along generator isomorphisms commutes with a half-turn. -/
theorem halfTurn_naturality {f g : α → C} (e : ∀ a, f a ≅ g a) (u : eval f L ⟶ eval f M) :
    halfTurn g ((evalIso e L).inv ≫ u ≫ (evalIso e M).hom) =
      (evalIso e M.dual).inv ≫ halfTurn f u ≫ (evalIso e L.dual).hom := by
  have h := (CommSq.horiz_inv ⟨evalDualIso_hom_naturality (fun a ↦ (e a).symm) M⟩).w
  rw [evalIso_symm, evalIso_symm, Iso.symm_hom, Iso.symm_inv] at h
  simp only [halfTurn_def, comp_rightAdjointMate, Category.assoc]
  rw [evalDualIso_hom_naturality, reassoc_of% h]

/-- Rotation reverses the order of stacked coupons. -/
@[simp] theorem halfTurn_comp (u : eval f L ⟶ eval f M) (v : eval f M ⟶ eval f N) :
    halfTurn f (u ≫ v) = halfTurn f v ≫ halfTurn f u := by
  simp [halfTurn_def, comp_rightAdjointMate]

/-- Two half-turns recover the original coupon after transporting its boundaries along
`dual_dual`, including when either boundary is empty. -/
@[simp] theorem halfTurn_halfTurn (u : eval f L ⟶ eval f M) :
    halfTurn f (halfTurn f u) = eqToHom (congrArg (eval f) (dual_dual L)) ≫ u ≫
      eqToHom (congrArg (eval f) (dual_dual M).symm) := by
  simp only [halfTurn_def, comp_rightAdjointMate, Category.assoc]
  rw [evalDualIso_hom_rightAdjointMate_assoc, Iso.inv_hom_id_assoc,
    ← pivotalIsoApp_hom_naturality_assoc]
  rw [← cancel_mono (eqToIso (congrArg (eval f) (dual_dual M)) ≪≫
    pivotalIsoApp (eval f M)).hom]
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [← evalDualIso_hom_rightAdjointMate, ← comp_rightAdjointMate, Iso.hom_inv_id,
    rightAdjointMate_id, Category.comp_id]

/-- A half-turn exchanges side-by-side coupons. The splitting isomorphisms keep track
of the parentheses and units of the target category. -/
@[reassoc]
theorem halfTurn_tensorHom {A B : ParityWord α} (u : eval f L ⟶ eval f M)
    (v : eval f A ⟶ eval f B) :
    halfTurn f ((evalAppendIso f L A).hom ≫ (u ⊗ₘ v) ≫ (evalAppendIso f M B).inv) ≫
        eqToHom (congrArg (eval f) (dual_append L A)) ≫ (evalAppendIso f A.dual L.dual).hom =
      eqToHom (congrArg (eval f) (dual_append M B)) ≫ (evalAppendIso f B.dual M.dual).hom ≫
        (halfTurn f v ⊗ₘ halfTurn f u) := by
  rw [← cancel_epi ((evalAppendIso f M B).rightAdjointMate ≪≫ evalDualIso f (M ++ B)).hom]
  have split (X Y : ParityWord α) := turn_append f X Y _ _ rfl rfl
  simp only [turn, eqToHom_refl, Category.comp_id, Category.assoc] at split
  simp only [Iso.trans_hom, Iso.rightAdjointMate_hom, halfTurn_def, comp_rightAdjointMate,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_rightAdjointMate_assoc, Iso.inv_hom_id, rightAdjointMate_id, Category.id_comp,
    split, reassoc_of% (split M B), rightDualTensorIso_hom_naturality_assoc]
  simp only [tensorHom_comp_tensorHom, Iso.hom_inv_id_assoc]

end TauCeti.ParityWord
