/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.Pairing
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals and adjoints of left-linear functors

`Adjunction.isIso_linearityMate_iff` identifies invertibility of a mate with invertibility
of the lineator at a dual object. In a rigid category this gives a left-linear structure
on the adjoint without an extra invertibility hypothesis.
-/

public section

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {M : Type*} [Category* M] [MonoidalLeftAction C M] (X Y : C) [ExactPairing X Y]

/-- Two morphisms `f g : a ⟶ X ⊙ₗ m` are equal if they are equal after acting by `Y` and
composing with `actionPairingCounit X Y m`. -/
lemma eq_of_actionHomRight_comp_actionPairingCounit_eq {a m : M} {f g : a ⟶ X ⊙ₗ m}
    (h : Y ⊴ₗ f ≫ actionPairingCounit X Y m = Y ⊴ₗ g ≫ actionPairingCounit X Y m) :
    f = g := by
  -- The hom-equivalence is applied to an arbitrary arrow so both sides of the goal
  -- can be rewritten without unfolding the action functor at each occurrence.
  have key (k : a ⟶ (actionLeft M X).obj m) :
      ((actionLeftAdjunction (M := M) X Y).homEquiv a m).symm k =
        (actionLeft M Y).map k ≫ actionPairingCounit X Y m := by
    rw [Adjunction.homEquiv_counit, actionLeftAdjunction_counit_app]
  apply ((actionLeftAdjunction (M := M) X Y).homEquiv a m).symm.injective
  exact (key f).trans (h.trans (key g).symm)

/-- Evaluate the counit on an arbitrary object by first acting with the tensor unit. -/
private lemma pairingCounit_eq (m : M) :
    actionPairingCounit X Y m = (αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom := by
  have ht (A : C) :
      actionPairingCounit X Y (A ⊙ₗ m) =
        (αₗ Y X (A ⊙ₗ m)).inv ≫ ε_ X Y ⊵ₗ (A ⊙ₗ m) ≫ (λₗ (A ⊙ₗ m)).hom := by
    apply (cancel_epi (Y ⊴ₗ (αₗ X A m).hom)).mp
    rw [actionPairingCounit_tensor]
    simp only [comp_actionHomLeft, Category.assoc, whiskerRight_actionHomLeft,
      leftUnitor_actionHom, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (associator_actionHom_inv_hom Y X A m)]
  apply (cancel_epi (Y ⊴ₗ X ⊴ₗ ((λₗ m).hom : (𝟙_ C) ⊙ₗ m ⟶ m))).mp
  rw [actionPairingCounit_naturality, ht]
  symm
  simp only [Category.assoc]
  rw [actionUnitIso_hom_naturality, ← action_exchange_assoc]
  simp only [tensor_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace CategoryTheory.Functor.LaxLeftLinear

open MonoidalCategory MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  (G : D' ⥤ D) [G.LaxLeftLinear C]

/-- The lineators `μₗ G c e : c ⊙ₗ G.obj e ⟶ G.obj (c ⊙ₗ e)` of a lax left-linear functor `G`, as
a natural transformation `G ⋙ actionLeft D c ⟶ actionLeft D' c ⋙ G`. -/
def lineator (c : C) : TwoSquare G (actionLeft D' c) (actionLeft D c) G where
  app e := μₗ G c e
  naturality _ _ f := μₗ_naturality_right G c f

/-- The component of `lineator G c` at `e` is the lineator `μₗ G c e`. -/
@[simp]
lemma lineator_app (c : C) (e : D') : (lineator G c).app e = μₗ G c e :=
  (rfl)

variable (X Y : C) [ExactPairing X Y]

/-- The lineators at `X` and `Y` of a lax left-linear functor are compatible with the evaluation
of an exact pairing: `Y ⊴ₗ μₗ G X e ≫ μₗ G Y (X ⊙ₗ e)` followed by the image of the evaluation at
`e` is the evaluation at `G.obj e`. -/
lemma μₗ_comp_actionPairingCounit (e : D') :
    Y ⊴ₗ μₗ G X e ≫ μₗ G Y (X ⊙ₗ e) ≫ G.map (actionPairingCounit X Y e) =
      actionPairingCounit X Y (G.obj e) := by
  simp only [pairingCounit_eq, Functor.map_comp]
  rw [μₗ_associativity_inv_assoc, ← μₗ_naturality_left_assoc, ← μₗ_unitality]

/-- The mate of the lineators `lineator G Y` along the adjunctions `Y ⊙ₗ - ⊣ X ⊙ₗ -` of an exact
pairing `ExactPairing X Y`. Its component at `e` is a map `G.obj (X ⊙ₗ e) ⟶ X ⊙ₗ G.obj e`. -/
noncomputable def dualLineator : TwoSquare (actionLeft D' X) G G (actionLeft D X) :=
  mateEquiv (actionLeftAdjunction (M := D') X Y) (actionLeftAdjunction (M := D) X Y)
    (lineator G Y)

/-- Express the dual lineator as the mate of the lineator for the paired object. -/
lemma dualLineator_eq_mateEquiv :
    dualLineator G X Y =
      mateEquiv (actionLeftAdjunction (M := D') X Y) (actionLeftAdjunction (M := D) X Y)
        (lineator G Y) :=
  (rfl)

/-- The component of `dualLineator G X Y` at `e` is characterized by its image under `Y ⊴ₗ -`
followed by the evaluation at `G.obj e`. -/
lemma dualLineator_comp_actionPairingCounit (e : D') :
    Y ⊴ₗ (dualLineator G X Y).app e ≫ actionPairingCounit X Y (G.obj e) =
      μₗ G Y (X ⊙ₗ e) ≫ G.map (actionPairingCounit X Y e) := by
  have h := mateEquiv_counit (actionLeftAdjunction (M := D') X Y)
    (actionLeftAdjunction (M := D) X Y) (lineator G Y) e
  rw [actionLeftAdjunction_counit_app, actionLeftAdjunction_counit_app] at h
  exact h

/-- The lineator `μₗ G X e` has the component of `dualLineator G X Y` at `e` as a left inverse. -/
@[reassoc]
lemma μₗ_comp_dualLineator_app (e : D') :
    μₗ G X e ≫ (dualLineator G X Y).app e = 𝟙 _ := by
  apply eq_of_actionHomRight_comp_actionPairingCounit_eq X Y (m := G.obj e)
  -- The source and target of the component are compositions of functors.
  erw [actionHomRight_comp, actionHomRight_id, Category.id_comp, Category.assoc,
    dualLineator_comp_actionPairingCounit, μₗ_comp_actionPairingCounit]

attribute [simp] μₗ_comp_dualLineator_app

end CategoryTheory.Functor.LaxLeftLinear

namespace CategoryTheory.Adjunction

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)

/-- The mate `adj.linearityMate c d` is the component at `d` of the transpose, along `adj` and
`adj`, of the natural transformation `lineator G c`. -/
lemma linearityMate_eq_mateEquiv_symm_app [G.LaxLeftLinear C] (c : C) (d : D) :
    adj.linearityMate c d = ((mateEquiv adj adj).symm (lineator G c)).app d := by
  apply (adj.homEquiv _ _).injective
  rw [homEquiv_linearityMate]
  exact (unit_mateEquiv_symm adj adj (lineator G c) d).trans (adj.homEquiv_unit ..).symm

/-- Let `ExactPairing X Y` be an exact pairing and let `G` be lax left-linear. The mates
`adj.linearityMate Y d` are all invertible if and only if the lineators `μₗ G X e` are all
invertible. -/
theorem isIso_linearityMate_iff [G.LaxLeftLinear C] (X Y : C) [ExactPairing X Y] :
    (∀ d : D, IsIso (adj.linearityMate Y d)) ↔ ∀ e : D', IsIso (μₗ G X e) := by
  let p := actionLeftAdjunction (M := D) X Y
  let p' := actionLeftAdjunction (M := D') X Y
  have key := iterated_mateEquiv_conjugateEquiv adj adj p p'
    ((mateEquiv adj adj).symm (lineator G Y))
  rw [Equiv.apply_symm_apply] at key
  have h₁ : (∀ d : D, IsIso (adj.linearityMate Y d)) ↔
      IsIso ((mateEquiv adj adj).symm (lineator G Y)) := by
    refine Iff.trans ?_ (NatTrans.isIso_iff_isIso_app _).symm
    exact forall_congr' fun d => by
      rw [linearityMate_eq_mateEquiv_symm_app]
      exact Iff.rfl
  have h₂ : IsIso ((mateEquiv adj adj).symm (lineator G Y)) ↔ IsIso (dualLineator G X Y) := by
    rw [dualLineator_eq_mateEquiv, key]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · infer_instance
    · exact conjugateEquiv_of_iso (adj.comp p') (p.comp adj) _
  have h₃ : IsIso (dualLineator G X Y) ↔ ∀ e : D', IsIso (μₗ G X e) := by
    have aux (e : D') (r : G.obj (X ⊙ₗ e) ⟶ X ⊙ₗ G.obj e) (hr : μₗ G X e ≫ r = 𝟙 _) :
        IsIso r ↔ IsIso (μₗ G X e) :=
      ⟨fun _ => IsIso.of_isIso_fac_right hr, fun _ => IsIso.of_isIso_fac_left hr⟩
    exact Iff.trans (NatTrans.isIso_iff_isIso_app _)
      (forall_congr' fun e => aux e _ (μₗ_comp_dualLineator_app G X Y e))
  exact h₁.trans (h₂.trans h₃)

/-- For a left-linear right adjoint, the mate at any object with a left dual is invertible. -/
instance isIso_linearityMate [G.LeftLinear C] (c : C) [HasLeftDual c] (d : D) :
    IsIso (adj.linearityMate c d) :=
  (adj.isIso_linearityMate_iff (HasLeftDual.leftDual (Y := c)) c).2 (fun _ => inferInstance) d

/-- For `F ⊣ G` with `F` oplax left-linear, the mate of the lax lineator of `G` (for the lax
structure `adj.rightAdjointLaxLeftLinear C`) is the oplax lineator of `F`. -/
lemma linearityMate_rightAdjointLaxLeftLinear [F.OplaxLeftLinear C] (c : C) (d : D) :
    letI := adj.rightAdjointLaxLeftLinear C
    adj.linearityMate c d = δₗ F c d := by
  let := adj.rightAdjointLaxLeftLinear C
  -- Separate the triangle identity from naturality so rewriting does not have to match
  -- the composite functors in the types of the unit and counit components.
  have aux (u : d ⟶ G.obj (F.obj d)) (v : F.obj (G.obj (F.obj d)) ⟶ F.obj d)
      (h : F.map u ≫ v = 𝟙 _) :
      F.map (c ⊴ₗ u) ≫ δₗ F c (G.obj (F.obj d)) ≫ c ⊴ₗ v = δₗ F c d := by
    rw [δₗ_naturality_right_assoc, ← actionHomRight_comp, h, actionHomRight_id, Category.comp_id]
  have key : F.map (c ⊴ₗ adj.unit.app d) ≫ δₗ F c (G.obj (F.obj d)) ≫
      c ⊴ₗ adj.counit.app (F.obj d) = δₗ F c d :=
    aux _ _ (adj.left_triangle_components d)
  have aux' (u : d ⟶ G.obj (F.obj d)) (w : F.obj (c ⊙ₗ G.obj (F.obj d)) ⟶ c ⊙ₗ F.obj d)
      (h : F.map (c ⊴ₗ u) ≫ w = δₗ F c d) :
      c ⊴ₗ u ≫ adj.unit.app _ ≫ G.map w = adj.unit.app (c ⊙ₗ d) ≫ G.map (δₗ F c d) := by
    rw [← adj.unit_naturality_assoc, ← Functor.map_comp, h]
  apply (adj.homEquiv _ _).injective
  rw [homEquiv_linearityMate, rightAdjointLaxLeftLinear_μₗ, homEquiv_unit, homEquiv_unit]
  exact aux' _ _ key

/-- If `F` is left-linear and `c` has a right dual, the lax lineators `μₗ G c d` of the structure
`adj.rightAdjointLaxLeftLinear C` are invertible: they are mates of the invertible lineators of
`F` at the right dual of `c`, see `isIso_linearityMate_iff`. -/
theorem isIso_μₗ_rightAdjointLaxLeftLinear [F.LeftLinear C] (c : C) [HasRightDual c]
    (d : D') :
    letI := adj.rightAdjointLaxLeftLinear C
    IsIso (μₗ G c d) := by
  let := adj.rightAdjointLaxLeftLinear C
  have h (e : D) : IsIso (adj.linearityMate (HasRightDual.rightDual (X := c)) e) := by
    rw [linearityMate_rightAdjointLaxLeftLinear]
    infer_instance
  exact (adj.isIso_linearityMate_iff c (HasRightDual.rightDual (X := c))).1 h d

variable (C) in
/-- If `F` is left-linear and `C` is right rigid, the right adjoint `G` of `F` is left-linear,
with lax lineators those of `adj.rightAdjointLaxLeftLinear C`. -/
@[instance_reducible]
noncomputable def rightAdjointLeftLinear [F.LeftLinear C] [RightRigidCategory C] :
    G.LeftLinear C :=
  letI := adj.rightAdjointLaxLeftLinear C
  haveI (c : C) (d : D') : IsIso (μₗ G c d) := adj.isIso_μₗ_rightAdjointLaxLeftLinear c d
  Functor.LeftLinear.ofLaxLeftLinear G

/-- The lax lineator of the right adjoint is the transpose of the oplax lineator followed
by the action on the counit. -/
lemma rightAdjointLeftLinear_μₗ [F.LeftLinear C] [RightRigidCategory C] (c : C) (d : D') :
    letI := adj.rightAdjointLeftLinear C
    μₗ G c d = adj.homEquiv _ _ (δₗ F c (G.obj d) ≫ c ⊴ₗ adj.counit.app d) := by
  let := adj.rightAdjointLaxLeftLinear C
  have (x : C) (y : D') : IsIso (μₗ G x y) := adj.isIso_μₗ_rightAdjointLaxLeftLinear x y
  exact (Functor.LeftLinear.ofLaxLeftLinear_μₗ G c d).trans
    (adj.rightAdjointLaxLeftLinear_μₗ c d)

/-- The oplax lineator of the right adjoint is the inverse of its lax lineator. -/
lemma rightAdjointLeftLinear_δₗ [F.LeftLinear C] [RightRigidCategory C] (c : C) (d : D') :
    letI := adj.rightAdjointLeftLinear C
    δₗ G c d = CategoryTheory.inv (μₗ G c d) := by
  let := adj.rightAdjointLeftLinear C
  apply IsIso.eq_inv_of_hom_inv_id
  simp

end CategoryTheory.Adjunction
