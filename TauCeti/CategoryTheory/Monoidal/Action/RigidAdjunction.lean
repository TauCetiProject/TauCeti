/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.Pairing
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals and adjoints of left-linear functors

`Adjunction.isIso_linearityMate_iff` identifies invertibility of a mate with invertibility
of the lineator at a dual object. In a rigid category this gives a left-linear structure
on the adjoint without an extra invertibility hypothesis, and the unit and the counit of the
adjunction are left-linear.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.12, the opening
  paragraph before Exercise 7.12.1: the right and the left adjoint of a module functor between exact
  module categories over a multitensor category are module functors.
-/

public section

namespace CategoryTheory.Functor.LaxLeftLinear

open MonoidalCategory MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  (G : D' ⥤ D) [G.LaxLeftLinear C]

variable (X Y : C) [ExactPairing X Y]

/-- The lineators at `X` and `Y` of a lax left-linear functor are compatible with the evaluation
of an exact pairing: `Y ⊴ₗ μₗ G X e ≫ μₗ G Y (X ⊙ₗ e)` followed by the image of the evaluation at
`e` is the evaluation at `G.obj e`. -/
lemma μₗ_comp_actionPairingCounit (e : D') :
    Y ⊴ₗ μₗ G X e ≫ μₗ G Y (X ⊙ₗ e) ≫ G.map (actionPairingCounit X Y e) =
      actionPairingCounit X Y (G.obj e) := by
  simp only [actionPairingCounit_def, Functor.map_comp]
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
  rw [actionLeftAdjunction_counit_app, actionLeftAdjunction_counit_app, lineator_app,
    ← dualLineator_eq_mateEquiv] at h
  exact h

/-- The lineator `μₗ G X e` has the component of `dualLineator G X Y` at `e` as a left inverse. -/
@[simp]
lemma μₗ_comp_dualLineator_app (e : D') :
    (μₗ G X e ≫ (dualLineator G X Y).app e : X ⊙ₗ G.obj e ⟶ X ⊙ₗ G.obj e) = 𝟙 _ := by
  apply eq_of_actionHomRight_comp_actionPairingCounit_eq X Y (m := G.obj e)
  -- The source and target of the component are compositions of functors.
  erw [actionHomRight_comp, actionHomRight_id, Category.id_comp, Category.assoc,
    dualLineator_comp_actionPairingCounit, μₗ_comp_actionPairingCounit]

/-- The form of `μₗ_comp_dualLineator_app` for a longer composition. -/
@[simp]
lemma μₗ_comp_dualLineator_app_assoc (e : D') {Z : D} (h : X ⊙ₗ G.obj e ⟶ Z) :
    μₗ G X e ≫ (dualLineator G X Y).app e ≫ h = h :=
  -- `@[reassoc]` does not generate this statement: it leaves the composition bracketed to the left,
  -- because the source and target of the component are values of composite functors.
  (Category.assoc (μₗ G X e) ((dualLineator G X Y).app e) h).symm.trans
    ((congrArg (· ≫ h) (μₗ_comp_dualLineator_app G X Y e)).trans (Category.id_comp h))

end CategoryTheory.Functor.LaxLeftLinear

namespace CategoryTheory.Adjunction

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)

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
`adj.rightAdjointLaxLeftLinear C` are invertible. -/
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

/-- The transpose of the oplax lineator of `F` followed by the action on the counit is invertible at
each object with a right dual: it is the lineator of `isIso_μₗ_rightAdjointLaxLeftLinear`. -/
instance isIso_homEquiv_δₗ_comp_counit [F.LeftLinear C] (c : C) [HasRightDual c] (d : D') :
    IsIso (adj.homEquiv _ _ (δₗ F c (G.obj d) ≫ c ⊴ₗ adj.counit.app d)) := by
  rw [← rightAdjointLaxLeftLinear_μₗ]
  exact adj.isIso_μₗ_rightAdjointLaxLeftLinear c d

/-- The oplax lineator of the right adjoint is the inverse of the transpose of the oplax lineator
of `F` followed by the action on the counit. -/
lemma rightAdjointLeftLinear_δₗ [F.LeftLinear C] [RightRigidCategory C] (c : C) (d : D') :
    letI := adj.rightAdjointLeftLinear C
    δₗ G c d =
      CategoryTheory.inv (adj.homEquiv _ _ (δₗ F c (G.obj d) ≫ c ⊴ₗ adj.counit.app d)) := by
  let := adj.rightAdjointLeftLinear C
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← rightAdjointLeftLinear_μₗ]
  exact Functor.LeftLinear.μₗ_comp_δₗ G c d

/-- The lax left-linear structure of `adj.rightAdjointLeftLinear C` is
`adj.rightAdjointLaxLeftLinear C`. -/
lemma rightAdjointLeftLinear_toLaxLeftLinear [F.LeftLinear C] [RightRigidCategory C] :
    (adj.rightAdjointLeftLinear C).toLaxLeftLinear = adj.rightAdjointLaxLeftLinear C := by
  let := adj.rightAdjointLaxLeftLinear C
  have (c : C) (d : D') : IsIso (μₗ G c d) := adj.isIso_μₗ_rightAdjointLaxLeftLinear c d
  exact Functor.LeftLinear.ofLaxLeftLinear_toLaxLeftLinear G

variable (C)

/-- If `F` is left-linear and `C` is right rigid, the unit `𝟭 D ⟶ F ⋙ G` of the adjunction is
left-linear for the structure of `adj.rightAdjointLeftLinear C`. -/
theorem isLeftLinear_unit_rightAdjoint [F.LeftLinear C] [RightRigidCategory C] :
    letI := adj.rightAdjointLeftLinear C
    NatTrans.IsLeftLinear adj.unit C := by
  have h := adj.isLeftLinear_unit C
  rw [← rightAdjointLeftLinear_toLaxLeftLinear] at h
  exact h

/-- If `F` is left-linear and `C` is right rigid, the counit `G ⋙ F ⟶ 𝟭 D'` of the adjunction is
left-linear for the structure of `adj.rightAdjointLeftLinear C`. -/
theorem isLeftLinear_counit_rightAdjoint [F.LeftLinear C] [RightRigidCategory C] :
    letI := adj.rightAdjointLeftLinear C
    NatTrans.IsLeftLinear adj.counit C := by
  have h := adj.isLeftLinear_counit C
  rw [← rightAdjointLeftLinear_toLaxLeftLinear] at h
  exact h

end CategoryTheory.Adjunction
