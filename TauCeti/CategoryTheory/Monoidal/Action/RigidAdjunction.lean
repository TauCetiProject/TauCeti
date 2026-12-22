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

Let `G` be a lax left-linear functor. At an object `X` with a right dual `Y`, the lineators
`μₗ G X e` are invertible (`Functor.LaxLeftLinear.isIso_μₗ_of_exactPairing`). The inverse is the
mate `Functor.LaxLeftLinear.dualLineator G X Y` of the lineators at `Y`
(`Functor.LaxLeftLinear.inv_μₗ_eq_dualLineator_app`).

For an adjunction `F ⊣ G`, the mates `adj.linearityMate Y d` are then invertible as well
(`Adjunction.isIso_linearityMate_of_exactPairing`). So over a rigid category the left adjoint of a
lax left-linear functor and the right adjoint of an oplax left-linear functor
(`Adjunction.rightAdjointLeftLinear`) are left-linear, without an invertibility hypothesis. If `F`
is left-linear, then the unit and the counit are left-linear for the structure on the right adjoint.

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

/-- The lineators at `X` and `Y` of a lax left-linear functor are compatible with the coevaluation
of an exact pairing: the coevaluation at `G.obj e` followed by `X ⊴ₗ μₗ G Y e ≫ μₗ G X (Y ⊙ₗ e)` is
the image of the coevaluation at `e`. -/
lemma actionPairingUnit_comp_μₗ (e : D') :
    actionPairingUnit X Y (G.obj e) ≫ X ⊴ₗ μₗ G Y e ≫ μₗ G X (Y ⊙ₗ e) =
      G.map (actionPairingUnit X Y e) := by
  simp only [actionPairingUnit_def, Functor.map_comp, Category.assoc]
  rw [← μₗ_associativity, μₗ_naturality_left_assoc, μₗ_unitality_inv_assoc]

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

/-- The component of `dualLineator G X Y` at `e` is the coevaluation at `G.obj (X ⊙ₗ e)`, followed
by the lineator of `G` at `Y` and the image of the evaluation at `e`. -/
lemma dualLineator_app (e : D') :
    (dualLineator G X Y).app e = actionPairingUnit X Y (G.obj (X ⊙ₗ e)) ≫
      X ⊴ₗ (μₗ G Y (X ⊙ₗ e) ≫ G.map (actionPairingCounit X Y e)) := by
  have h : Y ⊴ₗ (actionPairingUnit X Y (G.obj (X ⊙ₗ e)) ≫
      X ⊴ₗ (μₗ G Y (X ⊙ₗ e) ≫ G.map (actionPairingCounit X Y e))) ≫
        actionPairingCounit X Y (G.obj e) =
      μₗ G Y (X ⊙ₗ e) ≫ G.map (actionPairingCounit X Y e) := by
    rw [actionHomRight_comp, Category.assoc, actionPairingCounit_naturality,
      reassoc_of% (actionPairing_left_triangle X Y (G.obj (X ⊙ₗ e)))]
  exact eq_of_actionHomRight_comp_actionPairingCounit_eq X Y (m := G.obj e)
    ((dualLineator_comp_actionPairingCounit G X Y e).trans h.symm)

/-- The component of `dualLineator G X Y` at `e` is a left inverse of the lineator `μₗ G X e`. -/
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

/-- The component of `dualLineator G X Y` at `e` is a right inverse of the lineator `μₗ G X e`. -/
@[simp]
lemma dualLineator_app_comp_μₗ (e : D') :
    ((dualLineator G X Y).app e ≫ μₗ G X e : G.obj (X ⊙ₗ e) ⟶ G.obj (X ⊙ₗ e)) = 𝟙 _ := by
  have h : (actionPairingUnit X Y (G.obj (X ⊙ₗ e)) ≫
      X ⊴ₗ (μₗ G Y (X ⊙ₗ e) ≫ G.map (actionPairingCounit X Y e))) ≫ μₗ G X e = 𝟙 _ := by
    rw [actionHomRight_comp, Category.assoc, Category.assoc, μₗ_naturality_right,
      reassoc_of% (actionPairingUnit_comp_μₗ G X Y (X ⊙ₗ e)), ← G.map_comp,
      actionPairing_right_triangle, G.map_id]
  exact (congrArg (· ≫ μₗ G X e) (dualLineator_app G X Y e)).trans h

/-- The form of `dualLineator_app_comp_μₗ` for a longer composition. -/
@[simp]
lemma dualLineator_app_comp_μₗ_assoc (e : D') {Z : D} (h : G.obj (X ⊙ₗ e) ⟶ Z) :
    (dualLineator G X Y).app e ≫ μₗ G X e ≫ h = h :=
  -- As for `μₗ_comp_dualLineator_app_assoc`, `@[reassoc]` does not generate this statement.
  (Category.assoc ((dualLineator G X Y).app e) (μₗ G X e) h).symm.trans
    ((congrArg (· ≫ h) (dualLineator_app_comp_μₗ G X Y e)).trans (Category.id_comp h))

/-- The mate `dualLineator G X Y` of the lineators of a lax left-linear functor is invertible. -/
instance isIso_dualLineator : IsIso (dualLineator G X Y) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun e =>
    ⟨μₗ G X e, dualLineator_app_comp_μₗ G X Y e, μₗ_comp_dualLineator_app G X Y e⟩

/-- The lineators of a lax left-linear functor at an object `X` with a right dual `Y` are
invertible. -/
theorem isIso_μₗ_of_exactPairing (X Y : C) [ExactPairing X Y] (e : D') : IsIso (μₗ G X e) :=
  ⟨(dualLineator G X Y).app e, μₗ_comp_dualLineator_app G X Y e, dualLineator_app_comp_μₗ G X Y e⟩

/-- The inverse of the lineator `μₗ G X e` is the component of `dualLineator G X Y` at `e`. -/
-- This is no `simp` lemma, because the left side does not determine the dual object `Y`.
lemma inv_μₗ_eq_dualLineator_app (e : D') [IsIso (μₗ G X e)] :
    CategoryTheory.inv (μₗ G X e) = (dualLineator G X Y).app e :=
  IsIso.inv_eq_of_hom_inv_id (μₗ_comp_dualLineator_app G X Y e)

/-- The lineators of a lax left-linear functor at an object with a right dual are invertible. -/
instance isIso_μₗ (c : C) [HasRightDual c] (e : D') : IsIso (μₗ G c e) :=
  isIso_μₗ_of_exactPairing G c (HasRightDual.rightDual (X := c)) e

end CategoryTheory.Functor.LaxLeftLinear

namespace CategoryTheory.Adjunction

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalLeftAction C D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D']
  {F : D ⥤ D'} {G : D' ⥤ D} (adj : F ⊣ G)

/-- Let `ExactPairing X Y` be an exact pairing and let `G` be lax left-linear. The mates
`adj.linearityMate Y d` are invertible. -/
theorem isIso_linearityMate_of_exactPairing [G.LaxLeftLinear C] (X Y : C) [ExactPairing X Y]
    (d : D) : IsIso (adj.linearityMate Y d) := by
  let p := actionLeftAdjunction (M := D) X Y
  let p' := actionLeftAdjunction (M := D') X Y
  -- The mate of `lineator G Y` along the pairing is the conjugate of its mate along `adj`.
  have key := iterated_mateEquiv_conjugateEquiv adj adj p p'
    ((mateEquiv adj adj).symm (lineator G Y))
  rw [Equiv.apply_symm_apply] at key
  have h : IsIso (dualLineator G X Y) := inferInstance
  rw [dualLineator_eq_mateEquiv, key] at h
  have h' : IsIso ((mateEquiv adj adj).symm (lineator G Y)) :=
    conjugateEquiv_of_iso (adj.comp p') (p.comp adj) _
  rw [linearityMate_eq_mateEquiv_symm_app]
  exact (NatTrans.isIso_iff_isIso_app _).1 h' d

/-- For a lax left-linear right adjoint, the mate at any object with a left dual is invertible. -/
instance isIso_linearityMate [G.LaxLeftLinear C] (c : C) [HasLeftDual c] (d : D) :
    IsIso (adj.linearityMate c d) :=
  adj.isIso_linearityMate_of_exactPairing (HasLeftDual.leftDual (Y := c)) c d

variable (C) in
/-- If `F` is oplax left-linear and `C` is right rigid, the right adjoint `G` of `F` is left-linear,
with lax lineators those of `adj.rightAdjointLaxLeftLinear C`. -/
@[instance_reducible]
noncomputable def rightAdjointLeftLinear [F.OplaxLeftLinear C] [RightRigidCategory C] :
    G.LeftLinear C :=
  letI := adj.rightAdjointLaxLeftLinear C
  Functor.LeftLinear.ofLaxLeftLinear G

/-- The lax lineator of the right adjoint is the transpose of the oplax lineator followed
by the action on the counit. -/
lemma rightAdjointLeftLinear_μₗ [F.OplaxLeftLinear C] [RightRigidCategory C] (c : C) (d : D') :
    letI := adj.rightAdjointLeftLinear C
    μₗ G c d = adj.homEquiv _ _ (δₗ F c (G.obj d) ≫ c ⊴ₗ adj.counit.app d) := by
  let := adj.rightAdjointLaxLeftLinear C
  exact (Functor.LeftLinear.ofLaxLeftLinear_μₗ G c d).trans
    (adj.rightAdjointLaxLeftLinear_μₗ c d)

/-- The transpose of the oplax lineator of `F` followed by the action on the counit is invertible at
each object with a right dual: it is the lineator of `adj.rightAdjointLaxLeftLinear C`. -/
instance isIso_homEquiv_δₗ_comp_counit [F.OplaxLeftLinear C] (c : C) [HasRightDual c] (d : D') :
    IsIso (adj.homEquiv _ _ (δₗ F c (G.obj d) ≫ c ⊴ₗ adj.counit.app d)) := by
  let := adj.rightAdjointLaxLeftLinear C
  rw [← rightAdjointLaxLeftLinear_μₗ]
  exact isIso_μₗ G c d

/-- The oplax lineator of the right adjoint is the inverse of the transpose of the oplax lineator
of `F` followed by the action on the counit. -/
lemma rightAdjointLeftLinear_δₗ [F.OplaxLeftLinear C] [RightRigidCategory C] (c : C) (d : D') :
    letI := adj.rightAdjointLeftLinear C
    δₗ G c d =
      CategoryTheory.inv (adj.homEquiv _ _ (δₗ F c (G.obj d) ≫ c ⊴ₗ adj.counit.app d)) := by
  let := adj.rightAdjointLeftLinear C
  exact (Functor.LeftLinear.inv_μₗ G c d).symm.trans
    (IsIso.inv_eq_inv.mpr (adj.rightAdjointLeftLinear_μₗ c d))

/-- The lax left-linear structure of `adj.rightAdjointLeftLinear C` is
`adj.rightAdjointLaxLeftLinear C`. -/
lemma rightAdjointLeftLinear_toLaxLeftLinear [F.OplaxLeftLinear C] [RightRigidCategory C] :
    (adj.rightAdjointLeftLinear C).toLaxLeftLinear = adj.rightAdjointLaxLeftLinear C := by
  let := adj.rightAdjointLaxLeftLinear C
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
