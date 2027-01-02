/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.CategoryTheory.Monoidal.Rigid.Similitude
import TauCeti.AlgebraicGeometry.Modules.Pullback.Free
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Polarized frames for the Siegel Levi

Given the perfect pairing between the Lie and dual Hodge factors on a scheme, a polarized
frame consists of two frames and a unit scaling the standard evaluation. In particular the
second frame is forced by the first frame and the unit. This is the frame construction of
G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §4.3.1.

We work with sections on an arbitrary test scheme. The group of changes of frames is
`GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ`, acting on the right. We use the self-duality of the finite free
sheaf and the matrix description of its automorphisms in
`FiniteLocallyFreeSheaf.generalLinearGroupMulEquivAutFree`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Matrix MulOpposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AutomorphicBundles

variable {X Y : Scheme.{u}} {L H : X.Modules}

open FiniteLocallyFreeSheaf (free generalLinearGroupMulEquivAutFree freeMatrixHom)

-- The site-level pairing has ambient category SheafOfModules, which is not reducibly
-- X.Modules. Keep the pairing in X.Modules for typeclass search on the action.
/-- The standard pairing on the free model of a Siegel frame. -/
@[instance_reducible]
def SiegelLeviFrame.standardPairing (X : Scheme.{u}) (I : Type u) [Finite I] :
    ExactPairing (free X I).obj (free X I).obj :=
  exactPairingFree X I

theorem SiegelLeviFrame.standardPairing_eq (X : Scheme.{u}) (I : Type u) [Finite I] :
    SiegelLeviFrame.standardPairing X I = exactPairingFree X I := (rfl)

/-- Frames of `L` and `H` for which the pairing `L ⊗ H ⟶ 𝒪_X` is the standard pairing
multiplied by a unit. The multiplier is recorded as an automorphism of the structure sheaf. -/
abbrev SiegelLeviFrame (I : Type u) [Finite I] (P : ExactPairing H L) :=
  (SiegelLeviFrame.standardPairing X I).Similitude P

namespace SiegelLeviFrame

open ExactPairing (Similitude)

variable {I : Type u} {P : ExactPairing H L}

/-- In polarized frames the pairing matrix is the multiplier times the identity. -/
@[simp]
theorem pairing_basis [Finite I] [DecidableEq I] (s : SiegelLeviFrame I P) (i j : I) :
    let ι : I → (𝟙_ X.Modules ⟶ (free X I).obj) := _root_.SheafOfModules.ιFree
    ((ι i ≫ s.fst.hom) ⊗ₘ (ι j ≫ s.snd.hom)) ≫ ε_ H L =
      if i = j then (ρ_ (𝟙_ X.Modules)).hom ≫ s.multiplier.asIso.hom else 0 := by
  intro ι
  rw [← tensorHom_comp_tensorHom, Category.assoc, s.pairing, ← Category.assoc]
  split
  · subst j
    exact congrArg (· ≫ s.multiplier.asIso.hom)
      (SheafOfModules.ιFree_tensorHom_ιFree_evaluation (R := X.sheaf) i)
  · rename_i h
    exact (congrArg (· ≫ s.multiplier.asIso.hom)
      (SheafOfModules.ιFree_tensorHom_ιFree_evaluation_of_ne (R := X.sheaf) h)).trans
        Limits.zero_comp

section Coordinates

open FiniteLocallyFreeSheaf
open MonoidalPreadditive

variable [Fintype I] {J : Type u} [Fintype J]

/-- Taking the mate for the standard pairings transposes the matrix of a map of free sheaves. -/
@[simp]
theorem leftMate_freeMatrixHom (A : Matrix J I Γ(X, ⊤)) :
    ExactPairing.leftMate (standardPairing X I) (standardPairing X J) (freeMatrixHom A).hom =
      (freeMatrixHom Aᵀ).hom := by
  -- Use the bicone inclusions throughout. They are definitionally the basis sections,
  -- but rewriting with the site-level inclusions would change the category from X.Modules.
  have diag {K : Type u} [Fintype K] (k : K) :
      ((freeBicone X K).ι k ⊗ₘ (freeBicone X K).ι k) ≫ (standardPairing X K).evaluation =
        (ρ_ (𝟙_ X.Modules)).hom :=
    TauCeti.SheafOfModules.ιFree_tensorHom_ιFree_evaluation (R := X.sheaf) k
  have offDiag {K : Type u} [Fintype K] {k l : K} (h : k ≠ l) :
      ((freeBicone X K).ι k ⊗ₘ (freeBicone X K).ι l) ≫ (standardPairing X K).evaluation = 0 :=
    TauCeti.SheafOfModules.ιFree_tensorHom_ιFree_evaluation_of_ne (R := X.sheaf) h
  -- Evaluate both sides on the i-th and j-th basis sections.
  let := standardPairing X I
  refine free_obj_hom_ext fun j ↦ ?_
  change (freeBicone X J).ι j ≫ _ = (freeBicone X J).ι j ≫ _
  refine ExactPairing.leftDualHom_ext (Y := (free X I).obj) ?_
  rw [← cancel_epi (ρ_ (free X I).obj).inv]
  refine free_obj_hom_ext fun i ↦ ?_
  change (freeBicone X I).ι i ≫ _ = (freeBicone X I).ι i ≫ _
  rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc, cancel_epi,
    ← tensorHom_def_assoc, ← tensorHom_def_assoc]
  rw [← tensorHom_comp_whiskerLeft_assoc,
    ExactPairing.leftMate_comp_evaluation, tensorHom_comp_whiskerRight_assoc]
  -- Expand the two columns using the basis inclusions of the free bicone.
  rw [show (freeBicone X I).ι i ≫ (freeMatrixHom A).hom = _ from ιFree_freeMatrixHom A i,
    show (freeBicone X J).ι j ≫ (freeMatrixHom Aᵀ).hom = _ from ιFree_freeMatrixHom Aᵀ j,
    unitHomFreeEquiv_symm_apply, unitHomFreeEquiv_symm_apply]
  rw [sum_tensor, tensor_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  -- Orthogonality leaves just the entry A j i in each sum.
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
  · rw [← whiskerRight_comp_tensorHom_assoc, ← whiskerLeft_comp_tensorHom_assoc,
      diag j, diag i, rightUnitor_naturality,
      ← unitors_equal, leftUnitor_naturality, transpose_apply]
  · intro k _ h
    rw [← whiskerLeft_comp_tensorHom_assoc, offDiag h.symm, Limits.comp_zero]
  · simp
  · intro k _ h
    rw [← whiskerRight_comp_tensorHom_assoc, offDiag h, Limits.comp_zero]
  · simp

/-- A unit acting on the free model of a frame has scalar matrix. -/
@[simp]
theorem scalarRightHom_free [DecidableEq I] (c : Γ(X, ⊤)ˣ) :
    (scalarRightHom (free X I).obj (unitsGlobalSectionsMulEquivAut _ c).toEnd).asHom =
      (freeMatrixHom ((c : Γ(X, ⊤)) • (1 : Matrix I I Γ(X, ⊤)))).hom := by
  refine free_obj_hom_ext fun i ↦ ?_
  -- View the basis inclusion in X.Modules so scalar naturality applies.
  change (freeBicone X I).ι i ≫ _ = (freeBicone X I).ι i ≫ _
  rw [← End.scalarRightHom_naturality, scalarRightHom_tensorUnit, MonoidHom.id_apply,
    Aut.toEnd_apply_asHom, unitsGlobalSectionsMulEquivAut_apply_hom]
  apply (unitHomFreeEquiv X I).injective
  rw [unitHomFreeEquiv_globalSectionsSmul_comp, unitHomFreeEquiv_comp_freeMatrixHom,
    Matrix.smul_mulVec, Matrix.one_mulVec]

end Coordinates

section Action

variable [Fintype I] [DecidableEq I]

/-- Matrix and unit coordinates on the group of changes of polarized frames. -/
def leviEquiv (X : Scheme.{u}) (I : Type u) [Fintype I] [DecidableEq I] :
    (GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ) ≃*
      (Aut (free X I).obj × Aut (𝟙_ X.Modules)) :=
  MulEquiv.prodCongr
    (generalLinearGroupMulEquivAutFree.trans
      ((isFiniteLocallyFree X).fullyFaithfulι.autMulEquivOfFullyFaithful _))
    (unitsGlobalSectionsMulEquivAut _)

@[simp]
theorem leviEquiv_fst_hom (a : GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ) :
    (leviEquiv X I a).1.asIso.hom = (freeMatrixHom a.1.val).hom := by
  exact congrArg (fun f ↦ f.hom)
    (FiniteLocallyFreeSheaf.generalLinearGroupMulEquivAutFree_apply_asIso_hom a.1)

@[simp]
theorem leviEquiv_fst_inv (a : GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ) :
    (leviEquiv X I a).1.asIso.inv = (freeMatrixHom (a.1⁻¹).val).hom := by
  exact congrArg (fun f ↦ f.hom)
    (FiniteLocallyFreeSheaf.generalLinearGroupMulEquivAutFree_apply_asIso_inv a.1)

@[simp]
theorem leviEquiv_snd (a : GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ) :
    (leviEquiv X I a).2 = unitsGlobalSectionsMulEquivAut _ a.2 := (rfl)

@[simp]
theorem leviEquiv_symm_fst (b : Aut (free X I).obj × Aut (𝟙_ X.Modules)) :
    ((leviEquiv X I).symm b).1 = generalLinearGroupMulEquivAutFree.symm
      (((isFiniteLocallyFree X).fullyFaithfulι.autMulEquivOfFullyFaithful (free X I)).symm b.1) :=
  (rfl)

@[simp]
theorem leviEquiv_symm_snd (b : Aut (free X I).obj × Aut (𝟙_ X.Modules)) :
    ((leviEquiv X I).symm b).2 = (unitsGlobalSectionsMulEquivAut _).symm b.2 := (rfl)

/-- The right action of the Siegel Levi, written as a left action of its opposite. -/
instance : MulAction (GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ)ᵐᵒᵖ (SiegelLeviFrame I P) :=
  MulAction.compHom _ (MonoidHom.op (leviEquiv X I).toMonoidHom)

variable (s : SiegelLeviFrame I P) (a : GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ)

/-- Write the matrix action as precomposition by the corresponding automorphisms. -/
theorem op_smul_eq : op a • s = op (leviEquiv X I a) • s := (rfl)

/-- Transport along a similitude of Hodge factors commutes with the right Levi action. -/
@[simp]
theorem op_smul_trans {L' H' : X.Modules} {Q : ExactPairing H' L'} (g : P.Similitude Q) :
    (op a • s).trans g = op a • s.trans g := by
  rw [op_smul_eq, Similitude.smul_trans, op_smul_eq (s.trans g)]

/-- The Lie frame changes by the matrix itself. -/
@[simp]
theorem op_smul_fst_hom : (op a • s).fst.hom = (freeMatrixHom a.1.val).hom ≫ s.fst.hom := by
  rw [op_smul_eq, Similitude.smul_fst, Iso.trans_hom, unop_op, leviEquiv_fst_hom]

@[simp]
theorem op_smul_multiplier : (op a • s).multiplier =
    s.multiplier * unitsGlobalSectionsMulEquivAut _ a.2 := by
  rw [op_smul_eq, Similitude.smul_multiplier, unop_op, leviEquiv_snd]

/-- The dual Hodge frame changes by the transpose of the inverse matrix, scaled by the unit. -/
@[simp]
theorem op_smul_snd_hom : (op a • s).snd.hom =
    (freeMatrixHom ((a.2 : Γ(X, ⊤)) • (a.1⁻¹).valᵀ)).hom ≫ s.snd.hom := by
  rw [op_smul_eq, Similitude.smul_snd_hom, unop_op, leviEquiv_fst_inv, leviEquiv_snd,
    leftMate_freeMatrixHom, scalarRightHom_free, ← Category.assoc]
  have h := FiniteLocallyFreeSheaf.freeMatrixHom_mul
    ((a.2 : Γ(X, ⊤)) • (1 : Matrix I I Γ(X, ⊤))) (a.1⁻¹).valᵀ
  rw [smul_mul_assoc, one_mul] at h
  exact congrArg (fun f ↦ f.hom ≫ s.snd.hom) h.symm

/-- A polarized frame trivializes the frame space equivariantly. A Lie frame alone suffices,
by completing it with multiplier one via `ExactPairing.Similitude.ofIso`. -/
def leviTrivialization : (GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ) ≃ SiegelLeviFrame I P :=
  (leviEquiv X I).toEquiv.trans s.trivialization

@[simp]
theorem leviTrivialization_apply : s.leviTrivialization a = op a • s :=
  s.trivialization_apply (leviEquiv X I a)

/-- The trivialization intertwines right multiplication with the Siegel Levi action. -/
theorem leviTrivialization_mul (b : GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ) :
    s.leviTrivialization (a * b) = op b • s.leviTrivialization a := by
  rw [leviTrivialization_apply, op_mul, mul_smul, leviTrivialization_apply]

/-- Recover the change of frame in matrix and unit coordinates. -/
theorem leviTrivialization_symm_apply (t : SiegelLeviFrame I P) :
    s.leviTrivialization.symm t = (leviEquiv X I).symm (s.trivialization.symm t) := (rfl)

@[simp]
theorem leviTrivialization_symm_op_smul : s.leviTrivialization.symm (op a • s) = a := by
  rw [← leviTrivialization_apply, Equiv.symm_apply_apply]

@[simp]
theorem op_leviTrivialization_symm_smul (t : SiegelLeviFrame I P) :
    op (s.leviTrivialization.symm t) • s = t := by
  rw [← leviTrivialization_apply, Equiv.apply_symm_apply]

/-- No nonidentity Levi element fixes a polarized frame. -/
instance : IsCancelSMul (GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ)ᵐᵒᵖ (SiegelLeviFrame I P) :=
  MulAction.isCancelSMul_compHom (MonoidHom.op (leviEquiv X I).toMonoidHom)
    (MulEquiv.op (leviEquiv X I)).injective

/-- The right action is transitive whenever frames exist. -/
instance : MulAction.IsPretransitive (GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ)ᵐᵒᵖ (SiegelLeviFrame I P) :=
  MulAction.isPretransitive_compHom (f := MonoidHom.op (leviEquiv X I).toMonoidHom)
    (MulEquiv.op (leviEquiv X I)).surjective

end Action

/-- A perfect pairing with a finite locally free Lie factor admits polarized frames locally,
with the index set given by the rank at the point. -/
theorem exists_mem_nonempty (E : FiniteLocallyFreeSheaf X) (P : ExactPairing H E.obj) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty (SiegelLeviFrame (ULift.{u} (Fin (E.rank x)))
      ((pullback U.ι).mapExactPairing H E.obj)) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := FiniteLocallyFreeSheaf.exists_mem_nonempty_pullback_iso_free
    (𝟙 X) E x (n := E.rank x) (fun y hy ↦ congrArg E.rank hy)
  let V := (𝟙 X) ⁻¹ᵁ U
  let i := (isFiniteLocallyFree V).ι.mapIso e.symm
  refine ⟨V, hx, ⟨Similitude.ofIso _ _ (i ≪≫ ?_) 1⟩⟩
  exact eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj V.ι E)

section BaseChange

variable [Finite I] (s : SiegelLeviFrame I P) (f : Y ⟶ X)

/-- Pull back a polarized frame, identifying the free model on the source with the pullback
of the free model on the target. Its second factor uses the dual identification. -/
def baseChange : SiegelLeviFrame I ((pullback f).mapExactPairing H L) :=
  let e : (pullback f).obj (free X I).obj ≅ (free Y I).obj :=
    _root_.SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I
  (Similitude.ofIso _ _ e.symm 1).trans (s.map (pullback f))

/-- Pulling back a transported frame amounts to transporting by the pulled-back similitude. -/
@[simp]
theorem baseChange_trans {L' H' : X.Modules} {Q : ExactPairing H' L'} (g : P.Similitude Q) :
    baseChange (s.trans g) f = (s.baseChange f).trans (g.map (pullback f)) := by
  dsimp only [baseChange]
  rw [Similitude.map_trans, Similitude.trans_assoc]

@[simp]
theorem baseChange_fst : (s.baseChange f).fst =
    let e : (pullback f).obj (free X I).obj ≅ (free Y I).obj :=
      _root_.SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I
    e.symm ≪≫ (pullback f).mapIso s.fst := by
  dsimp only [baseChange]
  rw [Similitude.trans_fst, Similitude.ofIso_fst, Similitude.map_fst]

/-- Pullback of the dual frame uses the inverse transpose of the free comparison. -/
@[simp]
theorem baseChange_snd_hom : (s.baseChange f).snd.hom =
    let e : (pullback f).obj (free X I).obj ≅ (free Y I).obj :=
      _root_.SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I
    let _ := standardPairing X I
    ExactPairing.leftMate ((pullback f).mapExactPairing (free X I).obj (free X I).obj)
      (standardPairing Y I) e.hom ≫ (pullback f).map s.snd.hom := by
  dsimp only [baseChange]
  rw [Similitude.trans_snd, Iso.trans_hom, Similitude.ofIso_snd_hom,
    Similitude.map_snd, Functor.mapIso_hom]
  -- The site-level comparison has inverse of its symmetry definitionally equal to its hom.
  simp
  rfl

@[simp]
theorem baseChange_multiplier : (s.baseChange f).multiplier =
    (Functor.Monoidal.εIso (pullback f)).symm.conjAut ((pullback f).mapAut _ s.multiplier) := by
  dsimp only [baseChange]
  rw [Similitude.trans_multiplier, Similitude.ofIso_multiplier, mul_one,
    Similitude.map_multiplier]

/-- The pullback multiplier acts on the structure sheaf through the unit comparison. -/
theorem baseChange_multiplier_hom :
    (s.baseChange f).multiplier.asIso.hom =
      (pullbackObjUnitIso f).inv ≫ (pullback f).map s.multiplier.asIso.hom ≫
        (pullbackObjUnitIso f).hom := by
  simp only [baseChange_multiplier, Iso.conjAut_apply, Iso.trans_hom, Functor.mapAut_apply_asIso,
    Functor.mapIso_hom, Iso.symm_hom, Iso.symm_inv, Functor.Monoidal.εIso_hom,
    Functor.Monoidal.εIso_inv, pullback_ε, pullback_η]

/-- Pullback along the identity recovers the frame under the canonical identification. -/
@[simp]
theorem baseChange_id :
    (s.baseChange (𝟙 X)).trans (Similitude.ofIso _ P ((pullbackId X).app L) 1) = s := by
  apply Similitude.ext
  · apply Iso.ext
    simp only [Similitude.trans_fst, Similitude.ofIso_fst, baseChange_fst, Iso.trans_hom,
      Functor.mapIso_hom, Iso.app_hom, Category.assoc]
    -- View the free comparison in X.Modules to cancel it against its inverse.
    let e : (pullback (𝟙 X)).obj (free X I).obj ≅ (free X I).obj :=
      _root_.SheafOfModules.pullbackObjFreeIso (𝟙 X : X ⟶ X).toRingCatSheafHom I
    have h : e.hom = (pullbackId X).hom.app (free X I).obj := pullbackObjFreeIso_id X I
    change e.inv ≫ _ = s.fst.hom
    rw [(pullbackId X).hom.naturality, ← h, Iso.inv_hom_id_assoc, Functor.id_map]
  · rw [Similitude.trans_multiplier, Similitude.ofIso_multiplier, one_mul]
    apply Aut.ext
    apply Iso.ext
    simp only [baseChange_multiplier_hom]
    rw [pullbackObjUnitIso_id, (pullbackId X).hom.naturality, ← pullbackObjUnitIso_id,
      Iso.inv_hom_id_assoc, Functor.id_map]

/-- Successive pullbacks agree with pullback along the composite after identifying the Lie
factors by the pullback composition isomorphism with multiplier one. -/
@[simp]
theorem baseChange_comp {Z : Scheme.{u}} (g : Z ⟶ Y) :
    ((s.baseChange f).baseChange g).trans
      (Similitude.ofIso _ ((pullback (g ≫ f)).mapExactPairing H L)
        ((pullbackComp g f).app L) 1) = s.baseChange (g ≫ f) := by
  apply Similitude.ext
  · apply Iso.ext
    simp only [Similitude.trans_fst, Similitude.ofIso_fst, baseChange_fst, Iso.trans_hom,
      Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
    have h := (pullbackComp g f).hom.naturality s.fst.hom
    simp only [Functor.comp_map] at h
    rw [h]
    exact pullbackObjFreeIso_inv_comp_assoc g f I _
  · rw [Similitude.trans_multiplier, Similitude.ofIso_multiplier, one_mul]
    apply Aut.ext
    apply Iso.ext
    simp only [baseChange_multiplier_hom, Functor.map_comp, Category.assoc]
    have h := (pullbackComp g f).hom.naturality s.multiplier.asIso.hom
    simp only [Functor.comp_map] at h
    rw [← pullbackObjUnitIso_inv_comp, ← pullbackObjUnitIso_comp]
    simp only [Category.assoc, ← reassoc_of% h, Iso.hom_inv_id_app_assoc]

end BaseChange

section Equivariance

variable [Fintype I] [DecidableEq I] (s : SiegelLeviFrame I P) (f : Y ⟶ X)
  (a : GL I Γ(X, ⊤) × Γ(X, ⊤)ˣ)

/-- Change of frames commutes with arbitrary pullback, applying the map on global functions
to both the matrix entries and the multiplier. -/
theorem baseChange_op_smul :
    (op a • s).baseChange f =
      op (GeneralLinearGroup.map f.appTop.hom a.1, Units.map f.appTop.hom.toMonoidHom a.2) •
        s.baseChange f := by
  apply Similitude.ext
  · apply Iso.ext
    let e : (pullback f).obj (free X I).obj ≅ (free Y I).obj :=
      _root_.SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I
    simp only [baseChange_fst, op_smul_fst_hom, Iso.trans_hom, Functor.mapIso_hom,
      Functor.map_comp]
    rw [← Category.assoc, ← Category.assoc, cancel_mono]
    -- Read the site-level free comparison as an iso in Y.Modules so rewriting sees its inverse.
    change e.inv ≫ _ = _ ≫ e.inv
    rw [e.inv_comp_eq, ← Category.assoc, e.eq_comp_inv]
    exact FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom f a.1.val
  · simp only [baseChange_multiplier, op_smul_multiplier, map_mul]
    congr 1
    apply Aut.ext
    apply Iso.ext
    simp only [Iso.conjAut_apply, Iso.trans_hom, Functor.mapAut_apply_asIso,
      Functor.mapIso_hom, unitsGlobalSectionsMulEquivAut_apply_hom, pullback_map_globalSectionsSmul,
      globalSectionsSmul_naturality, Iso.symm_hom, Iso.symm_inv, Iso.hom_inv_id_assoc,
      Units.coe_map, RingHom.coe_toMonoidHom]

end Equivariance

end SiegelLeviFrame

end TauCeti.AutomorphicBundles
