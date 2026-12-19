/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.HighestWeightTwo.NegativeHom.Semisimple
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic

/-! # The actual opposite-module End algebra of negative-character Hom -/

public noncomputable section
namespace TauCeti.UqSl2.LadderModule.HighestWeightTwo.NegativeHom

variable (q : ℂ) [Fact (q ≠ 0)]

/-- Local actual Hom module for its opposite-linear endomorphism algebra. -/
local instance nativeNegativeHomEndModule :
    Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeModule q

/-- Opposite source action commutes with complex scaling on the actual Hom carrier. -/
theorem oppositeSMulComm :
    SMulCommClass (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ ℂ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) where
  smul_comm x c h := (oppositeAction q x).map_smul c h

/-- Local scalar tower used by restriction of scalars and the End algebra. -/
local instance nativeNegativeHomEndTower :
    IsScalarTower ℂ (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeScalarTower q

/-- Local commuting scalars used by the complex algebra on opposite-linear End. -/
local instance nativeNegativeHomEndComm :
    SMulCommClass (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ ℂ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  oppositeSMulComm q

variable [Fact (q ^ 2 ≠ 1)]

/-- Every complex-linear End of actual Hom lifts to an actual opposite-source-linear End. -/
@[expose] def liftEnd
    (T : Module.End ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) :
    Module.End (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) where
  toFun := T
  map_add' := T.map_add
  map_smul' x h := by
    change T (oppositeAction q x h) =
      oppositeAction q x (T h)
    rw [oppositeAction_scalar q Fact.out]
    simpa only [LinearMap.smul_apply, one_apply_eq_self] using T.map_smul
      (sourceScalarEquiv q Fact.out x.unop) h

/-- Restriction and the actual lift identify opposite-module End with complex-linear End. -/
@[expose] def moduleEndComplexEquiv :
    Module.End (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) ≃ₐ[ℂ]
    Module.End ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) where
  toFun T := T.restrictScalars ℂ
  invFun := liftEnd q
  left_inv T := by ext h; rfl
  right_inv T := by ext h; rfl
  map_add' T U := by ext h; rfl
  map_mul' T U := by ext h; rfl
  map_smul' c T := by ext h; rfl

/-- The accepted source action regarded in the actual opposite-module End algebra. -/
@[expose] def moduleSourceAction :
    (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ →ₐ[ℂ]
    Module.End (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  (moduleEndComplexEquiv q).symm.toAlgHom.comp
    (oppositeAction q)

/-- The transported algebra action is still arbitrary actual source precomposition. -/
theorem moduleSourceAction_apply
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    moduleSourceAction q x h = h.comp x.unop := rfl

/-- Matrix coordinates are the same actual coordinates as the opposite-linear decomposition. -/
theorem coordinates_opposite_decomposition (hr : q ^ 2 = -1)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    letI : Module (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ ℂ :=
      characterModule q Fact.out
    coordinateEquiv q hr h =
      ![(oppositeDecomposition q hr h).1,
        (oppositeDecomposition q hr h).2] := rfl

/-- The genuine opposite-module End algebra is the full two-by-two complex matrix algebra. -/
@[expose] def moduleEndMatrixEquiv (hr : q ^ 2 = -1) :
    Module.End (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) ≃ₐ[ℂ]
    Matrix (Fin 2) (Fin 2) ℂ :=
  (moduleEndComplexEquiv q).trans
    (((coordinateEquiv q hr).conjAlgEquiv ℂ).trans
      LinearMap.toMatrixAlgEquiv')

omit [Fact (q ^ 2 ≠ 1)] in
/-- Both primitive fourth roots give the actual module-End matrix algebra
without extra hypotheses. -/
@[expose] def rootModuleEndMatrixEquiv (hr : q ^ 2 = -1) :
    Module.End (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) ≃ₐ[ℂ]
    Matrix (Fin 2) (Fin 2) ℂ := by
  let instRoot : Fact (q ^ 2 ≠ 1) := ⟨by rw [hr]; norm_num⟩
  exact moduleEndMatrixEquiv q hr

/-- The lifted arbitrary source action occupies exactly its scalar matrix coordinates. -/
theorem source_moduleEnd_matrix (hr : q ^ 2 = -1)
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ) :
    moduleEndMatrixEquiv q hr
      (liftEnd q (oppositeAction q x)) =
      sourceScalarEquiv q Fact.out x.unop • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [oppositeAction_scalar q Fact.out]
  have H : liftEnd q
      (sourceScalarEquiv q Fact.out x.unop • 1) =
      sourceScalarEquiv q Fact.out x.unop • 1 := by ext h; rfl
  rw [H, map_smul, map_one]

omit [Fact (q ^ 2 ≠ 1)] in
/-- Matrix coordinates act on every actual Hom by the standard matrix-vector product. -/
theorem moduleEnd_matrix_action (hr : q ^ 2 = -1)
    (T : Module.End (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    coordinateEquiv q hr (T h) =
      (rootModuleEndMatrixEquiv q hr T).mulVec
        (coordinateEquiv q hr h) := by
  letI : Fact (q ^ 2 ≠ 1) := ⟨by rw [hr]; norm_num⟩
  change coordinateEquiv q hr (T h) =
    (moduleEndMatrixEquiv q hr T).mulVec (coordinateEquiv q hr h)
  let E := coordinateEquiv q hr
  have H := Matrix.toLinAlgEquiv'_apply
    (moduleEndMatrixEquiv q hr T) (E h)
  change (Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv'
    ((E.conjAlgEquiv ℂ) (T.restrictScalars ℂ)))) (E h) = _ at H
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'] at H
  -- conjAlgEquiv evaluates by E ∘ T ∘ E.symm; restrictScalars has the same underlying map.
  change E ((T.restrictScalars ℂ) (E.symm (E h))) = _ at H
  rw [E.symm_apply_apply] at H
  exact H

/-- The standard off-diagonal matrix unit sends the second product coordinate to the first. -/
@[expose] def coordinateE01 : Module.End ℂ (ℂ × ℂ) where
  toFun z := (z.2, 0)
  map_add' a b := by simp
  map_smul' c z := by simp

/-- The matrix unit transported onto the actual complete negative-character Hom space. -/
@[expose] def homE01 (hr : q ^ 2 = -1) :
    Module.End ℂ (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :=
  (linearEquiv q hr).symm.toLinearMap.comp
    ((coordinateE01).comp (linearEquiv q hr).toLinearMap)

omit [Fact (q ^ 2 ≠ 1)] in
/-- Actual E01 has the claimed coordinate action on every actual native Hom. -/
theorem homE01_coordinates (hr : q ^ 2 = -1)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    linearEquiv q hr (homE01 q hr h) =
      ((linearEquiv q hr h).2, 0) := by
  change linearEquiv q hr
    ((linearEquiv q hr).symm _) = _
  rw [(linearEquiv q hr).apply_symm_apply]
  simp [coordinateE01]

omit [Fact (q ^ 2 ≠ 1)] in
/-- E01 on actual Hom is not in the opposite source-action image. -/
theorem homE01_not_mem_image (hr : q ^ 2 = -1) :
    homE01 q hr ∉ (oppositeAction q).range := by
  intro hT
  obtain ⟨c, hc⟩ := (oppositeAction_mem_range_iff q
    (by rw [hr]; norm_num) _).mp hT
  have hv := congrArg (fun T : Module.End ℂ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) =>
    linearEquiv q hr
      (T ((linearEquiv q hr).symm (0, 1)))) hc
  rw [homE01_coordinates] at hv
  have hf := congrArg Prod.fst hv
  simp [LinearMap.smul_apply, one_apply_eq_self] at hf

omit [Fact (q ^ 2 ≠ 1)] in
/-- The actual faithful source action is not onto the full complex Hom End algebra. -/
theorem oppositeAction_not_surjective (hr : q ^ 2 = -1) :
    ¬Function.Surjective (oppositeAction q) := by
  intro hs
  obtain ⟨x, hx⟩ := hs (homE01 q hr)
  exact homE01_not_mem_image q hr
    ((oppositeAction q).mem_range.mpr ⟨x, hx⟩)


/-- Arbitrary actual opposite-module End composition corresponds to matrix multiplication. -/
theorem moduleEnd_product (hr : q ^ 2 = -1)
    (T U : Module.End (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1))) :
    moduleEndMatrixEquiv q hr (T * U) =
      moduleEndMatrixEquiv q hr T *
        moduleEndMatrixEquiv q hr U :=
  (moduleEndMatrixEquiv q hr).map_mul T U

/-- Every matrix is realized by an actual opposite-module End, with its full action formula. -/
theorem moduleEnd_matrix (hr : q ^ 2 = -1)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    moduleEndMatrixEquiv q hr
      ((moduleEndMatrixEquiv q hr).symm A) = A ∧
    coordinateEquiv q hr
      ((moduleEndMatrixEquiv q hr).symm A h) =
      A.mulVec (coordinateEquiv q hr h) := by
  constructor
  · exact (moduleEndMatrixEquiv q hr).apply_symm_apply A
  · have H := moduleEnd_matrix_action q hr
      ((moduleEndMatrixEquiv q hr).symm A) h
    change coordinateEquiv q hr
      ((moduleEndMatrixEquiv q hr).symm A h) =
      (moduleEndMatrixEquiv q hr
        ((moduleEndMatrixEquiv q hr).symm A)).mulVec
          (coordinateEquiv q hr h) at H
    simpa only [(moduleEndMatrixEquiv q hr).apply_symm_apply] using H

omit [Fact (q ^ 2 ≠ 1)] in
/-- Every actual module End intertwines arbitrary opposite source action on every actual Hom. -/
theorem moduleEnd_equivariance
    (T : Module.End (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)))
    (x : (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ)
    (h : LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)) :
    T (h.comp x.unop) = (T h).comp x.unop := T.map_smul x h

/-- Full module-End matrix algebra coexists with the faithful nonfull source action. -/
theorem moduleEnd_faithful_not_full (hr : q ^ 2 = -1) :
    Function.Injective (oppositeAction q) ∧
    ¬Function.Surjective (oppositeAction q) ∧
    Function.Surjective (moduleEndMatrixEquiv q hr) :=
  ⟨oppositeAction_injective q hr,
    oppositeAction_not_surjective q hr,
    (moduleEndMatrixEquiv q hr).surjective⟩

/-- Faithful-but-not-full holds with the genuine opposite-module End algebra as target. -/
theorem moduleEnd_actual_source_image (hr : q ^ 2 = -1) :
    Function.Injective (moduleSourceAction q) ∧
    ¬Function.Surjective (moduleSourceAction q) := by
  constructor
  · intro x y h
    apply oppositeAction_injective q hr
    have H := congrArg (moduleEndComplexEquiv q) h
    simpa [moduleSourceAction] using H
  · intro hs
    apply oppositeAction_not_surjective q hr
    intro T
    obtain ⟨x, hx⟩ := hs ((moduleEndComplexEquiv q).symm T)
    refine ⟨x, ?_⟩
    have H := congrArg (moduleEndComplexEquiv q) hx
    simpa [moduleSourceAction] using H

omit [Fact (q ^ 2 ≠ 1)] in
/-- Every matrix has a unique actual module-End realization at either primitive fourth root. -/
theorem moduleEnd_root_realization (hr : q ^ 2 = -1)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃! T : Module.End (Module.End (UqSl2 q) (LadderModule q 2 1))ᵐᵒᵖ
      (LadderModule q 2 1 →ₗ[UqSl2 q] LadderModule q 0 (-1)),
      rootModuleEndMatrixEquiv q hr T = A := by
  refine ⟨(rootModuleEndMatrixEquiv q hr).symm A,
    (rootModuleEndMatrixEquiv q hr).apply_symm_apply A, ?_⟩
  intro T hT
  exact (rootModuleEndMatrixEquiv q hr).injective
    (hT.trans ((rootModuleEndMatrixEquiv q hr).apply_symm_apply A).symm)


end TauCeti.UqSl2.LadderModule.HighestWeightTwo.NegativeHom
