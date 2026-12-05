/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Lie.Dual

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Iterated dual tensor powers of a Lie module

The degree-`t` space is obtained by tensoring `t` copies of the algebraic dual of
`V` onto the coefficient module `M`. It carries the diagonal Lie action. For
finite `V`, an equivariant projection and a bilinear action satisfying the
commutator identity induce an equivariant map into every degree. Evaluating on
tuples of basis vectors identifies the tower with arrays of coefficients in `M`.
-/

public section

namespace TauCeti

open scoped TensorProduct

universe u

/-- The degree-t tensor space has t leading dual factors tensored onto
the coefficient module. -/
noncomputable abbrev detectionTensorSpace (V M : ModuleCat.{u} ℂ) :
    ℕ → ModuleCat.{u} ℂ
  | 0 => M
  | t + 1 => ModuleCat.of ℂ (Module.Dual ℂ V ⊗[ℂ] detectionTensorSpace V M t)

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {V M : ModuleCat.{u} ℂ}
  [LieRingModule L V] [LieModule ℂ L V] [LieRingModule L M] [LieModule ℂ L M]

/-- A Lie ring action and its compatibility with complex scalar multiplication. -/
private structure DetectionTensorLieAction (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    (M : ModuleCat ℂ) where
  /-- The bracket action on the underlying additive group. -/
  [ringModule : LieRingModule L M]
  /-- Scalar compatibility for the bracket action. -/
  linearAction : LieModule ℂ L M

/-- The recursive diagonal Lie module structure of the detection tensor tower. -/
private noncomputable def detectionTensorLieAction :
    (t : ℕ) → DetectionTensorLieAction L (detectionTensorSpace V M t)
  | 0 => { ringModule := ‹LieRingModule L M›, linearAction := ‹LieModule ℂ L M› }
  | t + 1 =>
    let prev := detectionTensorLieAction t
    let _ := prev.ringModule
    let _ := prev.linearAction
    { ringModule := TensorProduct.LieModule.lieRingModule
      linearAction := TensorProduct.LieModule.lieModule }

/-- Each higher degree uses the ordinary diagonal action on a binary tensor product. -/
@[no_expose]
noncomputable instance detectionTensorLieRingModule (t : ℕ) :
    LieRingModule L (detectionTensorSpace V M t) :=
  (detectionTensorLieAction t (L := L) (V := V) (M := M)).ringModule

/-- The diagonal action on the detection tensor tower is complex linear. -/
noncomputable instance detectionTensorLieModule (t : ℕ) :
    LieModule ℂ L (detectionTensorSpace V M t) := by
  unfold detectionTensorLieRingModule
  exact (detectionTensorLieAction t (L := L) (V := V) (M := M)).linearAction

/-- The degree-zero bracket is the bracket on the coefficient module. -/
theorem detectionTensorSpace_lie_zero (a : L) (m : detectionTensorSpace V M 0) :
    @Bracket.bracket L (detectionTensorSpace V M 0)
        (detectionTensorLieRingModule (L := L) (V := V) (M := M) 0).toBracket a m =
      (⁅a, (m : M)⁆ : M) :=
  (rfl)

-- At successor degree the recursive instance selects Mathlib's binary tensor action.
private theorem detectionTensorSpace_lie_succ (t : ℕ) (a : L)
    (z : detectionTensorSpace V M (t + 1)) :
    @Bracket.bracket L (detectionTensorSpace V M (t + 1))
        (detectionTensorLieRingModule (L := L) (V := V) (M := M) (t + 1)).toBracket a z =
      @Bracket.bracket L (Module.Dual ℂ V ⊗[ℂ] detectionTensorSpace V M t)
        TensorProduct.LieModule.lieRingModule.toBracket a z :=
  rfl

/-- In successor degree the Lie action acts on the leading dual and on the tail. -/
theorem detectionTensorSpace_lie_tmul (t : ℕ) (a : L) (f : Module.Dual ℂ V)
    (m : detectionTensorSpace V M t) :
    @Bracket.bracket L (detectionTensorSpace V M (t + 1))
        (detectionTensorLieRingModule (L := L) (V := V) (M := M) (t + 1)).toBracket a
        (f ⊗ₜ[ℂ] m) = ⁅a, f⁆ ⊗ₜ[ℂ] m + f ⊗ₜ[ℂ] ⁅a, m⁆ := by
  rw [detectionTensorSpace_lie_succ]
  exact TensorProduct.LieModule.lie_tmul_right a f m

/-- Contraction of the successor bracket is the commutator action on evaluation. -/
theorem dualTensorHom_detectionTensorSpace_lie (t : ℕ) (a : L)
    (z : detectionTensorSpace V M (t + 1)) (X : V) :
    dualTensorHom ℂ V (detectionTensorSpace V M t)
        (@Bracket.bracket L (detectionTensorSpace V M (t + 1))
          (detectionTensorLieRingModule (L := L) (V := V) (M := M) (t + 1)).toBracket a z) X =
      ⁅a, dualTensorHom ℂ V (detectionTensorSpace V M t) z X⁆ -
        dualTensorHom ℂ V (detectionTensorSpace V M t) z ⁅a, X⁆ := by
  rw [detectionTensorSpace_lie_succ]
  exact dualTensorHom_lie_apply (V := V) (M := detectionTensorSpace V M t) a z X

section Map

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ V]

/-- Lift a projection through `t` slots. Contraction against a leading argument `X`
applies the corresponding endomorphism before applying the map of degree `t - 1`. -/
noncomputable def detectionTensorMap (act : V →ₗ[ℂ] Module.End ℂ U) (P : U →ₗ[ℂ] M) :
    (t : ℕ) → U →ₗ[ℂ] detectionTensorSpace V M t
  | 0 => P
  | t + 1 =>
    ((dualTensorHomEquiv ℂ V (detectionTensorSpace V M t)).symm.toLinearMap).comp
      ((LinearMap.llcomp ℂ V U (detectionTensorSpace V M t) (detectionTensorMap act P t)).comp
        act.flip)

/-- With no dual slots, the detection tensor map is the coefficient projection. -/
theorem detectionTensorMap_zero (act : V →ₗ[ℂ] Module.End ℂ U)
    (P : U →ₗ[ℂ] M) (y : U) : detectionTensorMap act P 0 y = P y :=
  (rfl)

/-- Contraction removes the leading dual factor of the detection tensor. -/
@[simp]
theorem dualTensorHom_detectionTensorMap_succ (act : V →ₗ[ℂ] Module.End ℂ U)
    (P : U →ₗ[ℂ] M) (t : ℕ) (y : U) (X : V) :
    dualTensorHom ℂ V (detectionTensorSpace V M t) (detectionTensorMap act P (t + 1) y) X =
      detectionTensorMap act P t (act X y) := by
  rw [detectionTensorMap]
  simp

variable [LieRingModule L U]

/-- A bilinear action satisfying the commutator rule lifts an equivariant projection to an
equivariant map into every degree of the dual tensor tower. -/
theorem detectionTensorMap_map_lie (act : V →ₗ[ℂ] Module.End ℂ U)
    (P : U →ₗ[ℂ] M) (hP : ∀ (a : L) y, P ⁅a, y⁆ = ⁅a, P y⁆)
    (hact : ∀ (a : L) X y, act ⁅a, X⁆ y = ⁅a, act X y⁆ - act X ⁅a, y⁆)
    (t : ℕ) (a : L) (y : U) :
    detectionTensorMap act P t ⁅a, y⁆ = ⁅a, detectionTensorMap act P t y⁆ := by
  induction t generalizing y with
  | zero =>
    rw [detectionTensorSpace_lie_zero, detectionTensorMap_zero, detectionTensorMap_zero]
    exact hP a y
  | succ t ih =>
    apply (dualTensorHomEquiv ℂ V (detectionTensorSpace V M t)).injective
    rw [← LinearEquiv.coe_toLinearMap, toLinearMap_dualTensorHomEquiv]
    apply LinearMap.ext
    intro X
    calc
      _ = detectionTensorMap act P t (act X ⁅a, y⁆) :=
        dualTensorHom_detectionTensorMap_succ act P t _ X
      _ = ⁅a, detectionTensorMap act P t (act X y)⁆ -
          detectionTensorMap act P t (act ⁅a, X⁆ y) := by
        rw [← ih, ← map_sub, hact, sub_sub_cancel]
      _ = ⁅a, dualTensorHom ℂ V (detectionTensorSpace V M t)
          (detectionTensorMap act P (t + 1) y) X⁆ -
          dualTensorHom ℂ V (detectionTensorSpace V M t)
            (detectionTensorMap act P (t + 1) y) ⁅a, X⁆ := by
        exact congrArg₂ (fun u v : detectionTensorSpace V M t ↦ ⁅a, u⁆ - v)
          (dualTensorHom_detectionTensorMap_succ act P t y X).symm
          (dualTensorHom_detectionTensorMap_succ act P t y ⁅a, X⁆).symm
      _ = _ :=
        (dualTensorHom_detectionTensorSpace_lie t a (detectionTensorMap act P (t + 1) y) X).symm

end Map

section Coordinates

variable {J : Type*} {V M : ModuleCat.{u} ℂ} [Module.Finite ℂ V]

private def finTupleUncurry (J N : Type*) [AddCommGroup N] [Module ℂ N] (t : ℕ) :
    (J → (Fin t → J) → N) ≃ₗ[ℂ] ((Fin (t + 1) → J) → N) :=
  (LinearEquiv.curry ℂ N J (Fin t → J)).symm ≪≫ₗ
    LinearEquiv.funCongrLeft ℂ N (Fin.consEquiv (fun _ : Fin (t + 1) ↦ J)).symm

@[simp]
private theorem finTupleUncurry_apply {N J : Type*} [AddCommGroup N] [Module ℂ N]
    {t : ℕ} (f : J → (Fin t → J) → N) (w : Fin (t + 1) → J) :
    finTupleUncurry J N t f w = f (w 0) (Fin.tail w) :=
  rfl

/-- Contraction against tuples of basis elements gives coordinates of the tensor tower. -/
noncomputable def detectionTensorCoordinates (b : Module.Basis J ℂ V) :
    (t : ℕ) → detectionTensorSpace V M t ≃ₗ[ℂ] ((Fin t → J) → M)
  | 0 => (LinearEquiv.funUnique (Fin 0 → J) ℂ M).symm
  | t + 1 => dualTensorHomEquiv ℂ V (detectionTensorSpace V M t) ≪≫ₗ
      (b.constr ℂ).symm ≪≫ₗ
      LinearEquiv.piCongrRight (fun _ ↦ detectionTensorCoordinates b t) ≪≫ₗ
      finTupleUncurry J M t

/-- Degree-zero coordinates identify a coefficient with the constant function on empty tuples. -/
@[simp]
theorem detectionTensorCoordinates_zero (b : Module.Basis J ℂ V) :
    detectionTensorCoordinates (M := M) b 0 =
      (LinearEquiv.funUnique (Fin 0 → J) ℂ M).symm := by
  rw [detectionTensorCoordinates]

/-- Computing tensor coordinates contracts the leading slot and then the remaining slots. -/
@[simp]
theorem detectionTensorCoordinates_succ (b : Module.Basis J ℂ V) (t : ℕ)
    (z : detectionTensorSpace V M (t + 1)) (w : Fin (t + 1) → J) :
    detectionTensorCoordinates b (t + 1) z w =
      detectionTensorCoordinates b t
        (dualTensorHom ℂ V (detectionTensorSpace V M t) z (b (w 0))) (Fin.tail w) := by
  simp only [detectionTensorCoordinates, LinearEquiv.trans_apply, finTupleUncurry_apply,
    LinearEquiv.piCongrRight_apply, Module.Basis.constr_symm_apply, ← LinearEquiv.coe_toLinearMap
      (dualTensorHomEquiv ℂ V (detectionTensorSpace V M t)), toLinearMap_dualTensorHomEquiv]

end Coordinates

end TauCeti
