/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Lie.Dual

import TauCeti.LinearAlgebra.Pi

/-!
# Iterated dual tensor powers of a Lie module

Tensoring copies of the algebraic dual of `V` onto `M` gives a tower with diagonal Lie action.
For finite projective `V`, an equivariant projection lifts along a bilinear action satisfying
the commutator rule. A basis of `V` gives tuple-indexed coordinates.
-/

public section

namespace TauCeti

open scoped TensorProduct

universe r v w

variable {R : Type r} [CommRing R]

/-- The degree-`t` tensor space has `t` leading dual factors tensored onto the coefficient module.
The universe of `M` contains those of `R` and `V`, so that every degree lies in it. -/
noncomputable abbrev dualTensorTower (V : Type v) [AddCommGroup V] [Module R V]
    (M : ModuleCat.{max r v w} R) : ℕ → ModuleCat.{max r v w} R
  | 0 => M
  | t + 1 => ModuleCat.of R (Module.Dual R V ⊗[R] dualTensorTower V M t)

variable {L : Type*} [LieRing L] [LieAlgebra R L] {V : Type v} [AddCommGroup V] [Module R V]
  {M : ModuleCat.{max r v w} R}
  [LieRingModule L V] [LieModule R L V] [LieRingModule L M] [LieModule R L M]

/-- A Lie ring action and its compatibility with scalar multiplication. -/
private structure DualTensorTowerLieAction (L : Type*) [LieRing L] [LieAlgebra R L]
    (M : ModuleCat R) where
  /-- The bracket action on the underlying additive group. -/
  [ringModule : LieRingModule L M]
  /-- Scalar compatibility for the bracket action. -/
  linearAction : LieModule R L M

/-- The recursive diagonal Lie module structure of the dual tensor tower. -/
private noncomputable def dualTensorTowerLieAction :
    (t : ℕ) → DualTensorTowerLieAction L (dualTensorTower V M t)
  | 0 => { ringModule := ‹LieRingModule L M›, linearAction := ‹LieModule R L M› }
  | t + 1 =>
    let prev := dualTensorTowerLieAction t
    let _ := prev.ringModule
    let _ := prev.linearAction
    { ringModule := TensorProduct.LieModule.lieRingModule
      linearAction := TensorProduct.LieModule.lieModule }

/-- Each higher degree uses the ordinary diagonal action on a binary tensor product. -/
@[no_expose]
noncomputable instance dualTensorTowerLieRingModule (t : ℕ) :
    LieRingModule L (dualTensorTower V M t) :=
  (dualTensorTowerLieAction t (L := L) (V := V) (M := M)).ringModule

/-- The diagonal action on the dual tensor tower is linear. -/
noncomputable instance dualTensorTowerLieModule (t : ℕ) :
    LieModule R L (dualTensorTower V M t) := by
  unfold dualTensorTowerLieRingModule
  exact (dualTensorTowerLieAction t (L := L) (V := V) (M := M)).linearAction

/-- The degree-zero tower uses the coefficient module's bracket. -/
@[simp]
theorem dualTensorTower_lie_zero (a : L) (z : dualTensorTower V M 0) :
    @Bracket.bracket L (dualTensorTower V M 0)
      (dualTensorTowerLieRingModule (V := V) (M := M) 0).toBracket a z =
      @Bracket.bracket L M ‹LieRingModule L M›.toBracket a z := (rfl)

/-- At successor degree the tower action agrees with the binary tensor action. -/
theorem dualTensorTower_lie_succ (t : ℕ) (a : L)
    (z : dualTensorTower V M (t + 1)) :
    @Bracket.bracket L (dualTensorTower V M (t + 1))
      (dualTensorTowerLieRingModule (V := V) (M := M) (t + 1)).toBracket a z =
      @Bracket.bracket L (Module.Dual R V ⊗[R] dualTensorTower V M t)
        TensorProduct.LieModule.lieRingModule.toBracket a z := (rfl)

/-- In successor degree the Lie action acts on the leading dual and on the tail. -/
@[simp]
theorem dualTensorTower_lie_tmul (t : ℕ) (a : L) (f : Module.Dual R V)
    (m : dualTensorTower V M t) :
    @Bracket.bracket L (dualTensorTower V M (t + 1))
      (dualTensorTowerLieRingModule (V := V) (M := M) (t + 1)).toBracket a (f ⊗ₜ[R] m) =
      ⁅a, f⁆ ⊗ₜ[R] m + f ⊗ₜ[R] ⁅a, m⁆ :=
  (dualTensorTower_lie_succ t a (f ⊗ₜ[R] m)).trans (TensorProduct.LieModule.lie_tmul_right a f m)

/-- Contraction of the successor bracket is the commutator action on evaluation. -/
@[simp]
theorem dualTensorHom_dualTensorTower_lie (t : ℕ) (a : L)
    (z : dualTensorTower V M (t + 1)) (X : V) :
    dualTensorHom R V (dualTensorTower V M t)
        (@Bracket.bracket L (dualTensorTower V M (t + 1))
          (dualTensorTowerLieRingModule (V := V) (M := M) (t + 1)).toBracket a z) X =
      ⁅a, dualTensorHom R V (dualTensorTower V M t) z X⁆ -
        dualTensorHom R V (dualTensorTower V M t) z ⁅a, X⁆ :=
  (congrArg (dualTensorHom R V (dualTensorTower V M t) · X) (dualTensorTower_lie_succ t a z)).trans
    (dualTensorHom_lie_apply a z X)

section Map

variable {U : Type*} [AddCommGroup U] [Module R U] [Module.Finite R V] [Module.Projective R V]

/-- Lift a projection through `t` slots. Contraction against a leading argument `X`
applies the corresponding endomorphism before applying the map of degree `t - 1`. -/
noncomputable def dualTensorTowerMap (act : V →ₗ[R] Module.End R U) (P : U →ₗ[R] M) :
    (t : ℕ) → U →ₗ[R] dualTensorTower V M t
  | 0 => P
  | t + 1 =>
    ((dualTensorHomEquiv R V (dualTensorTower V M t)).symm.toLinearMap).comp
      ((LinearMap.llcomp R V U (dualTensorTower V M t) (dualTensorTowerMap act P t)).comp
        act.flip)

/-- With no dual slots, the tower map is the coefficient projection. -/
@[simp]
theorem dualTensorTowerMap_zero (act : V →ₗ[R] Module.End R U)
    (P : U →ₗ[R] M) : dualTensorTowerMap act P 0 = P := (rfl)

/-- Contraction removes the leading dual factor of the tower map. -/
@[simp]
theorem dualTensorHom_dualTensorTowerMap_succ (act : V →ₗ[R] Module.End R U)
    (P : U →ₗ[R] M) (t : ℕ) (y : U) (X : V) :
    dualTensorHom R V (dualTensorTower V M t) (dualTensorTowerMap act P (t + 1) y) X =
      dualTensorTowerMap act P t (act X y) := by
  simp [dualTensorTowerMap]

variable [LieRingModule L U]

/-- A bilinear action satisfying the commutator rule lifts an equivariant projection to an
equivariant map into every degree of the dual tensor tower. -/
theorem dualTensorTowerMap_map_lie (act : V →ₗ[R] Module.End R U)
    (P : U →ₗ[R] M) (hP : ∀ (a : L) y, P ⁅a, y⁆ = ⁅a, P y⁆)
    (hact : ∀ (a : L) X y, act ⁅a, X⁆ y = ⁅a, act X y⁆ - act X ⁅a, y⁆)
    (t : ℕ) (a : L) (y : U) :
    dualTensorTowerMap act P t ⁅a, y⁆ = ⁅a, dualTensorTowerMap act P t y⁆ := by
  induction t generalizing y with
  | zero => rw [dualTensorTowerMap_zero, dualTensorTower_lie_zero, hP]
  | succ t ih =>
    apply (dualTensorHomEquiv R V (dualTensorTower V M t)).injective
    rw [← LinearEquiv.coe_toLinearMap, toLinearMap_dualTensorHomEquiv]
    apply LinearMap.ext
    intro X
    calc
      _ = dualTensorTowerMap act P t (act X ⁅a, y⁆) :=
        dualTensorHom_dualTensorTowerMap_succ act P t _ X
      _ = ⁅a, dualTensorTowerMap act P t (act X y)⁆ -
          dualTensorTowerMap act P t (act ⁅a, X⁆ y) := by
        rw [← ih, ← map_sub, hact, sub_sub_cancel]
      _ = ⁅a, dualTensorHom R V (dualTensorTower V M t)
          (dualTensorTowerMap act P (t + 1) y) X⁆ -
          dualTensorHom R V (dualTensorTower V M t)
            (dualTensorTowerMap act P (t + 1) y) ⁅a, X⁆ := by
        exact congrArg₂ (fun u v : dualTensorTower V M t ↦ ⁅a, u⁆ - v)
          (dualTensorHom_dualTensorTowerMap_succ act P t y X).symm
          (dualTensorHom_dualTensorTowerMap_succ act P t y ⁅a, X⁆).symm
      _ = _ := (dualTensorHom_dualTensorTower_lie t a (dualTensorTowerMap act P (t + 1) y) X).symm

end Map

section Coordinates

variable {J : Type*} [Module.Finite R V] [Module.Projective R V]

/-- Contraction against tuples of basis elements gives coordinates of the tensor tower. -/
noncomputable def dualTensorTowerCoordinates (b : Module.Basis J R V) :
    (t : ℕ) → dualTensorTower V M t ≃ₗ[R] ((Fin t → J) → M)
  | 0 => (LinearEquiv.funUnique (Fin 0 → J) R M).symm
  | t + 1 => dualTensorHomEquiv R V (dualTensorTower V M t) ≪≫ₗ
      (b.constr R).symm ≪≫ₗ
      LinearEquiv.piCongrRight (fun _ ↦ dualTensorTowerCoordinates b t) ≪≫ₗ
      LinearEquiv.finTupleUncurry R J M t

/-- Degree-zero coordinates identify a coefficient with the constant function on empty tuples. -/
@[simp]
theorem dualTensorTowerCoordinates_zero (b : Module.Basis J R V) :
    dualTensorTowerCoordinates (M := M) b 0 =
      (LinearEquiv.funUnique (Fin 0 → J) R M).symm := (rfl)

/-- Computing tensor coordinates contracts the leading slot and then the remaining slots. -/
@[simp]
theorem dualTensorTowerCoordinates_succ_apply (b : Module.Basis J R V) (t : ℕ)
    (z : dualTensorTower V M (t + 1)) (w : Fin (t + 1) → J) :
    dualTensorTowerCoordinates b (t + 1) z w =
      dualTensorTowerCoordinates b t
        (dualTensorHom R V (dualTensorTower V M t) z (b (w 0))) (Fin.tail w) := by
  simp only [dualTensorTowerCoordinates, LinearEquiv.trans_apply, LinearEquiv.finTupleUncurry_apply,
    LinearEquiv.piCongrRight_apply, Module.Basis.constr_symm_apply, ← LinearEquiv.coe_toLinearMap
      (dualTensorHomEquiv R V (dualTensorTower V M t)), toLinearMap_dualTensorHomEquiv]

end Coordinates

end TauCeti
