/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Rigid
public import TauCeti.Algebra.Coalgebra.Comodule.LeftDual
import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Left duals of finite comodules over a Hopf algebra with bijective antipode

`TauCeti.FGComoduleCat.rigidCategory hS` supplies both duals without assuming the Hopf
algebra commutative or finite-dimensional. It keeps the existing right dual and uses the
inverse antipode for the left dual. In particular evaluation has the order `m ⊗ φ ↦ φ(m)`.
For a commutative Hopf algebra the left dual agrees with the one obtained from the braiding.

Following `TauCeti.FiniteHopfModuleCat.rigidCategory`, transport the right dual pairing of
the left dual along the evaluation isomorphism into the bidual. No flip of tensor factors
is required. See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §5.3.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w

variable {k : Type u} [Field k]

section

variable {H : Type v} [Semiring H] [HopfAlgebra k H]
  (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))

/-- The linear dual equipped with the inverse-antipode coaction. -/
-- Keep instance search on the bundle while letting the evaluation formulas take ordinary
-- linear functionals, as in `FiniteHopfModuleCat.leftDual`.
@[expose]
def leftDual (M : FGComoduleCat.{u, v, w} k H) : FGComoduleCat.{u, v, max u w} k H :=
  letI := Comodule.leftDual M hS
  of (R := k) (C := H) (Module.Dual k M)

/-- The underlying space of the left dual is the ordinary linear dual. -/
@[simp]
theorem leftDual_coe (M : FGComoduleCat.{u, v, w} k H) :
    (leftDual hS M : Type (max u w)) = Module.Dual k M :=
  (rfl)

/-- The left dual has the inverse-antipode coaction. -/
@[simp↓ high]
theorem leftDual_coact_apply (M : FGComoduleCat.{u, v, w} k H) (φ : Module.Dual k M) :
    Comodule.coact (R := k) (C := H) (M := leftDual hS M) φ = (Comodule.leftDual M hS).coact φ :=
  (rfl)

attribute [local instance] Comodule.dual

variable (M : FGComoduleCat.{u, v, u} k H)

/-- The canonical identification of a finite comodule with the right dual of its left dual. -/
def leftDualEvalIso : M ≅ dual k H (leftDual hS M) :=
  isoOfLinearEquiv (Module.evalEquiv k M) (Comodule.map_coact_leftDual_eval hS)

/-- The forward map of biduality evaluates a functional. -/
@[simp]
theorem leftDualEvalIso_hom_toLinearMap :
    (leftDualEvalIso hS M).hom.hom.toLinearMap = Module.Dual.eval k M :=
  (isoOfLinearEquiv_hom_toLinearMap (M := M) (N := dual k H (leftDual hS M))
    (Module.evalEquiv k M) (Comodule.map_coact_leftDual_eval hS)).trans
      (Module.evalEquiv_toLinearMap k M)

/-- The inverse of biduality sends a functional on the dual to its representing vector. -/
@[simp]
theorem leftDualEvalIso_inv_toLinearMap :
    (leftDualEvalIso hS M).inv.hom.toLinearMap = (Module.evalEquiv k M).symm.toLinearMap :=
  isoOfLinearEquiv_inv_toLinearMap (M := M) (N := dual k H (leftDual hS M))
    (Module.evalEquiv k M) (Comodule.map_coact_leftDual_eval hS)

/-- The inverse-antipode dual is an exact left dual. -/
@[instance_reducible]
def leftExactPairing : ExactPairing (leftDual hS M) M :=
  exactPairingCongrRight (leftDualEvalIso hS M)

/-- Finite-dimensional right comodules over a Hopf algebra with bijective antipode form a
rigid category. The right dual is the antipode dual and the left dual uses its inverse. -/
-- The carrier of `ᘁM` must reduce to the linear dual in the evaluation formulas.
@[expose, instance_reducible]
def rigidCategory : RigidCategory (FGComoduleCat.{u, v, u} k H) where
  leftDual M := { leftDual := leftDual hS M, exact := leftExactPairing hS M }

/-- The chosen left dual uses the inverse antipode. -/
@[simp]
theorem rigidCategory_leftDual :
    letI := rigidCategory hS
    (ᘁM) = leftDual hS M :=
  (rfl)

/-- Evaluation for the chosen left dual is ordinary evaluation, with the vector first. -/
@[simp]
theorem rigidCategory_evaluation_apply (m : M) (φ : Module.Dual k M) :
    letI := rigidCategory hS
    ε_ (ᘁM) M (m ⊗ₜ[k] φ) = φ m := by
  have he : (letI := rigidCategory hS
             ε_ (ᘁM) M) = (leftDualEvalIso hS M).hom ▷ leftDual hS M ≫
               dualEvaluation k H (leftDual hS M) :=
    exactPairingCongrRight_evaluation (leftDualEvalIso hS M)
  rw [he, ← tensorHom_id, ← hom_toLinearMap_apply]
  simp only [toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
    leftDualEvalIso_hom_toLinearMap, dualEvaluation_toLinearMap, LinearMap.comp_apply]
  -- The second factor is the carrier of the bundled dual, definitionally the linear dual.
  exact (congrArg (contractLeft k (Module.Dual k M))
    (TensorProduct.map_tmul (Module.Dual.eval k M) LinearMap.id m φ)).trans
      (contractLeft_apply _ _)

/-- Coevaluation for the chosen left dual is the canonical tensor of the dual space,
with the second factor identified with the original space by biduality. -/
@[simp]
theorem rigidCategory_coevaluation_toLinearMap :
    letI := rigidCategory hS
    (η_ (ᘁM) M).hom.toLinearMap =
      (Module.evalEquiv k M).symm.toLinearMap.lTensor (Module.Dual k M) ∘ₗ
        coevaluation k (Module.Dual k M) := by
  have he : (letI := rigidCategory hS
             η_ (ᘁM) M) = dualCoevaluation k H (leftDual hS M) ≫
               leftDual hS M ◁ (leftDualEvalIso hS M).inv :=
    exactPairingCongrRight_coevaluation (leftDualEvalIso hS M)
  rw [he, ← id_tensorHom]
  simp only [toLinearMap_comp, tensorHom_toLinearMap, toLinearMap_id,
    dualCoevaluation_toLinearMap, leftDualEvalIso_inv_toLinearMap, LinearMap.lTensor_def]
  -- In `coevaluation` and the identity factor of `lTensor`, `rfl` identifies the carrier
  -- of `leftDual hS M` with `Module.Dual k M` by definition, as in `leftDual_coe`.
  rfl

end

/-- For a commutative Hopf algebra, the inverse-antipode dual is the very same comodule as
the left dual chosen by `instRigidCategory` using the braiding. -/
theorem leftDual_eq_of_commSemiring {H : Type v} [CommSemiring H] [HopfAlgebra k H]
    (M : FGComoduleCat.{u, v, u} k H) :
    leftDual (Function.Involutive.bijective HopfAlgebra.antipode_antipode) M = ᘁM := by
  rw [instRigidCategory_leftDual]
  exact congrArg (fun c : Comodule k H (Module.Dual k M) ↦
    letI := c
    of (R := k) (C := H) (Module.Dual k M))
    (Comodule.leftDual_eq_dual_of_involutive HopfAlgebra.antipode_antipode)

end TauCeti.FGComoduleCat
