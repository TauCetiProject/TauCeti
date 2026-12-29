/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# Left duals of finite projective comodules

For a Hopf algebra with bijective antipode over a commutative semiring, `leftDual` twists the
linear dual by the inverse antipode. Its matrix coefficients are computed by
`dualTensorHom_map_leftDualEquiv_coact`. For involutive antipode, `leftDualIsoDual` identifies
the two duals.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Sections 2.10 and 5.3.

The structure follows the module version in `TauCeti.Algebra.Category.FiniteHopfModuleCat.Rigid`.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FGComoduleCat

universe u v w

attribute [local instance] Comodule.dual

section Projective

variable {k : Type u} [CommSemiring k] {H : Type v} [Semiring H] [HopfAlgebra k H]
variable (hS : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))

/-- The linear dual of a finite projective comodule, with the coaction twisted by the inverse of
the antipode. It is the contravariant dual for the coalgebra morphism `S⁻²`. -/
-- Not an `abbrev`, so that instance search does not find the other coaction on the linear dual.
-- `leftDualEquiv` reads its elements as functionals.
def leftDual (M : FGComoduleCat.{u, v, w} k H) [Module.Projective k M] :
    FGComoduleCat.{u, v, max u w} k H :=
  letI := Comodule.contravariantDual M (HopfAlgebra.inverseAntipodeSq hS)
  of (R := k) (C := H) (Module.Dual k M)

variable (M : FGComoduleCat.{u, v, w} k H) [Module.Projective k M]

/-- The coaction on the left dual of a finite projective comodule is the contravariant dual
coaction for the square of the inverse antipode. -/
-- This equality of linear maps needs the definition of the opaque carrier `leftDual`.
-- The public simp lemma below uses `leftDualEquiv` and keeps the two dual instances separate.
private theorem leftDual_coact :
    Comodule.coact (R := k) (C := H) (M := leftDual hS M) =
      (Comodule.contravariantDual M (HopfAlgebra.inverseAntipodeSq hS)).coact :=
  rfl

/-- The identification of the module underlying `leftDual hS M` with the linear dual. -/
def leftDualEquiv : leftDual hS M ≃ₗ[k] Module.Dual k M :=
  LinearEquiv.refl k (Module.Dual k M)

/-- The coaction of the left dual is characterized by `Σ φ₀(m) φ₁ = S⁻¹(c(φ, m))`, where `c(φ, m)`
is the matrix coefficient of `M`. -/
@[simp]
theorem dualTensorHom_map_leftDualEquiv_coact (φ : leftDual hS M) (m : M) :
    dualTensorHom k M H (TensorProduct.map (leftDualEquiv hS M).toLinearMap LinearMap.id
        (Comodule.coact (R := k) (C := H) φ)) m =
      HopfAlgebra.inverseAntipode hS
        (Comodule.matrixCoefficient (C := H) (leftDualEquiv hS M φ) m) := by
  have h (ψ : Module.Dual k M) :
      dualTensorHom k M H (TensorProduct.map LinearMap.id LinearMap.id
          ((Comodule.contravariantDual M (HopfAlgebra.inverseAntipodeSq hS)).coact ψ)) m =
        HopfAlgebra.inverseAntipode hS (Comodule.matrixCoefficient (C := H) ψ m) := by
    rw [TensorProduct.map_id, LinearMap.id_apply,
      Comodule.dualTensorHom_contravariantDual_coact_apply, HopfAlgebra.inverseAntipodeSq_apply,
      HopfAlgebra.inverseAntipode_antipode]
  rw [leftDual_coact]
  -- `leftDualEquiv` is the identity on the underlying linear dual.
  exact h φ

/-- The module underlying `leftDual hS M` is projective. -/
instance instProjectiveLeftDual : Module.Projective k (leftDual hS M) :=
  .of_equiv (leftDualEquiv hS M).symm

/-- If the antipode is involutive, the identity of the linear dual is an isomorphism between the
two duals of a finite projective comodule. -/
def leftDualIsoDual (hinv : Function.Involutive (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    leftDual hS M ≅ dual k H M :=
  isoOfLinearEquiv (N := dual k H M) (leftDualEquiv hS M) <| by
    have h : TensorProduct.map (LinearMap.id : Module.Dual k M →ₗ[k] _) LinearMap.id ∘ₗ
          (Comodule.contravariantDual M (HopfAlgebra.inverseAntipodeSq hS)).coact =
        (Comodule.dual k H M).coact ∘ₗ LinearMap.id := by
      rw [HopfAlgebra.inverseAntipodeSq_eq_id_of_involutive hinv hS, Comodule.contravariantDual_id,
        TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
    rw [leftDual_coact, dual_coact]
    rw [Comodule.dual_coact] at h
    -- `leftDualEquiv` is the identity, by definition.
    exact h

/-- The isomorphism `leftDualIsoDual` is `leftDualEquiv` on the underlying modules. -/
@[simp]
theorem leftDualIsoDual_hom_toLinearMap
    (hinv : Function.Involutive (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    (leftDualIsoDual hS M hinv).hom.hom.toLinearMap = (leftDualEquiv hS M).toLinearMap :=
  isoOfLinearEquiv_hom_toLinearMap _ _

/-- The inverse of `leftDualIsoDual` is the inverse of `leftDualEquiv` on the underlying modules. -/
@[simp]
theorem leftDualIsoDual_inv_toLinearMap
    (hinv : Function.Involutive (HopfAlgebra.antipode k : H →ₗ[k] H)) :
    (leftDualIsoDual hS M hinv).inv.hom.toLinearMap = (leftDualEquiv hS M).symm.toLinearMap :=
  isoOfLinearEquiv_inv_toLinearMap _ _

section Evaluation

variable (M : FGComoduleCat.{u, v, u} k H) [Module.Projective k M]

/-- Evaluation identifies a finite projective comodule with the antipode-twisted dual of its
inverse-antipode-twisted dual. -/
def leftDualEvalIso : M ≅ dual k H (leftDual hS M) :=
  isoOfLinearEquiv (N := dual k H (leftDual hS M)) (Module.evalEquiv k M) <| by
    let _ : Comodule k H (Module.Dual k M) :=
      Comodule.contravariantDual M (HopfAlgebra.inverseAntipodeSq hS)
    -- The outer dual is the contravariant dual for the identity.
    have h := Comodule.map_eval_coact_contravariantDual M (HopfAlgebra.inverseAntipodeSq hS)
      (CoalgHom.id k H) fun a ↦ by simp
    rw [Comodule.contravariantDual_id, Comodule.dual_coact] at h
    -- `dualCoact` takes the inner comodule structure as an argument.
    rw [← Comodule.ext (leftDual_coact hS M), ← Module.evalEquiv_toLinearMap] at h
    rw [dual_coact]
    exact h

/-- The evaluation isomorphism sends a vector `m` to the functional `φ ↦ φ m`. -/
@[simp]
theorem leftDualEvalIso_hom_apply (m : M) (φ : leftDual hS M) :
    (leftDualEvalIso hS M).hom m φ = leftDualEquiv hS M φ m := by
  rw [leftDualEvalIso]
  -- The carrier of the bundled dual is definitionally the linear dual, but matching
  -- the projection at that carrier requires unfolding the dual construction.
  erw [isoOfLinearEquiv_hom_apply]
  exact Module.Dual.eval_apply k M m φ

/-- The inverse of the evaluation isomorphism sends `x` to the vector at which each functional `φ`
has the value `x φ`. -/
@[simp]
theorem leftDualEquiv_leftDualEvalIso_inv_apply (x : dual k H (leftDual hS M))
    (φ : leftDual hS M) : leftDualEquiv hS M φ ((leftDualEvalIso hS M).inv x) = x φ := by
  rw [← leftDualEvalIso_hom_apply, Iso.inv_hom_id_apply]

/-- The inverse evaluation sends the coevaluation tensor of the left dual to the flipped
coevaluation tensor of the original comodule, with its functional read in the left dual. -/
theorem leftDualEvalIso_inv_coevaluationTensor (r : k) :
    (leftDualEvalIso hS M).inv.hom.toLinearMap.lTensor (leftDual hS M)
        (r • coevaluationTensor k (leftDual hS M)) =
      r • (leftDualEquiv hS M).symm.toLinearMap.rTensor M
        (TensorProduct.comm k _ _ (coevaluationTensor k M)) := by
  have h : (Module.evalEquiv k M).symm.toLinearMap.lTensor (Module.Dual k M)
      (r • coevaluationTensor k (Module.Dual k M)) =
        r • (LinearMap.id : Module.Dual k M →ₗ[k] _).rTensor M
          (TensorProduct.comm k _ _ (coevaluationTensor k M)) := by
    rw [map_smul, coevaluationTensor_dual, ← LinearMap.lTensor_comp_apply,
      ← Module.evalEquiv_toLinearMap, LinearEquiv.symm_comp, LinearMap.lTensor_id_apply,
      LinearMap.rTensor_id_apply]
  rw [leftDualEvalIso]
  -- The carrier of the bundled dual is definitionally the linear dual, but matching
  -- the projection at that carrier requires unfolding the dual construction.
  erw [isoOfLinearEquiv_inv_toLinearMap]
  exact h

end Evaluation

end Projective

end TauCeti.FGComoduleCat
