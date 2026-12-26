/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.Connection.Integrable
import TauCeti.RingTheory.Connection.Contraction

/-!
# A rank-one connection that is not integrable

Let `k` be a commutative ring and `A = k[x, y]`. The connection `∇ f = df + f y dx` on `A` satisfies
`⁅∇_{∂x}, ∇_{∂y}⁆ 1 = -1`, while `⁅∂x, ∂y⁆ = 0`. So for `k ≠ 0` it is neither flat nor integrable.
-/

namespace TauCeti.Examples.NonintegrableConnection

open _root_.KaehlerDifferential MvPolynomial TensorProduct

variable (k : Type*) [CommRing k]

/-- The polynomial ring `k[x, y]`, with `x = X 0` and `y = X 1`. -/
public abbrev A : Type _ := MvPolynomial (Fin 2) k

/-- The connection `∇ f = df + f y dx` on `k[x, y]`. -/
public noncomputable def connection : ModuleConnection (D k (A k)) (A k) where
  toAddMonoidHom := (D k (A k)).moduleConnection.toAddMonoidHom +
    ((TensorProduct.mk (A k) (A k) Ω[A k⁄k]).flip ((X 1 : A k) • D k (A k) (X 0))).toAddMonoidHom
  leibniz' f g := by
    simp only [add_apply, ModuleConnection.toAddMonoidHom_apply,
      ModuleConnection.leibniz, LinearMap.toAddMonoidHom_coe, map_smul, smul_add]
    abel

/-- The value of the connection on a polynomial. -/
public theorem connection_apply (f : A k) :
    connection k f = 1 ⊗ₜ D k (A k) f + f ⊗ₜ ((X 1 : A k) • D k (A k) (X 0)) := by
  rw [← Derivation.moduleConnection_apply]
  rfl

/-- The covariant derivative along a derivation `E` is `f ↦ E f + y E(x) f`. -/
public theorem evalDerivation_connection (E : Derivation k (A k) (A k)) (f : A k) :
    (connection k).evalDerivation E f = E f + X 1 * E (X 0) * f := by
  rw [ModuleConnection.evalDerivation_eq_contract, ModuleConnection.contract_apply,
    connection_apply]
  simp [mul_assoc]

/-- The partial derivatives `∂x` and `∂y` commute. -/
private theorem lie_pderiv :
    (⁅(pderiv 0 : Derivation k (A k) (A k)), (pderiv 1 : Derivation k (A k) (A k))⁆ :
      Derivation k (A k) (A k)) = 0 := by
  refine Derivation.ext fun f ↦ ?_
  rw [Derivation.commutator_apply, pderiv_comm, sub_self, zero_apply]

/-- The curvature of the connection on `∂x` and `∂y` sends `1` to `-1`. -/
public theorem evalCurvature_connection :
    (connection k).evalCurvature (pderiv (0 : Fin 2)) (pderiv (1 : Fin 2)) (1 : A k) = -1 := by
  rw [ModuleConnection.evalCurvature_apply, lie_pderiv]
  simp [Ring.lie_def, evalDerivation_connection]

/-- The connection is not flat. -/
public theorem not_isFlat_connection [Nontrivial k] : ¬ (connection k).IsFlat := fun h ↦ by
  have h1 := evalCurvature_connection k
  rw [ModuleConnection.isFlat_iff_forall_evalCurvature_eq_zero.mp h, LinearMap.zero_apply] at h1
  exact neg_ne_zero.mpr one_ne_zero h1.symm

-- The connection is not integrable.
example [Nontrivial k] : ¬ (connection k).IsIntegrable
    (KaehlerDeRham.isExtDeriv_extDeriv k (MvPolynomial (Fin 2) k)) :=
  fun h ↦ not_isFlat_connection k h.isFlat

end TauCeti.Examples.NonintegrableConnection
