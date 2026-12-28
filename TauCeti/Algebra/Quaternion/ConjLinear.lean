/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-!
# Left Hamilton actions on complex vector spaces

A left Hamilton action extending the given complex scalars is determined by the action of
the second generator. This operator is conjugate-linear and squares to minus the identity.
Conversely these two properties suffice, by the universal property of the quaternion algebra.
-/

public noncomputable section

namespace Quaternion

open QuaternionAlgebra (Basis)
open scoped ComplexConjugate

local notation "𝐁" => (Basis.self ℝ : Basis ℍ (-1 : ℝ) 0 (-1))

/-- The second Hamilton generator conjugates complex scalars. -/
theorem j_mul_ofComplex (z : ℂ) : (𝐁).j * ofComplex z = ofComplex (conj z) * (𝐁).j := by
  ext <;> simp [coe_ofComplex]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

private def actionBasis (J : V →ₛₗ[starRingEnd ℂ] V) (hJ : ∀ x, J (J x) = -x) :
    Basis (Module.End ℝ V) (-1 : ℝ) 0 (-1) where
  i := Algebra.lsmul ℝ ℝ V Complex.I
  j := J.restrictScalarsₛₗ (fun r : ℝ ↦ Complex.conj_ofReal r)
  k := Algebra.lsmul ℝ ℝ V Complex.I * J.restrictScalarsₛₗ (fun r : ℝ ↦ Complex.conj_ofReal r)
  i_mul_i := by simp [← map_mul]
  j_mul_j := by
    refine LinearMap.ext fun x ↦ ?_
    simp [hJ]
  i_mul_j := rfl
  j_mul_i := by
    refine LinearMap.ext fun x ↦ ?_
    simp [map_smulₛₗ]

/-- The second generator acts conjugate-linearly on a compatible complex space. -/
def conjLinearOfAction (ρ : ℍ →ₐ[ℝ] Module.End ℝ V)
    (hρ : ρ.comp ofComplex = Algebra.lsmul ℝ ℝ V) : V →ₛₗ[starRingEnd ℂ] V where
  toFun := ρ (𝐁).j
  map_add' := map_add _
  map_smul' z x := by
    have hc (w : ℂ) : ρ (ofComplex w) = Algebra.lsmul ℝ ℝ V w := DFunLike.congr_fun hρ w
    have h := congrArg ρ (j_mul_ofComplex z)
    rw [map_mul, map_mul, hc, hc] at h
    exact DFunLike.congr_fun h x

/-- Evaluation of the operator extracted from the action. -/
@[simp] theorem conjLinearOfAction_apply (ρ : ℍ →ₐ[ℝ] Module.End ℝ V)
    (hρ : ρ.comp ofComplex = Algebra.lsmul ℝ ℝ V) (x : V) :
    conjLinearOfAction ρ hρ x = ρ (𝐁).j x := (rfl)

/-- A conjugate-linear square root of minus identity defines a left Hamilton action. -/
def actionOfConjLinear (J : V →ₛₗ[starRingEnd ℂ] V) (hJ : ∀ x, J (J x) = -x) :
    ℍ →ₐ[ℝ] Module.End ℝ V :=
  QuaternionAlgebra.lift (actionBasis J hJ)

variable (J : V →ₛₗ[starRingEnd ℂ] V) (hJ : ∀ x, J (J x) = -x)

/-- The action extends the original complex scalars. -/
@[simp] theorem actionOfConjLinear_comp_ofComplex :
    (actionOfConjLinear J hJ).comp ofComplex = Algebra.lsmul ℝ ℝ V :=
  Complex.algHom_ext
    (congrArg Basis.i (QuaternionAlgebra.lift.symm_apply_apply (actionBasis J hJ)))

/-- The second generator acts by the given operator. -/
@[simp] theorem actionOfConjLinear_j (x : V) :
    actionOfConjLinear J hJ ⟨0, 0, 1, 0⟩ x = J x := by
  have h : actionOfConjLinear J hJ (𝐁).j =
      (J.restrictScalarsₛₗ (fun r : ℝ ↦ Complex.conj_ofReal r) : Module.End ℝ V) :=
    congrArg Basis.j (QuaternionAlgebra.lift.symm_apply_apply (actionBasis J hJ))
  rw [QuaternionAlgebra.Basis.j_self] at h
  rw [h, LinearMap.restrictScalarsₛₗ_apply]

variable (V) in
/-- Compatible left Hamilton actions correspond to conjugate-linear operators squaring to
minus the identity. No finiteness hypothesis is required. -/
def actionEquivConjLinear :
    {ρ : ℍ →ₐ[ℝ] Module.End ℝ V // ρ.comp ofComplex = Algebra.lsmul ℝ ℝ V} ≃
      {J : V →ₛₗ[starRingEnd ℂ] V // ∀ x, J (J x) = -x} where
  toFun ρ := ⟨conjLinearOfAction ρ.val ρ.property, fun x ↦ by
    have h := congrArg ρ.val (𝐁).j_mul_j
    rw [map_mul, neg_one_smul, map_neg, map_one] at h
    exact DFunLike.congr_fun h x⟩
  invFun A := ⟨actionOfConjLinear A.val A.property, actionOfConjLinear_comp_ofComplex _ _⟩
  left_inv ρ := by
    apply Subtype.ext
    apply Quaternion.hom_ext
    · exact DFunLike.congr_fun
        ((actionOfConjLinear_comp_ofComplex _ _).trans ρ.property.symm) Complex.I
    · exact LinearMap.ext (actionOfConjLinear_j _ _)
  right_inv A := Subtype.ext (LinearMap.ext (actionOfConjLinear_j A.val A.property))

/-- The forward map reads off the action of the second generator. -/
@[simp] theorem actionEquivConjLinear_apply
    (ρ : {ρ : ℍ →ₐ[ℝ] Module.End ℝ V // ρ.comp ofComplex = Algebra.lsmul ℝ ℝ V}) :
    (actionEquivConjLinear V ρ).val = conjLinearOfAction ρ.val ρ.property := (rfl)

/-- The inverse extends the given operator to the quaternion algebra. -/
@[simp] theorem actionEquivConjLinear_symm_apply
    (A : {J : V →ₛₗ[starRingEnd ℂ] V // ∀ x, J (J x) = -x}) :
    ((actionEquivConjLinear V).symm A).val = actionOfConjLinear A.val A.property := (rfl)

end Quaternion
