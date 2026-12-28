/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.ComplexSubfield
public import Mathlib.Algebra.QuaternionBasis
public import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower

/-!
# Left Hamilton actions on complex vector spaces

A left Hamilton action extending the given complex scalars is determined by the action of
the second generator. This operator is conjugate-linear and squares to minus the identity.
Conversely these two properties suffice, by the universal property of the quaternion algebra.
-/

public noncomputable section

open Quaternion

namespace TauCeti.Quaternion

open QuaternionAlgebra (Basis)
open scoped ComplexConjugate

local notation "𝐁" => (Basis.self ℝ : Basis ℍ (-1 : ℝ) 0 (-1))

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

/-- The conjugate-linear operator on `V` given by the second generator of a Hamilton action
`ρ` whose restriction to complex scalars is the given scalar multiplication. -/
def conjLinearOfAction (ρ : ℍ →ₐ[ℝ] Module.End ℝ V)
    (hρ : ρ.comp ofComplex = Algebra.lsmul ℝ ℝ V) : V →ₛₗ[starRingEnd ℂ] V where
  toFun := ρ (𝐁).j
  map_add' := map_add _
  map_smul' z x := by
    have hc (w : ℂ) : ρ (ofComplex w) = Algebra.lsmul ℝ ℝ V w := DFunLike.congr_fun hρ w
    have hj : (𝐁).j * ofComplex z = ofComplex (conj z) * (𝐁).j := by
      rw [Basis.j_self, ← coe_jUnit]
      exact ((Units.eq_mul_inv_iff_mul_eq _).mp (ofComplex_conjAe z)).symm
    have h := congrArg ρ hj
    rw [map_mul, map_mul, hc, hc] at h
    exact DFunLike.congr_fun h x

/-- Evaluation of the operator extracted from the action. -/
theorem conjLinearOfAction_apply (ρ : ℍ →ₐ[ℝ] Module.End ℝ V)
    (hρ : ρ.comp ofComplex = Algebra.lsmul ℝ ℝ V) (x : V) :
    conjLinearOfAction ρ hρ x = ρ ⟨0, 0, 1, 0⟩ x := by
  rw [← Basis.j_self (R := ℝ)]
  rfl

/-- The operator extracted from a Hamilton action squares to minus the identity. -/
@[simp] theorem conjLinearOfAction_conjLinearOfAction (ρ : ℍ →ₐ[ℝ] Module.End ℝ V)
    (hρ : ρ.comp ofComplex = Algebra.lsmul ℝ ℝ V) (x : V) :
    conjLinearOfAction ρ hρ (conjLinearOfAction ρ hρ x) = -x := by
  have h := congrArg ρ (𝐁).j_mul_j
  rw [map_mul, neg_one_smul, map_neg, map_one, Basis.j_self] at h
  rw [conjLinearOfAction_apply, conjLinearOfAction_apply]
  exact DFunLike.congr_fun h x

/-- The left Hamilton action extending complex scalar multiplication in which the second
generator acts by the conjugate-linear operator `J`. -/
def actionOfConjLinear (J : V →ₛₗ[starRingEnd ℂ] V) (hJ : ∀ x, J (J x) = -x) :
    ℍ →ₐ[ℝ] Module.End ℝ V :=
  QuaternionAlgebra.lift (actionBasis J hJ)

variable (J : V →ₛₗ[starRingEnd ℂ] V) (hJ : ∀ x, J (J x) = -x)

private theorem actionOfConjLinear_i :
    actionOfConjLinear J hJ ⟨0, 1, 0, 0⟩ = Algebra.lsmul ℝ ℝ V Complex.I := by
  simp [actionOfConjLinear, QuaternionAlgebra.lift_apply, Basis.liftHom_apply,
    Basis.lift, actionBasis]

private theorem actionOfConjLinear_j_end :
    actionOfConjLinear J hJ ⟨0, 0, 1, 0⟩ =
      (J.restrictScalarsₛₗ (fun r : ℝ ↦ Complex.conj_ofReal r) : Module.End ℝ V) := by
  simp [actionOfConjLinear, QuaternionAlgebra.lift_apply, Basis.liftHom_apply,
    Basis.lift, actionBasis]

/-- The action extends the original complex scalars. -/
@[simp] theorem actionOfConjLinear_comp_ofComplex :
    (actionOfConjLinear J hJ).comp ofComplex = Algebra.lsmul ℝ ℝ V := by
  apply Complex.algHom_ext
  rw [AlgHom.comp_apply, ofComplex_I, actionOfConjLinear_i]

/-- A complex scalar acts by the supplied complex module structure. -/
@[simp] theorem actionOfConjLinear_coeComplex (z : ℂ) (x : V) :
    actionOfConjLinear J hJ (z : ℍ) x = z • x := by
  have h := DFunLike.congr_fun (actionOfConjLinear_comp_ofComplex J hJ) z
  rw [AlgHom.comp_apply, coe_ofComplex] at h
  rw [h, Algebra.lsmul_apply]

/-- The second generator acts by the given operator. -/
@[simp] theorem actionOfConjLinear_j (x : V) :
    actionOfConjLinear J hJ ⟨0, 0, 1, 0⟩ x = J x := by
  rw [actionOfConjLinear_j_end, LinearMap.restrictScalarsₛₗ_apply]

/-- Evaluate the action using the two complex coefficients on the left of the generators. -/
theorem actionOfConjLinear_apply (q : ℍ) (x : V) :
    actionOfConjLinear J hJ q x = (⟨q.re, q.imI⟩ : ℂ) • x + (⟨q.imJ, q.imK⟩ : ℂ) • J x := by
  have h : q = ((⟨q.re, q.imI⟩ : ℂ) : ℍ) +
      ((⟨q.imJ, q.imK⟩ : ℂ) : ℍ) * ⟨0, 0, 1, 0⟩ := by
    ext <;> simp
  conv => lhs; rw [h]
  rw [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp,
    actionOfConjLinear_coeComplex, actionOfConjLinear_coeComplex, actionOfConjLinear_j]

variable (V) in
/-- Compatible left Hamilton actions correspond to conjugate-linear operators squaring to
minus the identity. No finiteness hypothesis is required. -/
def actionEquivConjLinear :
    {ρ : ℍ →ₐ[ℝ] Module.End ℝ V // ρ.comp ofComplex = Algebra.lsmul ℝ ℝ V} ≃
      {J : V →ₛₗ[starRingEnd ℂ] V // ∀ x, J (J x) = -x} where
  toFun ρ := ⟨conjLinearOfAction ρ.val ρ.property,
    conjLinearOfAction_conjLinearOfAction ρ.val ρ.property⟩
  invFun A := ⟨actionOfConjLinear A.val A.property, actionOfConjLinear_comp_ofComplex _ _⟩
  left_inv ρ := by
    apply Subtype.ext
    apply _root_.Quaternion.hom_ext
    · have h := DFunLike.congr_fun
        ((actionOfConjLinear_comp_ofComplex (conjLinearOfAction ρ.val ρ.property)
          (conjLinearOfAction_conjLinearOfAction ρ.val ρ.property)).trans ρ.property.symm) Complex.I
      rw [AlgHom.comp_apply, AlgHom.comp_apply, ofComplex_I] at h
      rw [Basis.i_self]
      exact h
    · rw [Basis.j_self]
      apply LinearMap.ext
      intro x
      rw [actionOfConjLinear_j, conjLinearOfAction_apply]
  right_inv A := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rw [conjLinearOfAction_apply, actionOfConjLinear_j]

/-- The forward map reads off the action of the second generator. -/
@[simp] theorem actionEquivConjLinear_apply
    (ρ : {ρ : ℍ →ₐ[ℝ] Module.End ℝ V // ρ.comp ofComplex = Algebra.lsmul ℝ ℝ V}) :
    (actionEquivConjLinear V ρ).val = conjLinearOfAction ρ.val ρ.property := (rfl)

/-- The inverse extends the given operator to the quaternion algebra. -/
@[simp] theorem actionEquivConjLinear_symm_apply
    (A : {J : V →ₛₗ[starRingEnd ℂ] V // ∀ x, J (J x) = -x}) :
    ((actionEquivConjLinear V).symm A).val = actionOfConjLinear A.val A.property := (rfl)

end TauCeti.Quaternion
