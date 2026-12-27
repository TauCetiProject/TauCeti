/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import TauCeti.Geometry.Manifold.ContMDiff.Basis
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate

/-!
# Vector-valued Serre derivatives in a finite basis

Apply the scalar Serre derivative in each coordinate of a finite complex basis. On holomorphic
functions the resulting vector is independent of the basis and commutes with constant complex
linear maps, including intertwiners of multiplier representations. The scalar-vector Leibniz rule
adds the weights of the two factors, as in T. Gannon, *The theory of vector-valued modular forms
for the modular group*, arXiv:1310.4458v1, §2.4, equation (15) and the product rule following it.
-/

public noncomputable section

open UpperHalfPlane
open scoped BigOperators Manifold

namespace Module.Basis

variable {ι J V W : Type*} [Fintype ι] [Fintype J]
section Algebraic
variable [AddCommGroup V] [Module ℂ V]

/-- The vector-valued Serre derivative of weight `k`, computed in the finite basis `b`. -/
def serreDerivative (b : Basis ι ℂ V) (k : ℂ) (F : ℍ → V) : ℍ → V :=
  fun z ↦ b.equivFun.symm (fun i ↦ Derivative.serreDerivative k (b.coord i ∘ F) z)

/-- Each coordinate of the vector-valued Serre derivative is the scalar Serre derivative of that
coordinate. -/
@[simp]
theorem repr_serreDerivative (b : Basis ι ℂ V) (k : ℂ)
    (F : ℍ → V) (z : ℍ) (i : ι) :
    b.repr (b.serreDerivative k F z) i = Derivative.serreDerivative k (b.coord i ∘ F) z := by
  rw [serreDerivative, ← Basis.equivFun_apply]
  exact congrFun (b.equivFun.apply_symm_apply _) i

/-- The vector-valued Serre derivative commutes with multiplication by a constant scalar. -/
theorem serreDerivative_const_smul (b : Basis ι ℂ V) (k a : ℂ) (F : ℍ → V) :
    b.serreDerivative k (a • F) = a • b.serreDerivative k F := by
  funext z
  apply b.ext_elem
  intro i
  simp only [repr_serreDerivative, Pi.smul_apply, map_smul, smul_apply]
  have h : b.coord i ∘ (a • F) = a • (b.coord i ∘ F) := by
    funext x
    simp only [Function.comp_apply, Pi.smul_apply, map_smul]
  rw [h]
  simpa only [Pi.smul_apply] using
    congrFun (TauCeti.serreDerivative_smul' k a (b.coord i ∘ F)) z

end Algebraic

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The vector-valued Serre derivative preserves holomorphy. -/
theorem serreDerivative_mdifferentiable (b : Basis ι ℂ V) (k : ℂ) {F : ℍ → V}
    (hF : MDiff F) : MDiff (b.serreDerivative k F) := by
  let := b.finiteDimensional_of_finite
  apply b.equivFunL.symm.toContinuousLinearMap.mdifferentiable.comp
  rw [mdifferentiable_pi_space_iff]
  intro i
  exact Derivative.serreDerivative_mdifferentiable k
    (b.mdifferentiable_coord 𝓘(ℂ, ℂ) hF i)

/-- On holomorphic `F`, the Serre derivative commutes with an arbitrary constant complex linear
functional. -/
theorem serreDerivative_comp_linearFunctional (b : Basis ι ℂ V) (k : ℂ)
    (P : V →ₗ[ℂ] ℂ) {F : ℍ → V} (hF : MDiff F) :
    Derivative.serreDerivative k (P ∘ F) = P ∘ b.serreDerivative k F := by
  have expand (x : V) : P x = ∑ i, P (b i) • b.coord i x := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply] using
      (LinearMap.congr_fun (b.sum_dual_apply_smul_coord P) x).symm
  have h : P ∘ F = ∑ i, P (b i) • (b.coord i ∘ F) := by
    funext z
    simpa only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply] using expand (F z)
  rw [h, TauCeti.serreDerivative_sum
    (fun i _ ↦ (b.mdifferentiable_coord 𝓘(ℂ, ℂ) hF i).const_smul _) k]
  simp only [TauCeti.serreDerivative_smul']
  funext z
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply]
  rw [expand (b.serreDerivative k F z)]
  simp only [Basis.coord_apply, repr_serreDerivative]

/-- On holomorphic `F`, the vector-valued Serre derivative commutes with a constant complex linear
map. In particular, the map can be a noninvertible intertwiner or a projection. -/
theorem serreDerivative_comp_linearMap [AddCommGroup W] [Module ℂ W]
    (b : Basis ι ℂ V) (c : Basis J ℂ W) (k : ℂ) (P : V →ₗ[ℂ] W)
    {F : ℍ → V} (hF : MDiff F) :
    c.serreDerivative k (P ∘ F) = P ∘ b.serreDerivative k F := by
  funext z
  apply c.ext_elem
  intro j
  rw [repr_serreDerivative, ← Basis.coord_apply]
  exact congrFun (b.serreDerivative_comp_linearFunctional k ((c.coord j).comp P) hF) z

/-- A holomorphic vector-valued function has the same Serre derivative in any finite basis. -/
theorem serreDerivative_eq (b : Basis ι ℂ V) (c : Basis J ℂ V)
    (k : ℂ) {F : ℍ → V} (hF : MDiff F) :
    c.serreDerivative k F = b.serreDerivative k F := by
  simpa using b.serreDerivative_comp_linearMap c k LinearMap.id hF

/-- The vector-valued Serre derivative preserves addition of holomorphic functions. -/
theorem serreDerivative_add (b : Basis ι ℂ V) (k : ℂ) {F G : ℍ → V}
    (hF : MDiff F) (hG : MDiff G) :
    b.serreDerivative k (F + G) = b.serreDerivative k F + b.serreDerivative k G := by
  funext z
  apply b.ext_elem
  intro i
  simp only [repr_serreDerivative, Pi.add_apply, map_add, add_apply]
  have h : b.coord i ∘ (F + G) = (b.coord i ∘ F) + (b.coord i ∘ G) := by
    funext x
    simp only [Function.comp_apply, Pi.add_apply, map_add]
  rw [h]
  simpa only [Pi.add_apply] using
    congrFun (Derivative.serreDerivative_add k (b.mdifferentiable_coord 𝓘(ℂ, ℂ) hF i)
      (b.mdifferentiable_coord 𝓘(ℂ, ℂ) hG i)) z

/-- For holomorphic `f` and `F`, the Serre derivative satisfies the scalar-vector product rule
`b.serreDerivative (a + k) (f • F) =
  Derivative.serreDerivative a f • F + f • b.serreDerivative k F`. -/
theorem serreDerivative_smul (b : Basis ι ℂ V) (a k : ℂ)
    {f : ℍ → ℂ} {F : ℍ → V} (hf : MDiff f) (hF : MDiff F) :
    b.serreDerivative (a + k) (f • F) =
      Derivative.serreDerivative a f • F + f • b.serreDerivative k F := by
  funext z
  apply b.ext_elem
  intro i
  simp only [repr_serreDerivative, Pi.add_apply,
    Pi.smul_apply', map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have h : b.coord i ∘ (f • F) = f * (b.coord i ∘ F) := by
    funext x
    simp only [Function.comp_apply, Pi.smul_apply', map_smul, Pi.mul_apply, smul_eq_mul]
  rw [h]
  simpa only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Basis.coord_apply] using
    congrFun (Derivative.serreDerivative_mul a k hf
      (b.mdifferentiable_coord 𝓘(ℂ, ℂ) hF i)) z

end Module.Basis
