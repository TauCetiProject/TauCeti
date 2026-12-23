/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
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

open UpperHalfPlane Derivative
open scoped BigOperators Manifold

namespace TauCeti

variable {ι J V W : Type*} [Fintype ι] [Fintype J]
section Algebraic
variable [AddCommGroup V] [Module ℂ V]

/-- The vector-valued Serre derivative of weight `k`, computed in the finite basis `b`. -/
def serreDerivativeInBasis (b : Module.Basis ι ℂ V) (k : ℂ) (F : ℍ → V) : ℍ → V :=
  fun z ↦ b.equivFun.symm (fun i ↦ serreDerivative k (b.coord i ∘ F) z)

/-- Each coordinate of the vector-valued Serre derivative is the scalar Serre derivative of that
coordinate. -/
@[simp]
theorem coord_serreDerivativeInBasis (b : Module.Basis ι ℂ V) (k : ℂ)
    (F : ℍ → V) (z : ℍ) (i : ι) :
    b.coord i (serreDerivativeInBasis b k F z) = serreDerivative k (b.coord i ∘ F) z := by
  rw [serreDerivativeInBasis, Module.Basis.coord_apply, ← Module.Basis.equivFun_apply]
  exact congrFun (b.equivFun.apply_symm_apply _) i

/-- The vector-valued Serre derivative commutes with multiplication by a constant scalar. -/
theorem serreDerivativeInBasis_const_smul (b : Module.Basis ι ℂ V) (k a : ℂ) (F : ℍ → V) :
    serreDerivativeInBasis b k (a • F) = a • serreDerivativeInBasis b k F := by
  funext z
  apply b.ext_elem
  intro i
  -- Read the extensionality goal using the coordinate linear map.
  change b.coord i _ = b.coord i _
  simp only [coord_serreDerivativeInBasis, Pi.smul_apply, map_smul]
  have h : b.coord i ∘ (a • F) = a • (b.coord i ∘ F) := by
    funext x
    simp only [Function.comp_apply, Pi.smul_apply, map_smul]
  rw [h]
  simpa only [Pi.smul_apply] using
    congrFun (serreDerivative_smul' k a (b.coord i ∘ F)) z

end Algebraic

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

omit [Fintype ι] in
private theorem mdifferentiable_coord [Finite ι] (b : Module.Basis ι ℂ V) {F : ℍ → V}
    (hF : MDiff F) (i : ι) : MDiff (b.coord i ∘ F) := by
  let := b.finiteDimensional_of_finite
  exact ((b.coord i).toContinuousLinearMap.contMDiff (n := 1)).mdifferentiable
    one_ne_zero |>.comp hF

/-- The Serre derivative commutes with an arbitrary constant complex linear functional. -/
theorem serreDerivative_comp_linearFunctional (b : Module.Basis ι ℂ V) (k : ℂ)
    (P : V →ₗ[ℂ] ℂ) {F : ℍ → V} (hF : MDiff F) :
    serreDerivative k (P ∘ F) = P ∘ serreDerivativeInBasis b k F := by
  have expand (x : V) : P x = ∑ i, P (b i) • b.coord i x := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
  have h : P ∘ F = ∑ i, P (b i) • (b.coord i ∘ F) := by
    funext z
    simpa only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply] using expand (F z)
  rw [h, serreDerivative_sum (fun i _ ↦ (mdifferentiable_coord b hF i).const_smul _) k]
  simp only [serreDerivative_smul']
  funext z
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply]
  rw [expand (serreDerivativeInBasis b k F z)]
  simp only [coord_serreDerivativeInBasis]

/-- The vector-valued Serre derivative commutes with a constant complex linear map. In particular
the map can be a noninvertible intertwiner or a projection. -/
theorem serreDerivativeInBasis_comp_linearMap [AddCommGroup W] [Module ℂ W]
    (b : Module.Basis ι ℂ V) (c : Module.Basis J ℂ W) (k : ℂ) (P : V →ₗ[ℂ] W) {F : ℍ → V} (hF : MDiff F) :
    serreDerivativeInBasis c k (P ∘ F) = P ∘ serreDerivativeInBasis b k F := by
  funext z
  apply c.ext_elem
  intro j
  -- Read the extensionality goal using the coordinate linear map.
  change c.coord j _ = c.coord j _
  simp only [coord_serreDerivativeInBasis, Function.comp_apply]
  exact congrFun (serreDerivative_comp_linearFunctional b k ((c.coord j).comp P) hF) z

/-- A holomorphic vector-valued function has the same Serre derivative in any finite basis. -/
theorem serreDerivativeInBasis_eq (b : Module.Basis ι ℂ V) (c : Module.Basis J ℂ V)
    (k : ℂ) {F : ℍ → V} (hF : MDiff F) :
    serreDerivativeInBasis c k F = serreDerivativeInBasis b k F := by
  simpa using serreDerivativeInBasis_comp_linearMap b c k LinearMap.id hF

/-- The vector-valued Serre derivative preserves addition of holomorphic functions. -/
theorem serreDerivativeInBasis_add (b : Module.Basis ι ℂ V) (k : ℂ) {F G : ℍ → V}
    (hF : MDiff F) (hG : MDiff G) :
    serreDerivativeInBasis b k (F + G) =
      serreDerivativeInBasis b k F + serreDerivativeInBasis b k G := by
  funext z
  apply b.ext_elem
  intro i
  -- Read the extensionality goal using the coordinate linear map.
  change b.coord i _ = b.coord i _
  simp only [coord_serreDerivativeInBasis, Pi.add_apply, map_add]
  have h : b.coord i ∘ (F + G) = (b.coord i ∘ F) + (b.coord i ∘ G) := by
    funext x
    simp only [Function.comp_apply, Pi.add_apply, map_add]
  rw [h]
  simpa only [Pi.add_apply] using
    congrFun (serreDerivative_add k (mdifferentiable_coord b hF i)
      (mdifferentiable_coord b hG i)) z

/-- The first-order Serre derivative of a holomorphic scalar times a holomorphic vector has
weight parameter equal to the sum of the two input weights. -/
theorem serreDerivativeInBasis_smul (b : Module.Basis ι ℂ V) (a k : ℂ)
    {f : ℍ → ℂ} {F : ℍ → V} (hf : MDiff f) (hF : MDiff F) :
    serreDerivativeInBasis b (a + k) (f • F) =
      serreDerivative a f • F + f • serreDerivativeInBasis b k F := by
  funext z
  apply b.ext_elem
  intro i
  -- Read the extensionality goal using the coordinate linear map.
  change b.coord i _ = b.coord i _
  simp only [coord_serreDerivativeInBasis, Pi.add_apply,
    Pi.smul_apply', map_add, map_smul, smul_eq_mul]
  have h : b.coord i ∘ (f • F) = f * (b.coord i ∘ F) := by
    funext x
    simp only [Function.comp_apply, Pi.smul_apply', map_smul, Pi.mul_apply, smul_eq_mul]
  rw [h]
  simpa only [Pi.add_apply, Pi.mul_apply, Function.comp_apply] using
    congrFun (serreDerivative_mul a k hf (mdifferentiable_coord b hF i)) z

end TauCeti
