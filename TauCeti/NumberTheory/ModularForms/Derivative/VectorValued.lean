/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.Analysis.Calculus.Deriv.Submodule
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Vector-valued normalized and Serre derivatives

This file defines vector-valued analogues of Mathlib's
`Derivative.normalizedDerivOfComplex` and `Derivative.serreDerivative`, proves compatibility
with scalar specialization and continuous linear maps, and defines changing-weight chains.
Chains with weights k, k + 2, … agree with `serreIter`. The operators preserve closed
subspaces, and inclusion commutes with the operators and their chains.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, §2.4, equation (15), for the derivative normalization.
-/

public section

open scoped UpperHalfPlane Real Complex Topology
open Function Set Filter TopologicalSpace

namespace TauCeti

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The vector-valued analogue of `Derivative.normalizedDerivOfComplex`. -/
def vectorNormalizedDerivOfComplex (F : ℍ → V) (τ : ℍ) : V :=
  (2 * π * Complex.I)⁻¹ • deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)

/-- The defining formula for the vector-valued normalized derivative. -/
theorem vectorNormalizedDerivOfComplex_apply (F : ℍ → V) (τ : ℍ) :
    vectorNormalizedDerivOfComplex F τ =
      (2 * π * Complex.I)⁻¹ • deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
  simp [vectorNormalizedDerivOfComplex]

/-- The vector-valued analogue of `Derivative.serreDerivative`. -/
def vectorSerreDerivative (k : ℂ) (F : ℍ → V) (τ : ℍ) : V :=
  vectorNormalizedDerivOfComplex F τ - (k * 12⁻¹ * EisensteinSeries.E2 τ) • F τ

/-- The defining formula for the vector-valued Serre derivative. -/
theorem vectorSerreDerivative_apply (k : ℂ) (F : ℍ → V) (τ : ℍ) :
    vectorSerreDerivative k F τ =
      vectorNormalizedDerivOfComplex F τ -
        (k * 12⁻¹ * EisensteinSeries.E2 τ) • F τ := by
  simp [vectorSerreDerivative]

/-- The scalar specialization of the vector-valued normalized derivative is Mathlib's native
normalized derivative. -/
theorem vectorNormalizedDerivOfComplex_eq_normalizedDerivOfComplex (F : ℍ → ℂ) :
    vectorNormalizedDerivOfComplex F = Derivative.normalizedDerivOfComplex F := by
  funext τ
  simp [vectorNormalizedDerivOfComplex, Derivative.normalizedDerivOfComplex, smul_eq_mul]

/-- The scalar specialization of the vector-valued Serre derivative is Mathlib's native Serre
derivative. -/
theorem vectorSerreDerivative_eq_serreDerivative (k : ℂ) (F : ℍ → ℂ) :
    vectorSerreDerivative k F = Derivative.serreDerivative k F := by
  funext τ
  simp [vectorSerreDerivative, vectorNormalizedDerivOfComplex,
    Derivative.serreDerivative, Derivative.normalizedDerivOfComplex, smul_eq_mul]

/-- A continuous linear map commutes with the vector-valued normalized derivative at a
point where the ambient function is differentiable. -/
theorem _root_.ContinuousLinearMap.map_vectorNormalizedDerivOfComplex
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (l : V →L[ℂ] W) (F : ℍ → V) (τ : ℍ)
    (hF : DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) :
    l (vectorNormalizedDerivOfComplex F τ) =
      vectorNormalizedDerivOfComplex (l ∘ F) τ := by
  have hderiv : l (deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) =
      deriv ((l ∘ F) ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
    simpa only [Function.comp_def] using
      (l.hasFDerivAt.comp_hasDerivAt (τ : ℂ) hF.hasDerivAt).deriv.symm
  simp only [vectorNormalizedDerivOfComplex_apply, map_smul, hderiv]

/-- A continuous linear map commutes with the vector-valued Serre derivative at a point
where the ambient function is differentiable. -/
theorem _root_.ContinuousLinearMap.map_vectorSerreDerivative
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (l : V →L[ℂ] W) (k : ℂ) (F : ℍ → V) (τ : ℍ)
    (hF : DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) :
    l (vectorSerreDerivative k F τ) = vectorSerreDerivative k (l ∘ F) τ := by
  simp only [vectorSerreDerivative_apply, map_sub, map_smul,
    l.map_vectorNormalizedDerivOfComplex F τ hF, Function.comp_apply]

/-- The vector-valued normalized derivative stays in every closed subspace containing the range. -/
theorem _root_.Submodule.vectorNormalizedDerivOfComplex_mem_of_forall_mem (U : Submodule ℂ V)
    (F : ℍ → V) (hU : IsClosed (U : Set V)) (hF : ∀ τ, F τ ∈ U) (τ : ℍ) :
    vectorNormalizedDerivOfComplex F τ ∈ U :=
  U.smul_mem _ (U.deriv_mem_of_forall_mem hU
    (fun z ↦ hF (UpperHalfPlane.ofComplex z)) τ)

/-- The vector-valued Serre derivative stays in every closed subspace containing the range. -/
theorem _root_.Submodule.vectorSerreDerivative_mem_of_forall_mem (U : Submodule ℂ V)
    (k : ℂ) (F : ℍ → V) (hU : IsClosed (U : Set V)) (hF : ∀ τ, F τ ∈ U) (τ : ℍ) :
    vectorSerreDerivative k F τ ∈ U :=
  U.sub_mem (U.vectorNormalizedDerivOfComplex_mem_of_forall_mem F hU hF τ)
    (U.smul_mem _ (hF τ))

/-- Iterated vector-valued Serre derivatives, allowing the weight to change at every step. -/
def vectorSerreDerivativeChain (ks : List ℂ) (F : ℍ → V) : ℍ → V :=
  ks.foldl (fun G k ↦ vectorSerreDerivative k G) F

/-- The empty Serre derivative chain is the initial function. -/
@[simp]
theorem vectorSerreDerivativeChain_nil (F : ℍ → V) :
    vectorSerreDerivativeChain [] F = F := by
  simp [vectorSerreDerivativeChain]

/-- A nonempty Serre derivative chain first applies its head weight. -/
@[simp]
theorem vectorSerreDerivativeChain_cons (k : ℂ) (ks : List ℂ) (F : ℍ → V) :
    vectorSerreDerivativeChain (k :: ks) F =
      vectorSerreDerivativeChain ks (vectorSerreDerivative k F) := by
  simp [vectorSerreDerivativeChain]

/-- A concatenated chain first applies the derivatives in the initial list of weights. -/
theorem vectorSerreDerivativeChain_append (ks ls : List ℂ) (F : ℍ → V) :
    vectorSerreDerivativeChain (ks ++ ls) F =
      vectorSerreDerivativeChain ls (vectorSerreDerivativeChain ks F) := by
  simp only [vectorSerreDerivativeChain, List.foldl_append]

/-- The scalar chain whose weights increase by two agrees with the Serre derivative iterate. -/
theorem vectorSerreDerivativeChain_eq_serreIter (k : ℤ) (j : ℕ) (F : ℍ → ℂ) :
    vectorSerreDerivativeChain ((List.range j).map fun i : ℕ ↦ ((k + 2 * (i : ℤ) : ℤ) : ℂ)) F =
      serreIter k j F := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      vectorSerreDerivativeChain_append, vectorSerreDerivativeChain_cons,
      vectorSerreDerivativeChain_nil, ih, vectorSerreDerivative_eq_serreDerivative, serreIter_succ]
    push_cast
    rfl

/-- A changing-weight covariant derivative chain stays in every closed subspace containing the
values of its initial function. -/
theorem _root_.Submodule.vectorSerreDerivativeChain_mem_of_forall_mem (U : Submodule ℂ V)
    (ks : List ℂ) (F : ℍ → V) (hU : IsClosed (U : Set V)) (hF : ∀ τ, F τ ∈ U) (τ : ℍ) :
    vectorSerreDerivativeChain ks F τ ∈ U := by
  induction ks generalizing F with
  | nil => exact hF τ
  | cons k _ ih =>
      exact ih (vectorSerreDerivative k F)
        (U.vectorSerreDerivative_mem_of_forall_mem k F hU hF)

/-- Inclusion of a closed subspace commutes with the vector-valued normalized derivative. -/
theorem _root_.Submodule.coe_vectorNormalizedDerivOfComplex (U : Submodule ℂ V)
    (hU : IsClosed (U : Set V)) (G : ℍ → U) (τ : ℍ) :
    ((vectorNormalizedDerivOfComplex G τ : U) : V) =
      vectorNormalizedDerivOfComplex (fun z ↦ (G z : V)) τ := by
  simp only [vectorNormalizedDerivOfComplex, Submodule.coe_smul_of_tower,
    U.coe_deriv hU, Function.comp_def]

/-- Inclusion of a closed subspace commutes with the vector-valued Serre derivative. -/
theorem _root_.Submodule.coe_vectorSerreDerivative (U : Submodule ℂ V)
    (hU : IsClosed (U : Set V)) (k : ℂ) (G : ℍ → U) (τ : ℍ) :
    ((vectorSerreDerivative k G τ : U) : V) =
      vectorSerreDerivative k (fun z ↦ (G z : V)) τ := by
  simp only [vectorSerreDerivative, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    U.coe_vectorNormalizedDerivOfComplex hU G τ]

/-- Inclusion of a closed subspace commutes with every changing-weight Serre derivative chain. -/
theorem _root_.Submodule.coe_vectorSerreDerivativeChain (U : Submodule ℂ V)
    (hU : IsClosed (U : Set V)) (ks : List ℂ) (G : ℍ → U) (τ : ℍ) :
    ((vectorSerreDerivativeChain ks G τ : U) : V) =
      vectorSerreDerivativeChain ks (fun z ↦ (G z : V)) τ := by
  induction ks generalizing G with
  | nil => rfl
  | cons k ks ih =>
      rw [vectorSerreDerivativeChain_cons, vectorSerreDerivativeChain_cons,
        ih (vectorSerreDerivative k G)]
      exact congrArg (fun H : ℍ → V ↦ vectorSerreDerivativeChain ks H τ) <| funext fun z ↦
        U.coe_vectorSerreDerivative hU k G z

end

end TauCeti
