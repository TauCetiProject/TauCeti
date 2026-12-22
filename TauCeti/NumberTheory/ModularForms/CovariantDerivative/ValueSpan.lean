/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.RepresentationTheory.Basic

/-!
# Covariant derivatives in the actual value span

The actual value span of a function is the complex span of its range. This file proves its
universal property and shows that derivatives computed intrinsically in a closed subspace agree
with their ambient derivatives under inclusion. For upper-half-plane functions with
finite-dimensional value span, normalized and Serre derivatives, including changing-weight
chains, remain in that span. A representation whose action on each value is a scalar multiple of
another value therefore restricts to the actual span, without an ambient spanning assumption.
Coordinates in any basis of the actual span are linearly independent.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, §2.4, equation (15).

The normalizations below are the vector-valued analogues of
`Derivative.normalizedDerivOfComplex` and `Derivative.serreDerivative` from
`Mathlib.NumberTheory.ModularForms.Derivative`.
-/

public section

open scoped UpperHalfPlane Real Complex Topology
open Function Set Filter TopologicalSpace

namespace TauCeti

noncomputable section

section ValueSpan

variable {α V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- The smallest complex subspace containing every value of `F`. -/
def valueSpan (F : α → V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range F)

/-- Every value of a function belongs to its value span. -/
@[simp]
theorem mem_valueSpan (F : α → V) (a : α) : F a ∈ valueSpan F :=
  Submodule.subset_span (Set.mem_range_self a)

/-- The universal property of the actual value span. -/
theorem valueSpan_le_iff (F : α → V) (U : Submodule ℂ V) :
    valueSpan F ≤ U ↔ ∀ a, F a ∈ U := by
  rw [valueSpan, Submodule.span_le]
  exact Set.forall_mem_range

/-- Regard `F` as a function with values in its actual value span. -/
def toValueSpan (F : α → V) (a : α) : valueSpan F :=
  ⟨F a, mem_valueSpan F a⟩

/-- The intrinsic value coerces to the original function value. -/
@[simp]
theorem coe_toValueSpan (F : α → V) (a : α) : (toValueSpan F a : V) = F a := by
  simp [toValueSpan]

end ValueSpan

section AnalyticOperators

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

/-- A continuous linear functional commutes with the vector-valued normalized derivative at a
point where the ambient function is differentiable. -/
theorem _root_.ContinuousLinearMap.map_vectorNormalizedDerivOfComplex
    (l : V →L[ℂ] ℂ) (F : ℍ → V) (τ : ℍ)
    (hF : DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) :
    l (vectorNormalizedDerivOfComplex F τ) =
      Derivative.normalizedDerivOfComplex (l ∘ F) τ := by
  have hderiv : l (deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) =
      deriv ((l ∘ F) ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
    change l ((fderiv ℂ (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) 1) =
      (fderiv ℂ (l ∘ (F ∘ UpperHalfPlane.ofComplex)) (τ : ℂ)) 1
    rw [l.fderiv_comp_left hF]
    rfl
  rw [vectorNormalizedDerivOfComplex_apply, Derivative.normalizedDerivOfComplex]
  rw [map_smul, hderiv]
  exact smul_eq_mul _ _

/-- A continuous linear functional commutes with the vector-valued Serre derivative at a point
where the ambient function is differentiable. -/
theorem _root_.ContinuousLinearMap.map_vectorSerreDerivative
    (l : V →L[ℂ] ℂ) (k : ℂ) (F : ℍ → V) (τ : ℍ)
    (hF : DifferentiableAt ℂ (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) :
    l (vectorSerreDerivative k F τ) = Derivative.serreDerivative k (l ∘ F) τ := by
  rw [vectorSerreDerivative_apply, map_sub,
    ContinuousLinearMap.map_vectorNormalizedDerivOfComplex l F τ hF]
  simp [Derivative.serreDerivative, Function.comp_def, map_smul]

end AnalyticOperators

section ClosedSubspaceDerivative

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of a function whose range lies in a closed subspace remains in that subspace. -/
theorem deriv_mem_of_forall_mem (U : Submodule 𝕜 F) (hU : IsClosed (U : Set F))
    {f : 𝕜 → F} (hf : ∀ x, f x ∈ U) (x : 𝕜) : deriv f x ∈ U := by
  refine (closure_minimal ?_ hU)
    (range_deriv_subset_closure_span_image f dense_univ (Set.mem_range_self x))
  exact Submodule.span_le.mpr fun y ⟨z, _, hz⟩ ↦ hz ▸ hf z

/-- A derivative computed in a closed subspace has the ambient derivative as its value. -/
private theorem hasDerivAt_submodule (U : Submodule 𝕜 F) (hU : IsClosed (U : Set F))
    (g : 𝕜 → U) (x : 𝕜)
    (hg : DifferentiableAt 𝕜 (fun z ↦ (g z : F)) x) :
    HasDerivAt g
      ⟨deriv (fun z ↦ (g z : F)) x,
        deriv_mem_of_forall_mem U hU (fun z ↦ (g z).property) x⟩ x := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_subtype_rng]
  refine hg.hasDerivAt.tendsto_slope.congr' ?_
  filter_upwards with y
  simp [slope_def_module]

/-- Inclusion of a closed subspace commutes with the derivative. -/
theorem coe_deriv_submodule (U : Submodule 𝕜 F) (hU : IsClosed (U : Set F))
    (g : 𝕜 → U) (x : 𝕜) :
    ((deriv g x : U) : F) = deriv (fun z ↦ (g z : F)) x := by
  by_cases hg : DifferentiableAt 𝕜 (fun z ↦ (g z : F)) x
  · exact congrArg Subtype.val (hasDerivAt_submodule U hU g x hg).deriv
  · have hg' : ¬DifferentiableAt 𝕜 g x := by
      intro h
      apply hg
      simpa [Function.comp_def] using U.subtypeL.comp_differentiableAt h
    simp [deriv_zero_of_not_differentiableAt hg,
      deriv_zero_of_not_differentiableAt hg']

end ClosedSubspaceDerivative

section ClosedValueSpan

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The ordinary derivative of an upper-half-plane function lies in its finite-dimensional value
span. -/
theorem deriv_mem_valueSpan (F : ℍ → V) [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) ∈ valueSpan F :=
  deriv_mem_of_forall_mem (valueSpan F) (valueSpan F).isClosed_of_finiteDimensional
    (fun z ↦ mem_valueSpan F (UpperHalfPlane.ofComplex z)) τ

/-- The vector-valued normalized derivative stays in every closed subspace containing the range. -/
theorem vectorNormalizedDerivOfComplex_mem_of_forall_mem (U : Submodule ℂ V) (F : ℍ → V)
    (hU : IsClosed (U : Set V)) (hF : ∀ τ, F τ ∈ U) (τ : ℍ) :
    vectorNormalizedDerivOfComplex F τ ∈ U :=
  U.smul_mem _ (deriv_mem_of_forall_mem U hU
    (fun z ↦ hF (UpperHalfPlane.ofComplex z)) τ)

/-- The vector-valued Serre derivative stays in every closed subspace containing the range. -/
theorem vectorSerreDerivative_mem_of_forall_mem (U : Submodule ℂ V) (k : ℂ) (F : ℍ → V)
    (hU : IsClosed (U : Set V)) (hF : ∀ τ, F τ ∈ U) (τ : ℍ) :
    vectorSerreDerivative k F τ ∈ U :=
  U.sub_mem (vectorNormalizedDerivOfComplex_mem_of_forall_mem U F hU hF τ)
    (U.smul_mem _ (hF τ))

/-- The normalized derivative lies in the finite-dimensional actual value span. -/
theorem vectorNormalizedDerivOfComplex_mem_valueSpan (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    vectorNormalizedDerivOfComplex F τ ∈ valueSpan F :=
  vectorNormalizedDerivOfComplex_mem_of_forall_mem (valueSpan F) F
    (valueSpan F).isClosed_of_finiteDimensional (mem_valueSpan F) τ

/-- The Serre derivative lies in the finite-dimensional actual value span. -/
theorem vectorSerreDerivative_mem_valueSpan (k : ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    vectorSerreDerivative k F τ ∈ valueSpan F :=
  vectorSerreDerivative_mem_of_forall_mem (valueSpan F) k F
    (valueSpan F).isClosed_of_finiteDimensional (mem_valueSpan F) τ

/-- Iterated vector-valued Serre derivatives, allowing the weight to change at every step. -/
def vectorSerreDerivativeChain : List ℂ → (ℍ → V) → (ℍ → V)
  | [], F => F
  | k :: ks, F => vectorSerreDerivativeChain ks (vectorSerreDerivative k F)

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

/-- A changing-weight covariant derivative chain stays in every closed subspace containing the
values of its initial function. -/
theorem vectorSerreDerivativeChain_mem_of_forall_mem (U : Submodule ℂ V) (ks : List ℂ)
    (F : ℍ → V) (hU : IsClosed (U : Set V)) (hF : ∀ τ, F τ ∈ U) (τ : ℍ) :
    vectorSerreDerivativeChain ks F τ ∈ U := by
  induction ks generalizing F with
  | nil => exact hF τ
  | cons k _ ih =>
      exact ih (vectorSerreDerivative k F)
        (vectorSerreDerivative_mem_of_forall_mem U k F hU hF)

/-- Every changing-weight covariant derivative chain stays in the finite-dimensional actual value
span. -/
theorem vectorSerreDerivativeChain_mem_valueSpan (ks : List ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    vectorSerreDerivativeChain ks F τ ∈ valueSpan F :=
  vectorSerreDerivativeChain_mem_of_forall_mem (valueSpan F) ks F
    (valueSpan F).isClosed_of_finiteDimensional (mem_valueSpan F) τ

/-- Inclusion of a closed subspace commutes with the vector-valued normalized derivative. -/
theorem coe_vectorNormalizedDerivOfComplex_submodule (U : Submodule ℂ V)
    (hU : IsClosed (U : Set V)) (G : ℍ → U) (τ : ℍ) :
    ((vectorNormalizedDerivOfComplex G τ : U) : V) =
      vectorNormalizedDerivOfComplex (fun z ↦ (G z : V)) τ := by
  simp only [vectorNormalizedDerivOfComplex, Submodule.coe_smul_of_tower]
  change _ = _ • deriv (fun z ↦ (G (UpperHalfPlane.ofComplex z) : V)) (τ : ℂ)
  rw [coe_deriv_submodule U hU (G ∘ UpperHalfPlane.ofComplex) (τ : ℂ)]
  rfl

/-- Inclusion of a closed subspace commutes with the vector-valued Serre derivative. -/
theorem coe_vectorSerreDerivative_submodule (U : Submodule ℂ V)
    (hU : IsClosed (U : Set V)) (k : ℂ) (G : ℍ → U) (τ : ℍ) :
    ((vectorSerreDerivative k G τ : U) : V) =
      vectorSerreDerivative k (fun z ↦ (G z : V)) τ := by
  simp only [vectorSerreDerivative, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    coe_vectorNormalizedDerivOfComplex_submodule U hU G τ]

/-- Inclusion of a closed subspace commutes with every changing-weight Serre derivative chain. -/
theorem coe_vectorSerreDerivativeChain_submodule (U : Submodule ℂ V)
    (hU : IsClosed (U : Set V)) (ks : List ℂ) (G : ℍ → U) (τ : ℍ) :
    ((vectorSerreDerivativeChain ks G τ : U) : V) =
      vectorSerreDerivativeChain ks (fun z ↦ (G z : V)) τ := by
  induction ks generalizing G with
  | nil => rfl
  | cons k ks ih =>
      rw [vectorSerreDerivativeChain_cons, vectorSerreDerivativeChain_cons,
        ih (vectorSerreDerivative k G)]
      exact congrArg (fun H : ℍ → V ↦ vectorSerreDerivativeChain ks H τ) <| funext fun z ↦
        coe_vectorSerreDerivative_submodule U hU k G z

/-- Inclusion of the actual value span commutes with the ordinary derivative. -/
@[simp]
theorem coe_deriv_toValueSpan (F : ℍ → V) [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((deriv (toValueSpan F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) : valueSpan F) : V) =
      deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
  change _ = deriv (fun z ↦ F (UpperHalfPlane.ofComplex z)) (τ : ℂ)
  simpa only [Function.comp_apply, coe_toValueSpan] using coe_deriv_submodule (valueSpan F)
    (valueSpan F).isClosed_of_finiteDimensional
    (toValueSpan F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)

/-- Inclusion of the actual value span commutes with the normalized derivative. -/
@[simp]
theorem coe_vectorNormalizedDerivOfComplex_toValueSpan (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((vectorNormalizedDerivOfComplex (toValueSpan F) τ : valueSpan F) : V) =
      vectorNormalizedDerivOfComplex F τ := by
  simpa only [coe_toValueSpan] using coe_vectorNormalizedDerivOfComplex_submodule
    (valueSpan F) (valueSpan F).isClosed_of_finiteDimensional (toValueSpan F) τ

/-- Inclusion of the actual value span commutes with the Serre derivative. -/
@[simp]
theorem coe_vectorSerreDerivative_toValueSpan (k : ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((vectorSerreDerivative k (toValueSpan F) τ : valueSpan F) : V) =
      vectorSerreDerivative k F τ := by
  simpa only [coe_toValueSpan] using coe_vectorSerreDerivative_submodule
    (valueSpan F) (valueSpan F).isClosed_of_finiteDimensional k (toValueSpan F) τ

/-- Inclusion of the actual value span commutes with a changing-weight derivative chain. -/
@[simp]
theorem coe_vectorSerreDerivativeChain_toValueSpan (ks : List ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((vectorSerreDerivativeChain ks (toValueSpan F) τ : valueSpan F) : V) =
      vectorSerreDerivativeChain ks F τ := by
  simpa only [coe_toValueSpan] using coe_vectorSerreDerivativeChain_submodule
    (valueSpan F) (valueSpan F).isClosed_of_finiteDimensional ks (toValueSpan F) τ

end ClosedValueSpan

section Coordinates

variable {α V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- The intrinsic values span the entire actual value-span space. -/
@[simp]
theorem span_range_toValueSpan (F : α → V) :
    Submodule.span ℂ (Set.range (toValueSpan F)) = ⊤ := by
  refine (Submodule.span_range_subtype_eq_top_iff (valueSpan F)
    (s := fun a ↦ (toValueSpan F a : V)) (fun a ↦ (toValueSpan F a).property)).2 ?_
  simp only [coe_toValueSpan, valueSpan]

/-- Pull a linear functional on the actual value span back along `F`. -/
def pullbackFunctional (F : α → V) :
    (valueSpan F →ₗ[ℂ] ℂ) →ₗ[ℂ] (α → ℂ) where
  toFun l a := l (toValueSpan F a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pullback evaluates a functional at the intrinsic function value. -/
@[simp]
theorem pullbackFunctional_apply (F : α → V) (l : valueSpan F →ₗ[ℂ] ℂ) (a : α) :
    pullbackFunctional F l a = l (toValueSpan F a) := by
  simp [pullbackFunctional]

/-- Pullback along a spanning function is injective on linear functionals. -/
theorem pullbackFunctional_injective (F : α → V) :
    Function.Injective (pullbackFunctional F) := by
  intro l m hlm
  apply LinearMap.ext_on (span_range_toValueSpan F)
  rintro _ ⟨a, rfl⟩
  exact congrFun hlm a

/-- In every basis of the actual value span, the resulting coordinate functions are linearly
independent. -/
theorem linearIndependent_coordinateFunctions {I : Type*} (F : α → V)
    (b : Module.Basis I ℂ (valueSpan F)) :
    LinearIndependent ℂ (fun i ↦ fun a ↦ b.coord i (toValueSpan F a)) := by
  have hfun : (fun i ↦ fun a ↦ b.coord i (toValueSpan F a)) =
      (pullbackFunctional F : (valueSpan F →ₗ[ℂ] ℂ) → (α → ℂ)) ∘ b.coord := by
    funext i a
    exact (pullbackFunctional_apply F (b.coord i) a).symm
  rw [hfun]
  exact (Module.Basis.linearIndependent_coord b).map' (pullbackFunctional F)
    (LinearMap.ker_eq_bot.mpr (pullbackFunctional_injective F))

/-- The actual value span is trivial exactly when the function is identically zero. -/
theorem valueSpan_eq_bot_iff (F : α → V) :
    valueSpan F = ⊥ ↔ ∀ a, F a = 0 := by
  exact Submodule.span_eq_bot.trans Set.forall_mem_range

/-- The value span of a constant function is the span of its value. -/
@[simp]
theorem valueSpan_const [Nonempty α] (v : V) :
    valueSpan (fun _ : α ↦ v) = Submodule.span ℂ {v} := by
  simp [valueSpan, Set.range_const]

end Coordinates

section Automorphy

variable {α V G : Type*} [AddCommMonoid V] [Module ℂ V]
  [Monoid G] [MulAction G α]

/-- A representation preserves the actual value span when each transformed value is a scalar
multiple of another value of the function. This includes inverse forms of the usual weight-`k`
automorphy law and does not assume that `F` spans the ambient space. -/
theorem valueSpan_le_comap_of_scalar_automorphy (F : α → V) (rho : Representation ℂ G V)
    (hF : ∀ g a, ∃ c : ℂ, rho g (F a) = c • F (g • a)) (g : G) :
    valueSpan F ≤ (valueSpan F).comap (rho g) := by
  rw [valueSpan_le_iff]
  intro a
  rw [Submodule.mem_comap]
  obtain ⟨c, hc⟩ := hF g a
  rw [hc]
  exact (valueSpan F).smul_mem c (mem_valueSpan F (g • a))

/-- Restrict a representation to the actual, possibly proper, value span. -/
def valueSpanRepresentation (F : α → V) (rho : Representation ℂ G V)
    (hF : ∀ g a, ∃ c : ℂ, rho g (F a) = c • F (g • a)) :
    Representation ℂ G (valueSpan F) :=
  rho.subrepresentation (valueSpan F) (valueSpan_le_comap_of_scalar_automorphy F rho hF)

/-- The restricted representation agrees with the ambient action under inclusion. -/
@[simp]
theorem valueSpanRepresentation_apply (F : α → V) (rho : Representation ℂ G V)
    (hF : ∀ g a, ∃ c : ℂ, rho g (F a) = c • F (g • a))
    (g : G) (x : valueSpan F) :
    (valueSpanRepresentation F rho hF g x : V) = rho g x := by
  simp [valueSpanRepresentation]

end Automorphy

end

end TauCeti
