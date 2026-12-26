/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.NumberTheory.ModularForms.Derivative.VectorValued

/-!
# Covariant derivatives in the actual value span

The actual value span of a function is the complex span of its range. This file proves its
universal property. For upper-half-plane functions with finite-dimensional actual value span,
ordinary, normalized and Serre derivatives, including changing-weight chains, remain in that
span; intrinsic derivatives agree with ambient derivatives under inclusion. The operators and
their closed-subspace results live in `TauCeti.NumberTheory.ModularForms.Derivative.VectorValued`.
A representation whose action on each value is a scalar multiple of another value restricts to
the actual span without an ambient spanning assumption. Coordinates in any basis of the actual
span are linearly independent.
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

/-- The actual value span is the complex span of the range. -/
theorem valueSpan_def (F : α → V) : valueSpan F = Submodule.span ℂ (Set.range F) := by
  simp only [valueSpan]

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

section ClosedValueSpan

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The ordinary derivative of an upper-half-plane function lies in its finite-dimensional value
span. -/
theorem deriv_mem_valueSpan (F : ℍ → V) [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) ∈ valueSpan F :=
  (valueSpan F).deriv_mem_of_forall_mem (valueSpan F).isClosed_of_finiteDimensional
    (fun z ↦ mem_valueSpan F (UpperHalfPlane.ofComplex z)) τ

/-- The normalized derivative lies in the finite-dimensional actual value span. -/
theorem vectorNormalizedDerivOfComplex_mem_valueSpan (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    vectorNormalizedDerivOfComplex F τ ∈ valueSpan F :=
  (valueSpan F).vectorNormalizedDerivOfComplex_mem_of_forall_mem F
    (valueSpan F).isClosed_of_finiteDimensional (mem_valueSpan F) τ

/-- The Serre derivative lies in the finite-dimensional actual value span. -/
theorem vectorSerreDerivative_mem_valueSpan (k : ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    vectorSerreDerivative k F τ ∈ valueSpan F :=
  (valueSpan F).vectorSerreDerivative_mem_of_forall_mem k F
    (valueSpan F).isClosed_of_finiteDimensional (mem_valueSpan F) τ

/-- Every changing-weight covariant derivative chain stays in the finite-dimensional actual value
span. -/
theorem vectorSerreDerivativeChain_mem_valueSpan (ks : List ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    vectorSerreDerivativeChain ks F τ ∈ valueSpan F :=
  (valueSpan F).vectorSerreDerivativeChain_mem_of_forall_mem ks F
    (valueSpan F).isClosed_of_finiteDimensional (mem_valueSpan F) τ

/-- Inclusion of the finite-dimensional actual value span commutes with the ordinary derivative.
-/
@[simp]
theorem coe_deriv_toValueSpan (F : ℍ → V) [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((deriv (toValueSpan F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) : valueSpan F) : V) =
      deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
  simpa only [Function.comp_def, coe_toValueSpan] using
    (valueSpan F).coe_deriv (valueSpan F).isClosed_of_finiteDimensional
      (toValueSpan F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)

/-- Inclusion of the finite-dimensional actual value span commutes with the normalized
derivative. -/
@[simp]
theorem coe_vectorNormalizedDerivOfComplex_toValueSpan (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((vectorNormalizedDerivOfComplex (toValueSpan F) τ : valueSpan F) : V) =
      vectorNormalizedDerivOfComplex F τ := by
  simpa only [coe_toValueSpan] using (valueSpan F).coe_vectorNormalizedDerivOfComplex
    (valueSpan F).isClosed_of_finiteDimensional (toValueSpan F) τ

/-- Inclusion of the finite-dimensional actual value span commutes with the Serre derivative. -/
@[simp]
theorem coe_vectorSerreDerivative_toValueSpan (k : ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((vectorSerreDerivative k (toValueSpan F) τ : valueSpan F) : V) =
      vectorSerreDerivative k F τ := by
  simpa only [coe_toValueSpan] using (valueSpan F).coe_vectorSerreDerivative
    (valueSpan F).isClosed_of_finiteDimensional k (toValueSpan F) τ

/-- Inclusion of the finite-dimensional actual value span commutes with a changing-weight
derivative chain. -/
@[simp]
theorem coe_vectorSerreDerivativeChain_toValueSpan (ks : List ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((vectorSerreDerivativeChain ks (toValueSpan F) τ : valueSpan F) : V) =
      vectorSerreDerivativeChain ks F τ := by
  simpa only [coe_toValueSpan] using (valueSpan F).coe_vectorSerreDerivativeChain
    (valueSpan F).isClosed_of_finiteDimensional ks (toValueSpan F) τ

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

/-- The coordinate functions associated with a basis of the actual value span are linearly
independent. -/
theorem linearIndependent_coord_toValueSpan {I : Type*} (F : α → V)
    (b : Module.Basis I ℂ (valueSpan F)) :
    LinearIndependent ℂ (fun i ↦ fun a ↦ b.coord i (toValueSpan F a)) := by
  let restrict := (LinearMap.funLeft ℂ ℂ (toValueSpan F)).comp
    (LinearMap.ltoFun ℂ (valueSpan F) ℂ ℂ)
  have hrestrict : Function.Injective restrict := by
    intro l m h
    apply LinearMap.ext_on (span_range_toValueSpan F)
    rintro _ ⟨a, rfl⟩
    simpa [restrict] using congrFun h a
  exact (Module.Basis.linearIndependent_coord b).map' restrict
    (LinearMap.ker_eq_bot.mpr hrestrict)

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
