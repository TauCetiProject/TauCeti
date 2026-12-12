/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

/-!
# Covariant derivatives in the actual value span

For a vector-valued function on the upper half-plane, its actual value span is the
complex span of its range.  This file proves that derivatives stay in that span,
constructs the intrinsic derivative, and proves that the coordinates in any basis
of the actual span are linearly independent.
-/

open scoped UpperHalfPlane Real Complex Topology
open Function Set Filter TopologicalSpace

namespace ModularForm

noncomputable section

section ValueSpan

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- The smallest complex subspace containing every value of `F`. -/
def valueSpan (F : ℍ → V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range F)

theorem mem_valueSpan (F : ℍ → V) (τ : ℍ) : F τ ∈ valueSpan F :=
  Submodule.subset_span (Set.mem_range_self τ)

/-- Regard `F` as a function with values in its actual value span. -/
def toValueSpan (F : ℍ → V) (τ : ℍ) : valueSpan F :=
  ⟨F τ, mem_valueSpan F τ⟩

@[simp]
theorem coe_toValueSpan (F : ℍ → V) (τ : ℍ) : (toValueSpan F τ : V) = F τ := rfl

end ValueSpan

section AnalyticOperators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The vector-valued normalized complex derivative. -/
def normalizedDeriv (F : ℍ → V) (τ : ℍ) : V :=
  (2 * π * Complex.I)⁻¹ • deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ)

/-- The vector-valued Serre derivative. -/
def serreDerivativeV (k : ℂ) (F : ℍ → V) (τ : ℍ) : V :=
  normalizedDeriv F τ - (k * 12⁻¹ * EisensteinSeries.E2 τ) • F τ

end AnalyticOperators

section ClosedValueSpan

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A derivative of an actual upper-half-plane function belongs to every closed
subspace containing all its values. -/
theorem deriv_mem_of_forall_mem (U : Submodule ℂ V) (G : ℍ → V)
    (hU : IsClosed (U : Set V)) (hG : ∀ τ, G τ ∈ U) (τ : ℍ) :
    deriv (G ∘ UpperHalfPlane.ofComplex) (τ : ℂ) ∈ U := by
  let s : Set ℂ := UpperHalfPlane.upperHalfPlaneSet
  have hs : s ⊆ closure (s ∩ s) := by
    simpa [inter_self] using (subset_closure : s ⊆ closure s)
  have hd := range_derivWithin_subset_closure_span_image
    (G ∘ UpperHalfPlane.ofComplex) hs
  have hdτ : derivWithin (G ∘ UpperHalfPlane.ofComplex) s (τ : ℂ) ∈
      closure (Submodule.span ℂ ((G ∘ UpperHalfPlane.ofComplex) '' s)) :=
    hd (Set.mem_range_self (τ : ℂ))
  have hspan : Submodule.span ℂ ((G ∘ UpperHalfPlane.ofComplex) '' s) ≤ U := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨z, _, rfl⟩
    exact hG (UpperHalfPlane.ofComplex z)
  have hclosure :
      closure ((Submodule.span ℂ ((G ∘ UpperHalfPlane.ofComplex) '' s) : Set V)) ⊆
        (U : Set V) :=
    closure_minimal (fun _ hx ↦ hspan hx) hU
  rw [derivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet τ.coe_im_pos] at hdτ
  exact hclosure hdτ

theorem deriv_mem_valueSpan (F : ℍ → V) [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) ∈ valueSpan F :=
  deriv_mem_of_forall_mem (valueSpan F) F
    (valueSpan F).isClosed_of_finiteDimensional (mem_valueSpan F) τ

theorem normalizedDeriv_mem_valueSpan (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    normalizedDeriv F τ ∈ valueSpan F :=
  Submodule.smul_mem _ _ (deriv_mem_valueSpan F τ)

theorem serreDerivativeV_mem_valueSpan (k : ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    serreDerivativeV k F τ ∈ valueSpan F :=
  Submodule.sub_mem _ (normalizedDeriv_mem_valueSpan F τ)
    (Submodule.smul_mem _ _ (mem_valueSpan F τ))

/-- Iterated Serre derivatives, allowing the weight to change at every step. -/
def serreDerivativeChain : List ℂ → (ℍ → V) → (ℍ → V)
  | [], F => F
  | k :: ks, F => serreDerivativeChain ks (serreDerivativeV k F)

/-- A changing-weight covariant derivative chain stays in every subspace which
contains the values of its initial function. -/
theorem serreDerivativeChain_mem_of_forall_mem (U : Submodule ℂ V) (ks : List ℂ)
    (F : ℍ → V) (hU : IsClosed (U : Set V)) (hF : ∀ τ, F τ ∈ U) (τ : ℍ) :
    serreDerivativeChain ks F τ ∈ U := by
  induction ks generalizing F with
  | nil => exact hF τ
  | cons k ks ih =>
      apply ih (serreDerivativeV k F)
      intro z
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _
          (deriv_mem_of_forall_mem U F hU hF z))
        (Submodule.smul_mem _ _ (hF z))

/-- Every changing-weight covariant derivative chain stays in the original actual
value span. -/
theorem serreDerivativeChain_mem_valueSpan (ks : List ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    serreDerivativeChain ks F τ ∈ valueSpan F :=
  serreDerivativeChain_mem_of_forall_mem (valueSpan F) ks F
    (valueSpan F).isClosed_of_finiteDimensional (mem_valueSpan F) τ

/-- A derivative computed intrinsically in a closed subspace maps to the ambient
derivative under the canonical inclusion. -/
private theorem hasDerivAt_submodule (U : Submodule ℂ V) (hU : IsClosed (U : Set V))
    (G : ℍ → U) (τ : ℍ)
    (hG : DifferentiableAt ℂ ((fun z ↦ (G z : V)) ∘ UpperHalfPlane.ofComplex) (τ : ℂ)) :
    HasDerivAt (G ∘ UpperHalfPlane.ofComplex)
      ⟨deriv ((fun z ↦ (G z : V)) ∘ UpperHalfPlane.ofComplex) (τ : ℂ),
        deriv_mem_of_forall_mem U (fun z ↦ (G z : V)) hU (fun z ↦ (G z).property) τ⟩
      (τ : ℂ) := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_subtype_rng]
  refine hG.hasDerivAt.tendsto_slope.congr' ?_
  filter_upwards with x
  simp [slope_def_module, Function.comp_apply, UpperHalfPlane.ofComplex_apply]

theorem coe_deriv_submodule (U : Submodule ℂ V) (hU : IsClosed (U : Set V))
    (G : ℍ → U) (τ : ℍ) :
    ((deriv (G ∘ UpperHalfPlane.ofComplex) (τ : ℂ) : U) : V) =
      deriv ((fun z ↦ (G z : V)) ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
  by_cases hG :
      DifferentiableAt ℂ ((fun z ↦ (G z : V)) ∘ UpperHalfPlane.ofComplex) (τ : ℂ)
  · exact congrArg Subtype.val (hasDerivAt_submodule U hU G τ hG).deriv
  · have hG' : ¬DifferentiableAt ℂ (G ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
      intro h
      apply hG
      simpa [Function.comp_def] using U.subtypeL.comp_differentiableAt h
    simp [deriv_zero_of_not_differentiableAt hG,
      deriv_zero_of_not_differentiableAt hG']

theorem coe_normalizedDeriv_submodule (U : Submodule ℂ V) (hU : IsClosed (U : Set V))
    (G : ℍ → U) (τ : ℍ) :
    ((normalizedDeriv G τ : U) : V) = normalizedDeriv (fun z ↦ (G z : V)) τ := by
  simp only [normalizedDeriv, Submodule.coe_smul_of_tower]
  rw [coe_deriv_submodule U hU G τ]

theorem coe_serreDerivativeV_submodule (U : Submodule ℂ V) (hU : IsClosed (U : Set V))
    (k : ℂ) (G : ℍ → U) (τ : ℍ) :
    ((serreDerivativeV k G τ : U) : V) =
      serreDerivativeV k (fun z ↦ (G z : V)) τ := by
  simp only [serreDerivativeV, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    coe_normalizedDeriv_submodule U hU G τ]

/-- Inclusion of a closed subspace commutes with every changing-weight Serre
derivative chain. -/
theorem coe_serreDerivativeChain_submodule (U : Submodule ℂ V)
    (hU : IsClosed (U : Set V)) (ks : List ℂ) (G : ℍ → U) (τ : ℍ) :
    ((serreDerivativeChain ks G τ : U) : V) =
      serreDerivativeChain ks (fun z ↦ (G z : V)) τ := by
  induction ks generalizing G with
  | nil => rfl
  | cons k ks ih =>
      simp only [serreDerivativeChain]
      rw [ih (serreDerivativeV k G)]
      exact congrArg (fun H : ℍ → V ↦ serreDerivativeChain ks H τ) <| funext fun z ↦
        coe_serreDerivativeV_submodule U hU k G z

theorem coe_deriv_toValueSpan (F : ℍ → V) [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((deriv (toValueSpan F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) : valueSpan F) : V) =
      deriv (F ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
  simpa only [coe_toValueSpan] using
    coe_deriv_submodule (valueSpan F) (valueSpan F).isClosed_of_finiteDimensional
      (toValueSpan F) τ

theorem coe_normalizedDeriv_toValueSpan (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((normalizedDeriv (toValueSpan F) τ : valueSpan F) : V) = normalizedDeriv F τ := by
  simp only [normalizedDeriv, Submodule.coe_smul_of_tower]
  rw [coe_deriv_toValueSpan F τ]

theorem coe_serreDerivativeV_toValueSpan (k : ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((serreDerivativeV k (toValueSpan F) τ : valueSpan F) : V) =
      serreDerivativeV k F τ := by
  simp only [serreDerivativeV, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    coe_toValueSpan, coe_normalizedDeriv_toValueSpan F τ]

theorem coe_serreDerivativeChain_toValueSpan (ks : List ℂ) (F : ℍ → V)
    [FiniteDimensional ℂ (valueSpan F)] (τ : ℍ) :
    ((serreDerivativeChain ks (toValueSpan F) τ : valueSpan F) : V) =
      serreDerivativeChain ks F τ := by
  simpa only [coe_toValueSpan] using
    coe_serreDerivativeChain_submodule (valueSpan F)
      (valueSpan F).isClosed_of_finiteDimensional ks (toValueSpan F) τ

end ClosedValueSpan

section Coordinates

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]

/-- The values of `F`, regarded intrinsically in their actual value span, span
that entire space. -/
theorem span_range_toValueSpan (F : ℍ → V) :
    Submodule.span ℂ (Set.range (toValueSpan F)) = ⊤ := by
  apply Submodule.map_injective_of_injective (Submodule.injective_subtype (valueSpan F))
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
    Submodule.coe_subtype, ← Set.range_comp]
  rfl

/-- Pull a linear functional on the actual value span back along `F`. -/
def pullbackFunctional (F : ℍ → V) :
    (valueSpan F →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ) where
  toFun l τ := l (toValueSpan F τ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullbackFunctional_injective (F : ℍ → V) :
    Function.Injective (pullbackFunctional F) := by
  intro l m hlm
  apply LinearMap.ext_on (span_range_toValueSpan F)
  rintro _ ⟨τ, rfl⟩
  exact congrFun hlm τ

/-- In every basis of the actual value span, the resulting coordinate functions
are linearly independent. -/
theorem linearIndependent_coordinateFunctions {I : Type*} (F : ℍ → V)
    (b : Module.Basis I ℂ (valueSpan F)) :
    LinearIndependent ℂ (fun i ↦ fun τ ↦ b.coord i (toValueSpan F τ)) := by
  change LinearIndependent ℂ (fun i ↦ pullbackFunctional F (b.coord i))
  rw [show (fun i ↦ pullbackFunctional F (b.coord i)) =
    (pullbackFunctional F : (valueSpan F →ₗ[ℂ] ℂ) → (ℍ → ℂ)) ∘ b.coord by rfl]
  exact (Module.Basis.linearIndependent_coord b).map' (pullbackFunctional F)
    (LinearMap.ker_eq_bot.mpr (pullbackFunctional_injective F))

theorem valueSpan_eq_bot_iff (F : ℍ → V) :
    valueSpan F = ⊥ ↔ ∀ τ, F τ = 0 := by
  constructor
  · intro h τ
    exact (Submodule.mem_bot ℂ).mp (h ▸ mem_valueSpan F τ)
  · intro h
    apply le_bot_iff.mp
    exact Submodule.span_le.mpr fun y ⟨τ, hy⟩ ↦ by simp [← hy, h τ]

end Coordinates

section Automorphy

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]
variable {G : Type*} [Monoid G] [MulAction G ℍ]

/-- The actual value span is invariant under any representation satisfying the
automorphy identity.  No ambient spanning hypothesis is used. -/
theorem valueSpan_le_comap_of_automorphy (F : ℍ → V) (rho : Representation ℂ G V)
    (hF : ∀ g τ, rho g (F τ) = F (g • τ)) (g : G) :
    valueSpan F ≤ (valueSpan F).comap (rho g) := by
  refine Submodule.span_le.mpr ?_
  rintro y ⟨τ, rfl⟩
  change rho g (F τ) ∈ valueSpan F
  rw [hF]
  exact mem_valueSpan F (g • τ)

/-- The representation restricted to the actual, possibly proper, value span. -/
def valueSpanRepresentation (F : ℍ → V) (rho : Representation ℂ G V)
    (hF : ∀ g τ, rho g (F τ) = F (g • τ)) :
    Representation ℂ G (valueSpan F) :=
  rho.subrepresentation (valueSpan F) (valueSpan_le_comap_of_automorphy F rho hF)

@[simp]
theorem coe_valueSpanRepresentation (F : ℍ → V) (rho : Representation ℂ G V)
    (hF : ∀ g τ, rho g (F τ) = F (g • τ)) (g : G) (x : valueSpan F) :
    (valueSpanRepresentation F rho hF g x : V) = rho g x := rfl

end Automorphy

section ProperValueSpan

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]

theorem valueSpan_const (v : V) :
    valueSpan (fun _ : ℍ ↦ v) = Submodule.span ℂ {v} := by
  simp [valueSpan]

/-- A constant non-spanning vector gives an actual proper stable value span. -/
theorem valueSpan_const_ne_top {v w : V} (hw : w ∉ Submodule.span ℂ {v}) :
    valueSpan (fun _ : ℍ ↦ v) ≠ ⊤ := by
  rw [valueSpan_const]
  intro h
  exact hw (h.symm ▸ Submodule.mem_top)

theorem valueSpan_const_stable (T : V →ₗ[ℂ] V) {v : V}
    (hv : T v ∈ Submodule.span ℂ {v}) :
    valueSpan (fun _ : ℍ ↦ v) ≤
      (valueSpan (fun _ : ℍ ↦ v)).comap T := by
  rw [valueSpan_const]
  exact Submodule.span_le.mpr fun y hy ↦ by simpa [Set.mem_singleton_iff.mp hy] using hv

end ProperValueSpan

end

end ModularForm
