/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Evaluating integrals of continuous bilinear and alternating maps

Integration of a curried continuous bilinear map commutes with evaluation in both arguments,
without a completeness assumption on the codomain
(`ContinuousLinearMap.integral_apply_apply`). Evaluation at a family of vectors passes under
the Bochner integral of continuous alternating maps with values in a complete space
(`ContinuousAlternatingMap.integral_apply`), as Mathlib's `ContinuousMultilinearMap.integral_apply`
does for multilinear maps.

A continuous linear map commutes with the average of an integrable function
(`ContinuousLinearMap.average_comp_comm`), as Mathlib's `ContinuousLinearMap.integral_comp_comm`
does with the integral.

Applying a continuous linear map `L` to a function multiplies the integral of its squared norm by
at most `‖L‖²` (`ContinuousLinearMap.integral_norm_apply_sq_le`), as for the energy of a map
composed with a linear change of coordinates.

The Bochner integral of an integrable function taking values almost everywhere in a closed
submodule `K` belongs to `K` (`MeasureTheory.integral_mem_of_isClosed`), proved by passing the
quotient projection `K.mkQL` under the integral. Consequently, the Bochner integral of any function
with finite range taking values almost everywhere in an `R`-submodule `P` belongs to `P`
(`MeasureTheory.integral_mem_of_finite_range`), for any `[SMul ℝ R]` with `[IsScalarTower ℝ R E]`,
with no topology, integrability or completeness hypothesis.
-/

public section

open MeasureTheory

namespace ContinuousLinearMap

variable {X H₁ H₂ E 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X}
  [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- The integral of an integrable family of curried continuous bilinear maps can be evaluated
in two directions by integrating its pointwise evaluation. -/
theorem integral_apply_apply {φ : X → H₁ →L[𝕜] H₂ →L[𝕜] E}
    (hφ : Integrable φ μ) (v : H₁) (w : H₂) :
    (∫ x, φ x ∂μ) v w = ∫ x, φ x v w ∂μ := by
  rw [integral_apply hφ v, integral_apply (hφ.apply_continuousLinearMap v) w]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {X E F 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- A continuous linear map commutes with the average of an integrable function. -/
theorem average_comp_comm (L : E →L[𝕜] F) {f : X → E} (hf : Integrable f μ) :
    ⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ) :=
  L.integral_comp_comm hf.to_average

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {X 𝕜 F G : Type*} [MeasurableSpace X] {μ : Measure X} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Applying a continuous linear map `L` to a function `f` multiplies the integral of its squared
norm by at most `‖L‖²`: `∫ ‖L ∘ f‖² ≤ ‖L‖² ∫ ‖f‖²`. -/
theorem integral_norm_apply_sq_le (L : F →L[𝕜] G) {f : X → F}
    (hf : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    ∫ x, ‖L (f x)‖ ^ 2 ∂μ ≤ ‖L‖ ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) (hf.const_mul _)
    (ae_of_all _ fun x ↦ ?_)
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (f x)) 2

end ContinuousLinearMap

namespace ContinuousAlternatingMap

variable {X E F ι 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [CompleteSpace F] [Fintype ι]

/-- Evaluation of continuous alternating maps with values in a complete space passes under the
Bochner integral. -/
theorem integral_apply {φ : X → E [⋀^ι]→L[𝕜] F} (hφ : Integrable φ μ) (v : ι → E) :
    (∫ x, φ x ∂μ) v = ∫ x, φ x v ∂μ :=
  (((ContinuousMultilinearMap.apply 𝕜 (fun _ : ι ↦ E) F v).comp
    (toContinuousMultilinearMapCLM 𝕜)).integral_comp_comm hφ).symm

end ContinuousAlternatingMap

namespace MeasureTheory

/-- The Bochner integral of an integrable function taking values almost everywhere in a closed
submodule `K` lies in `K`. -/
theorem integral_mem_of_isClosed {E 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {K : Submodule 𝕜 E} (hK : _root_.IsClosed (K : Set E)) {f : α → E}
    (hf : Integrable f μ) (hmem : ∀ᵐ a ∂μ, f a ∈ K) :
    ∫ a, f a ∂μ ∈ K := by
  -- Bring `hK` into typeclass scope for `Submodule.Quotient.normedAddCommGroup` used by `K.mkQL`.
  have : _root_.IsClosed (K : Set E) := hK
  have hmk_eq_zero (x : E) : K.mkQL x = 0 ↔ x ∈ K := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [← hmk_eq_zero, ← K.mkQL.integral_comp_comm hf]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hmem] with a ha
  exact (hmk_eq_zero (f a)).2 ha

/-- The Bochner integral of a function with finite range taking values almost everywhere in an
`R`-submodule `P` lies in `P`, for any measure `μ` and any `[SMul ℝ R]` with
`[IsScalarTower ℝ R E]`. After zeroing `f` on a measurable null set covering `{x | f x ∉ P}`, the
integral lies in the finite-dimensional, hence closed, real span of the range, which `P` contains.
-/
theorem integral_mem_of_finite_range {X E R : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} [Semiring R] [Module R E] [SMul ℝ R] [IsScalarTower ℝ R E]
    {f : X → E} (hfin : (Set.range f).Finite) {P : Submodule R E} (hP : ∀ᵐ x ∂μ, f x ∈ P) :
    ∫ x, f x ∂μ ∈ P := by
  classical
  let s : Set X := toMeasurable μ {x | f x ∉ P}
  have hs : μ s = 0 := by rw [measure_toMeasurable]; exact hP
  let g : X → E := fun x ↦ if x ∈ s then 0 else f x
  have hfg : f =ᵐ[μ] g := by
    filter_upwards [show ∀ᵐ x ∂μ, x ∉ s by simpa [ae_iff] using hs] with x hx
    simp [g, hx]
  rw [integral_congr_ae hfg]
  by_cases hE : CompleteSpace E
  · by_cases hint : Integrable g μ
    · have hfin_g : (Set.range g).Finite := (hfin.insert 0).subset <| by
        rintro _ ⟨x, rfl⟩
        by_cases hx : x ∈ s <;> simp [g, hx]
      have hPg : ∀ x, g x ∈ P := fun x ↦ by
        by_cases hx : x ∈ s
        · simp [g, hx]
        · simp only [g, hx, ↓reduceIte]
          by_contra hnot
          exact hx (subset_toMeasurable μ {x | f x ∉ P} hnot)
      set S := Submodule.span ℝ (Set.range g)
      have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ hfin_g
      have hS : ∫ x, g x ∂μ ∈ S := integral_mem_of_isClosed (𝕜 := ℝ)
        S.isClosed_of_finiteDimensional hint
        (ae_of_all _ fun x ↦ Submodule.subset_span (Set.mem_range_self x))
      exact (Submodule.span_le (p := P.restrictScalars ℝ)).2 (Set.range_subset_iff.2 hPg) hS
    · rw [integral_undef hint]; exact P.zero_mem
  · rw [integral_of_not_completeSpace hE]; exact P.zero_mem

end MeasureTheory
