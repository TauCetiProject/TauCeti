/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.Analysis.Complex.Circle.CoordinateUnit
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Density of the Laurent polynomials on the unit circle

The linear span of the functions `z ↦ zᵏ`, `k : ℤ`, on the unit circle is dense in the continuous
functions with the uniform norm, and in `Lᵖ(μ)` for every finite measure `μ` on the circle and
`1 ≤ p < ∞`. For Haar measure on `AddCircle T` these are Mathlib's
`AddCircle.span_fourier_closure_eq_top` and `AddCircle.span_fourierLp_closure_eq_top`; here the
measure is arbitrary. The function `z ↦ zᵏ` is written as the `k`-th power of the unit
`TauCeti.circleCoordinateUnit` of `C(Circle, ℂ)`.

## Main statements

* `TauCeti.topologicalClosure_span_circleCoordinateUnit_zpow`: density in `C(Circle, ℂ)`.
* `TauCeti.topologicalClosure_span_toLp_circleCoordinateUnit_zpow`: density in `Lᵖ(μ)`.
* `TauCeti.topologicalClosure_span_toLp_eq_top_of_forall_zpow_mem`: a family of continuous functions
  whose span contains all `z ↦ zᵏ` has dense span in `Lᵖ(μ)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The span of the functions `z ↦ zᵏ`, `k : ℤ`, is dense in `C(Circle, ℂ)`. -/
theorem topologicalClosure_span_circleCoordinateUnit_zpow :
    (Submodule.span ℂ (Set.range fun k : ℤ ↦
      (↑(circleCoordinateUnit ^ k) : C(Circle, ℂ)))).topologicalClosure = ⊤ := by
  -- Transport the density of the Fourier monomials along `AddCircle 1 ≃ₜ Circle`.
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let L : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] C(Circle, ℂ) :=
    ⟨(e.symm.compStarAlgEquiv' ℂ ℂ).toAlgEquiv.toLinearMap,
      ContinuousMap.continuous_precomp ⟨e.symm, e.symm.continuous⟩⟩
  have hL : Function.Surjective L := (e.symm.compStarAlgEquiv' ℂ ℂ).surjective
  -- `L f` is the composition `f ∘ e.symm`.
  have hLe (f : C(AddCircle (1 : ℝ), ℂ)) (x : AddCircle (1 : ℝ)) : L f (e x) = f x :=
    congrArg f (e.symm_apply_apply x)
  have hfourier : L ∘ AddCircle.fourier =
      fun k : ℤ ↦ (↑(circleCoordinateUnit ^ k) : C(Circle, ℂ)) := by
    ext k z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [Function.comp_apply, hLe, AddCircle.fourier_apply, AddCircle.toCircle_zsmul,
      circleCoordinateUnit_zpow_apply, Circle.coe_zpow, AddCircle.homeomorphCircle_apply]
  have h := hL.denseRange.topologicalClosure_map_submodule
    (AddCircle.span_fourier_closure_eq_top (T := (1 : ℝ)))
  rwa [Submodule.map_span, ← Set.range_comp, ContinuousLinearMap.coe_coe, hfourier] at h

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For a finite measure `μ` on the unit circle and `1 ≤ p < ∞`, the span of the functions
`z ↦ zᵏ`, `k : ℤ`, is dense in `Lᵖ(μ)`. -/
theorem topologicalClosure_span_toLp_circleCoordinateUnit_zpow (hp : p ≠ ∞) (μ : Measure Circle)
    [IsFiniteMeasure μ] :
    (Submodule.span ℂ (Set.range fun k : ℤ ↦
      ContinuousMap.toLp p μ ℂ (↑(circleCoordinateUnit ^ k) : C(Circle, ℂ)))).topologicalClosure =
      ⊤ := by
  have h := (ContinuousMap.toLp_denseRange ℂ μ ℂ hp).topologicalClosure_map_submodule
    topologicalClosure_span_circleCoordinateUnit_zpow
  rwa [Submodule.map_span, ← Set.range_comp] at h

/-- A criterion for totality in `Lᵖ(μ)`: if every function `z ↦ zᵏ`, `k : ℤ`, is a linear
combination of the continuous functions `f i` on the unit circle, then the span of the classes of
the `f i` is dense in `Lᵖ(μ)`, for a finite measure `μ` and `1 ≤ p < ∞`. -/
theorem topologicalClosure_span_toLp_eq_top_of_forall_zpow_mem {ι : Type*} {f : ι → C(Circle, ℂ)}
    (hf : ∀ k : ℤ, (↑(circleCoordinateUnit ^ k) : C(Circle, ℂ)) ∈
      Submodule.span ℂ (Set.range f)) (hp : p ≠ ∞) (μ : Measure Circle) [IsFiniteMeasure μ] :
    (Submodule.span ℂ (Set.range fun i ↦ ContinuousMap.toLp p μ ℂ (f i))).topologicalClosure =
      ⊤ := by
  rw [eq_top_iff, ← topologicalClosure_span_toLp_circleCoordinateUnit_zpow hp μ]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  have h := Submodule.mem_map_of_mem (f := (ContinuousMap.toLp p μ ℂ).toLinearMap) (hf k)
  rwa [Submodule.map_span, ← Set.range_comp] at h

end TauCeti
