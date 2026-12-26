/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.HHalf

/-!
# The weak conormal derivative

Let `Ω` be an open subset of a finite-dimensional real inner product space `F`. The weak conormal
derivative of `u ∈ H¹(Ω)` is the element of the dual `H^{-1/2}(∂Ω)` of the trace space that
sends `v ∈ H^{1/2}(∂Ω)` to `∫_Ω ⟪∇u, ∇(lift v)⟫`, where `lift v ∈ H¹(Ω)` is the lifting of minimal
norm of `v` (`TauCeti.HHalf.subtypeₗᵢ`). It depends continuously and linearly on `u`, with
operator norm at most one.

When `u` is weakly harmonic, that is `∫_Ω ⟪∇u, ∇φ⟫ = 0` for every `φ ∈ H¹₀(Ω)`, the lifting
of minimal norm may be replaced by any other lifting: the functional sends `v` to `∫_Ω ⟪∇u, ∇w⟫`
for every `w ∈ H¹(Ω)` whose projection to the trace space is `v`, because two such liftings differ
by an element of `H¹₀(Ω)`. On a bounded Lipschitz domain these `w` are exactly the functions
whose trace is the trace of `v`.

## Main declarations

* `TauCeti.conormalDerivative`: the weak conormal derivative, a continuous linear map
  `H¹(Ω) → H^{-1/2}(∂Ω)`, with `TauCeti.conormalDerivative_apply` and
  `TauCeti.conormalDerivative_apply_eq_integral`.
* `TauCeti.norm_conormalDerivative_le` and `TauCeti.opNorm_conormalDerivative_le`: the norm of
  the conormal derivative of `u` is at most the norm of `∇u`, and the operator norm at most one.
* `TauCeti.conormalDerivative_apply_ofW1p` and `TauCeti.conormalDerivative_apply_of_trace_eq`:
  for weakly harmonic `u`, the conormal derivative is computed with any lifting.

## References

* S. A. Sauter and C. Schwab, *Boundary Element Methods*, Springer, 2011, §2.7, Definition 2.7.6.
-/

public section

noncomputable section

open Bornology MeasureTheory Module TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}

/-- **The weak conormal derivative** of `u ∈ H¹(Ω)`: the functional on the trace space
`H^{1/2}(∂Ω)` that sends `v` to `⟪∇u, ∇(lift v)⟫ = ∫_Ω ⟪∇u, ∇(lift v)⟫`, where `lift v` is the
lifting of minimal norm `TauCeti.HHalf.subtypeₗᵢ v`. It is linear and continuous in `u`. -/
def conormalDerivative : W1p mu Ω 2 →L[ℝ] HMinusHalf mu Ω :=
  (ContinuousLinearMap.compL ℝ (HHalf mu Ω) (Lp F 2 (mu.restrict Ω)) ℝ).flip
      (W1p.gradient ∘L HHalf.subtypeₗᵢ.toContinuousLinearMap) ∘L innerSL ℝ ∘L W1p.gradient

/-- The conormal derivative of `u` pairs the weak gradient of `u` with the weak gradient of the
lifting of minimal norm. -/
theorem conormalDerivative_apply (u : W1p mu Ω 2) (v : HHalf mu Ω) :
    conormalDerivative u v = ⟪W1p.gradient u, W1p.gradient (HHalf.subtypeₗᵢ v)⟫_ℝ := by
  simp only [conormalDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, LinearIsometry.coe_toContinuousLinearMap]
  exact innerSL_apply_apply (𝕜 := ℝ) _ _

/-- The conormal derivative of `u` sends `v` to the integral `∫_Ω ⟪∇u, ∇(lift v)⟫` over `Ω`. -/
theorem conormalDerivative_apply_eq_integral (u : W1p mu Ω 2) (v : HHalf mu Ω) :
    conormalDerivative u v =
      ∫ x in (Ω : Set F), ⟪W1p.gradient u x, W1p.gradient (HHalf.subtypeₗᵢ v) x⟫_ℝ ∂mu := by
  rw [conormalDerivative_apply, L2.inner_def]

/-- The norm of the conormal derivative of `u` is at most the norm of the weak gradient of `u`. -/
theorem norm_conormalDerivative_le (u : W1p mu Ω 2) :
    ‖conormalDerivative u‖ ≤ ‖W1p.gradient u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    rw [conormalDerivative_apply, Real.norm_eq_abs]
    calc |⟪W1p.gradient u, W1p.gradient (HHalf.subtypeₗᵢ v)⟫_ℝ|
        ≤ ‖W1p.gradient u‖ * ‖W1p.gradient (HHalf.subtypeₗᵢ v)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖W1p.gradient u‖ * ‖v‖ := by
        gcongr
        exact (W1p.norm_gradient_le _).trans_eq (HHalf.subtypeₗᵢ.norm_map v)

/-- The conormal derivative `H¹(Ω) → H^{-1/2}(∂Ω)` has operator norm at most one. -/
theorem opNorm_conormalDerivative_le : ‖conormalDerivative (mu := mu) (Ω := Ω)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]
    exact (norm_conormalDerivative_le u).trans (W1p.norm_gradient_le u)

/-- **The conormal derivative of a weakly harmonic function does not depend on the lifting**: if
`∫_Ω ⟪∇u, ∇φ⟫ = 0` for every `φ ∈ H¹₀(Ω)`, then the conormal derivative of `u` sends the projection
of `w ∈ H¹(Ω)` to the trace space to `⟪∇u, ∇w⟫`. -/
theorem conormalDerivative_apply_ofW1p {u : W1p mu Ω 2}
    (hu : ∀ φ ∈ w1p0Submodule mu Ω 2, ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ = 0)
    (w : W1p mu Ω 2) :
    conormalDerivative u (HHalf.ofW1p w) = ⟪W1p.gradient u, W1p.gradient w⟫_ℝ := by
  -- `w` and the lifting of minimal norm of its projection differ by an element of `H¹₀(Ω)`.
  have hmem : w - HHalf.subtypeₗᵢ (HHalf.ofW1p w) ∈ w1p0Submodule mu Ω 2 := by
    rw [← HHalf.ofW1p_eq_zero_iff, map_sub, HHalf.ofW1p_subtypeₗᵢ, sub_self]
  have h := hu _ hmem
  rw [map_sub, inner_sub_right, sub_eq_zero] at h
  rw [conormalDerivative_apply, h]

variable [Nontrivial F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The conormal derivative of a weakly harmonic function on a bounded Lipschitz domain**: if
`∫_Ω ⟪∇u, ∇φ⟫ = 0` for every `φ ∈ H¹₀(Ω)`, then the conormal derivative of `u` sends `v` to
`⟪∇u, ∇w⟫ = ∫_Ω ⟪∇u, ∇w⟫` for every `w ∈ H¹(Ω)` whose trace is the trace of `v`. -/
theorem conormalDerivative_apply_of_trace_eq (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {u : W1p mu Ω 2}
    (hu : ∀ φ ∈ w1p0Submodule mu Ω 2, ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ = 0)
    {v : HHalf mu Ω} {w : W1p mu Ω 2}
    (hw : W1p.frontierTraceOfIsLipschitzDomain (p := 2) ENNReal.ofNat_ne_top hΩ hb w =
      HHalf.traceL hΩ hb v) :
    conormalDerivative u v = ⟪W1p.gradient u, W1p.gradient w⟫_ℝ := by
  rw [← (HHalf.ofW1p_eq_iff hΩ hb).2 hw.symm, conormalDerivative_apply_ofW1p hu]

end TauCeti
