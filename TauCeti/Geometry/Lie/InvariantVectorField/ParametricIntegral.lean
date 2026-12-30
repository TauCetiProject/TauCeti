/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
import TauCeti.Geometry.Lie.InvariantVectorField.Frame
import TauCeti.Geometry.Manifold.VectorField.Frame.ParametricIntegral

/-!
# Invariant differentiation under the integral sign

Let `f z` be a family of smooth functions on a real Lie group `G`, depending on a parameter `z` in a
measure space and measurable in `z`. If each iterated right derivative `R_v (f z) (x)`, where
`R_X f (x) = d/dt|₀ f (x exp(tX))`, is dominated by an integrable function of `z`, locally uniformly
in `x`, then `x ↦ ∫ z, f z x ∂μ` is smooth and its right derivatives are the integrals of those of
the functions `f z`.

This is differentiation under the integral sign along a frame, applied to the left-invariant vector
fields of a basis of the Lie algebra; a right derivative along any other element of the Lie algebra
is a linear combination of these.

## Main results

* `TauCeti.contMDiff_integral_of_dominated_mulInvariantVectorField`: the integral is smooth.
* `TauCeti.frameDerivWord_mulInvariantVectorField_integral_of_dominated`: its right derivatives.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f : Z → G → F}
  (hf : ∀ᵐ z ∂μ, ContMDiff I 𝓘(ℝ, F) ∞ (f z))
  (hm : ∀ x, AEStronglyMeasurable (fun z ↦ f z x) μ)
  (hb : ∀ (v : List (GroupLieAlgebra I G)) x₀, ∃ b : Z → ℝ, Integrable b μ ∧ ∃ u ∈ 𝓝 x₀,
    ∀ᵐ z ∂μ, ∀ x ∈ u, ‖frameDerivWord I mulInvariantVectorField v (f z) x‖ ≤ b z)
include hf hm hb

/-- **Smoothness of an integral of functions on a Lie group.** If the functions `f z` are
smooth, `f z x` is measurable in `z`, and the iterated right derivatives of `f z` are dominated by
integrable functions of `z`, locally uniformly on the group, then `x ↦ ∫ z, f z x ∂μ` is smooth. -/
theorem contMDiff_integral_of_dominated_mulInvariantVectorField :
    ContMDiff I 𝓘(ℝ, F) ∞ fun x ↦ ∫ z, f z x ∂μ := by
  let V := Module.finBasis ℝ (GroupLieAlgebra I G)
  refine contMDiffOn_univ.1 <| (isLocalFrameOn_mulInvariantVectorField V)
    |>.contMDiffOn_integral_of_dominated isOpen_univ (hf.mono fun _ hz ↦ hz.contMDiffOn)
      (fun x _ ↦ hm x) fun w x _ ↦ ?_
  simpa only [frameDerivWord_map] using hb (w.map V) x

/-- **Right derivatives of an integral of functions on a Lie group**, under the hypotheses of
`TauCeti.contMDiff_integral_of_dominated_mulInvariantVectorField`:
`R_v (∫ z, f z ∂μ) = ∫ z, R_v (f z) ∂μ`. -/
theorem frameDerivWord_mulInvariantVectorField_integral_of_dominated
    (v : List (GroupLieAlgebra I G)) :
    frameDerivWord I mulInvariantVectorField v (fun x ↦ ∫ z, f z x ∂μ) =
      fun x ↦ ∫ z, frameDerivWord I mulInvariantVectorField v (f z) x ∂μ := by
  induction v with
  | nil => simp only [frameDerivWord_nil]
  | cons X v ih =>
    let V := Module.finBasis ℝ (GroupLieAlgebra I G)
    have hm' (w : List (GroupLieAlgebra I G)) (x : G) : AEStronglyMeasurable
        (fun z ↦ frameDerivWord I mulInvariantVectorField w (f z) x) μ :=
      aestronglyMeasurable_frameDerivWord isOpen_univ
        (fun X ↦ (contMDiff_mulInvariantVectorField_infty X).contMDiffOn)
        (hf.mono fun _ hz ↦ hz.contMDiffOn) (fun x _ ↦ hm x) w (mem_univ x)
    have hint (w : List (GroupLieAlgebra I G)) (x : G) :
        Integrable (fun z ↦ frameDerivWord I mulInvariantVectorField w (f z) x) μ := by
      obtain ⟨b, hbi, u, hu, hbu⟩ := hb w x
      exact hbi.mono' (hm' w x) (hbu.mono fun z hz ↦ hz x (mem_of_mem_nhds hu))
    -- The derivatives along the basis, by the theorem for frames applied to the family `R_v (f z)`.
    have key (i) : frameDeriv I mulInvariantVectorField (V i)
        (fun x ↦ ∫ z, frameDerivWord I mulInvariantVectorField v (f z) x ∂μ) =
          fun x ↦ ∫ z, frameDerivWord I mulInvariantVectorField (V i :: v) (f z) x ∂μ := by
      have h := (isLocalFrameOn_mulInvariantVectorField V).frameDerivWord_integral_of_dominated
        (f := fun z ↦ frameDerivWord I mulInvariantVectorField v (f z)) isOpen_univ
        (hf.mono fun z hz ↦
          (hz.frameDerivWord contMDiff_mulInvariantVectorField_infty v).contMDiffOn)
        (fun x _ ↦ hm' v x)
        (fun w x _ ↦ by
          simpa only [← frameDerivWord_map mulInvariantVectorField V, ← frameDerivWord_append]
            using hb (w.map V ++ v) x) [i]
      rw [eqOn_univ] at h
      simpa only [← frameDerivWord_map mulInvariantVectorField V, List.map_cons, List.map_nil,
        frameDerivWord_cons, frameDerivWord_nil] using h
    funext x
    rw [frameDerivWord_cons, ih, frameDeriv_mulInvariantVectorField_eq_sum_basis V]
    simp only [key, Finset.sum_apply, Pi.smul_apply, frameDerivWord_cons]
    simp only [frameDeriv_mulInvariantVectorField_eq_sum_basis V X, Finset.sum_apply, Pi.smul_apply]
    rw [integral_finsetSum _ fun i _ ↦ (by
      simpa only [frameDerivWord_cons] using hint (V i :: v) x : Integrable _ μ).fun_smul _]
    simp only [integral_smul]

end TauCeti
