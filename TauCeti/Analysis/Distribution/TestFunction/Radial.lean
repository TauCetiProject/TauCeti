/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Divergence
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Topology.Algebra.Support

/-!
# Radial test vector fields

Let `E` be a finite-dimensional real inner product space of dimension `n`. For a smooth function
`k : ℝ → ℝ` with compact support in `(0, ∞)`, the radial vector field `x ↦ k ‖x‖ • x` on `E`
vanishes near the origin, so it is smooth and compactly supported, and it defines a test vector
field on `E`. Its divergence is

`div (k ‖x‖ • x) = n k ‖x‖ + ‖x‖ k' ‖x‖`.

Testing the weak derivative of a radial function `x ↦ V ‖x‖` against such fields reduces it to a
weak derivative of the profile `V` on `(0, ∞)`, as in
`TauCeti.HasWeakFDerivOn.hasWeakLineDerivOn_Ioi_of_comp_norm`.

## Main declarations

* `ContDiff.comp_norm_smul_self`: the radial vector field `x ↦ k ‖x‖ • x` is smooth.
* `TauCeti.radialTestField`: the radial test vector field `x ↦ k ‖x‖ • x` in `𝓓(⊤, E)`.
* `TauCeti.coe_radialTestField`: as a function, it is `x ↦ k ‖x‖ • x`.
* `TauCeti.divergenceCLM_radialTestField`: its divergence is `n k ‖x‖ + ‖x‖ k' ‖x‖`.
-/

public section

noncomputable section

open Module Set Filter TestFunction TopologicalSpace
open scoped Topology ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℝ → ℝ}

/-- The radial vector field `x ↦ k ‖x‖ • x` vanishes near the origin when the topological support
of `k` lies in `(0, ∞)`. -/
private theorem eventuallyEq_zero_comp_norm_smul_self (hk : tsupport k ⊆ Ioi 0) :
    (fun x : E ↦ k ‖x‖ • x) =ᶠ[𝓝 0] 0 := by
  filter_upwards [(continuous_norm.tendsto (0 : E)).eventually
    (TauCeti.eventuallyEq_zero_of_tsupport_subset_Ioi hk (le_of_eq norm_zero))] with x hx
  simp [hx]

/-- The radial vector field `x ↦ k ‖x‖ • x` is smooth when `k` is smooth with topological support
in `(0, ∞)`. -/
theorem ContDiff.comp_norm_smul_self (hk : ContDiff ℝ ∞ k) (hks : tsupport k ⊆ Ioi 0) :
    ContDiff ℝ ∞ fun x : E ↦ k ‖x‖ • x := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      (eventuallyEq_zero_comp_norm_smul_self hks)
  · exact (hk.contDiffAt.comp x (contDiffAt_norm ℝ hx)).smul contDiffAt_id

namespace TauCeti

variable [FiniteDimensional ℝ E]

/-- The radial test vector field `x ↦ k ‖x‖ • x` on `E`, for a smooth `k` with compact support
in `(0, ∞)`. -/
def radialTestField (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hks : tsupport k ⊆ Ioi 0) : 𝓓((⊤ : Opens E), E) :=
  ⟨fun x ↦ k ‖x‖ • x, hk.comp_norm_smul_self hks, (hkc.comp_norm (E := E)).smul_right,
    subset_univ _⟩

/-- The radial test vector field `radialTestField k _ _ _`, as a function, is
`x ↦ k ‖x‖ • x`. -/
theorem coe_radialTestField {hk : ContDiff ℝ ∞ k} {hkc : HasCompactSupport k}
    {hks : tsupport k ⊆ Ioi 0} :
    ⇑(radialTestField k hk hkc hks) = fun x : E ↦ k ‖x‖ • x :=
  (rfl)

/-- **The divergence of a radial vector field.** In a finite-dimensional real inner product space
of dimension `n`, the divergence of `x ↦ k ‖x‖ • x` is `n k ‖x‖ + ‖x‖ k' ‖x‖`. -/
theorem divergenceCLM_radialTestField {hk : ContDiff ℝ ∞ k}
    {hkc : HasCompactSupport k} {hks : tsupport k ⊆ Ioi 0} (x : E) :
    divergenceCLM (radialTestField k hk hkc hks) x =
      finrank ℝ E * k ‖x‖ + ‖x‖ * deriv k ‖x‖ := by
  rw [divergenceCLM_apply, coe_radialTestField]
  rcases eq_or_ne x 0 with rfl | hx
  · -- Near the origin the field vanishes, so its derivative and the right side are `0`.
    have h0 : (fun y : E ↦ k ‖y‖ • y) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      eventuallyEq_zero_comp_norm_smul_self hks
    rw [h0.fderiv_eq, fderiv_const_apply, norm_zero,
      Function.notMem_support.1 fun h ↦ (lt_irrefl 0) (hks (subset_tsupport k h))]
    simp
  have hn : DifferentiableAt ℝ (‖·‖) x :=
    (contDiffAt_norm (n := 1) ℝ hx).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun y : E ↦ k ‖y‖ • y)
      (k ‖x‖ • ContinuousLinearMap.id ℝ E +
        (deriv k ‖x‖ • fderiv ℝ (‖·‖) x).smulRight x) x :=
    ((hk.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x
      hn.hasFDerivAt).smul (hasFDerivAt_id x)
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, ContinuousLinearMap.coe_id, LinearMap.trace_id, ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    DifferentiableAt.fderiv_norm_self hn, smul_eq_mul]
  ring

end TauCeti
