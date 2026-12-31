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
* `DifferentiableAt.hasFDerivAt_comp_norm_smul_self`: its derivative at `z ≠ 0`, for any `k`
  differentiable at `‖z‖`.
* `ContDiff.exists_norm_fderiv_comp_norm_smul_self_le`: its derivative is bounded when `k`
  is `C¹` with compact support.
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

/-- The derivative of the radial vector field `y ↦ k ‖y‖ • y` at a point `z ≠ 0`, for `k`
differentiable at `‖z‖`. -/
theorem DifferentiableAt.hasFDerivAt_comp_norm_smul_self {z : E}
    (hk : DifferentiableAt ℝ k ‖z‖) (hz : z ≠ 0) :
    HasFDerivAt (fun y : E ↦ k ‖y‖ • y)
      (k ‖z‖ • ContinuousLinearMap.id ℝ E +
        (deriv k ‖z‖ • fderiv ℝ (‖·‖) z).smulRight z) z :=
  (hk.hasDerivAt.comp_hasFDerivAt z
    ((contDiffAt_norm (n := 1) ℝ hz).differentiableAt one_ne_zero).hasFDerivAt).smul
      (hasFDerivAt_id z)

/-- The derivative of the radial vector field `y ↦ k ‖y‖ • y` vanishes at the origin when the
topological support of `k` lies in `(0, ∞)`. -/
private theorem fderiv_comp_norm_smul_self_zero (hks : tsupport k ⊆ Ioi 0) :
    fderiv ℝ (fun y : E ↦ k ‖y‖ • y) 0 = 0 := by
  rw [(eventuallyEq_zero_comp_norm_smul_self hks).fderiv_eq, fderiv_zero, Pi.zero_apply]

/-- The radial vector field `z ↦ k ‖z‖ • z` has bounded derivative when `k` is `C¹` with compact
support. -/
theorem ContDiff.exists_norm_fderiv_comp_norm_smul_self_le (hk : ContDiff ℝ 1 k)
    (hkc : HasCompactSupport k) :
    ∃ C, ∀ z : E, ‖fderiv ℝ (fun y : E ↦ k ‖y‖ • y) z‖ ≤ C := by
  obtain ⟨A, hA⟩ := hkc.exists_bound_of_continuous hk.continuous
  obtain ⟨B, hB⟩ := (hkc.deriv.mul_right (f' := fun t ↦ t)).exists_bound_of_continuous
    ((hk.continuous_deriv le_rfl).mul continuous_id)
  refine ⟨A + B, fun z ↦ ?_⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases eq_or_ne z 0 with rfl | hz
  · -- At the origin, `‖k ‖y‖ • y‖ ≤ A * ‖y‖` bounds the derivative by `A`.
    refine (norm_fderiv_le_of_lip' ℝ hA0 (.of_forall fun y ↦ ?_)).trans
      (le_add_of_nonneg_right hB0)
    rw [smul_zero, sub_zero, sub_zero, norm_smul]
    exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg y)
  have hle : ‖fderiv ℝ (fun y : E ↦ ‖y‖) z‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E)) (x₀ := z)
  rw [((hk.differentiable one_ne_zero ‖z‖).hasFDerivAt_comp_norm_smul_self hz).fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_smul_le _ _).trans ?_
    calc ‖k ‖z‖‖ * ‖ContinuousLinearMap.id ℝ E‖ ≤ A * 1 := by
          gcongr
          exacts [hA _, ContinuousLinearMap.norm_id_le]
      _ = A := mul_one A
  · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
    calc ‖deriv k ‖z‖‖ * ‖fderiv ℝ (‖·‖) z‖ * ‖z‖ ≤ ‖deriv k ‖z‖‖ * 1 * ‖z‖ := by gcongr
      _ = ‖deriv k ‖z‖ * ‖z‖‖ := by simp
      _ ≤ B := hB ‖z‖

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
  · -- Both sides vanish at the origin.
    rw [fderiv_comp_norm_smul_self_zero hks, norm_zero,
      Function.notMem_support.1 fun h ↦ (lt_irrefl 0) (hks (subset_tsupport k h))]
    simp
  have hn : DifferentiableAt ℝ (‖·‖) x :=
    (contDiffAt_norm (n := 1) ℝ hx).differentiableAt one_ne_zero
  rw [((hk.differentiable (by simp) ‖x‖).hasFDerivAt_comp_norm_smul_self hx).fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, ContinuousLinearMap.coe_id, LinearMap.trace_id, ContinuousLinearMap.coe_smulRight,
    LinearMap.trace_smulRight, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    DifferentiableAt.fderiv_norm_self hn, smul_eq_mul]
  ring

end TauCeti
