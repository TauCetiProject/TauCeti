/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PiecewisePath
import TauCeti.Geometry.Manifold.ContMDiff.Curve

/-!
# Smoothing the corners of a piecewise smooth path by a change of time

A piecewise `C^n` path `γ` on `[a, b]` becomes `C^n` after a change of time which stops at the
corners. More precisely, there is a smooth monotone function `θ : ℝ → ℝ` with values in `[a, b]`,
equal to `a` up to time `0` and to `b` from time `1` on, such that `γ ∘ θ` is `C^n` on all of `ℝ`
(`TauCeti.Manifold.IsPiecewiseContMDiffOn.exists_monotone_contMDiff_comp`). On one piece `[u, v]`
take `θ τ = u + smoothTransition τ * (v - u)`, and join the changes of time of consecutive pieces
with `TauCeti.curveConcat`.

The function `θ` is constant on some intervals, so it is not a change of parameter in the sense of
`TauCeti.Manifold.IsPiecewiseC1Reparam`, and `γ ∘ θ` has velocity zero at the corners. If the
one-sided velocities of `γ` lie in a set of tangent vectors which is closed under multiplication by
scalars, such as a distribution, then so do the velocities of `γ ∘ θ`
(`TauCeti.Manifold.IsPiecewiseC1CurveWithVelocityIn.curveVelocityLift_comp_mem`).

So statements about `C^n` paths which do not depend on the parametrization, for instance about
parallel transport, carry over to piecewise `C^n` paths.

## Main results

* `TauCeti.Manifold.IsPiecewiseContMDiffOn.exists_monotone_contMDiff_comp`: a piecewise `C^n` path
  is `C^n` after a smooth monotone change of time.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {a b : ℝ}

/-- **Smoothing the corners.** For a piecewise `C^n` path `γ` on `[a, b]` there is a smooth monotone
change of time `θ : ℝ → [a, b]`, running from `a` to `b` during `[0, 1]` and resting before and
after, such that `γ ∘ θ` is `C^n` on all of `ℝ`. -/
theorem IsPiecewiseContMDiffOn.exists_monotone_contMDiff_comp {n : ℕ∞}
    (h : IsPiecewiseContMDiffOn I n γ a b) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ Monotone θ ∧ (∀ τ ≤ 0, θ τ = a) ∧ (∀ τ, 1 ≤ τ → θ τ = b) ∧
      (∀ τ, θ τ ∈ Icc a b) ∧ ContMDiff 𝓘(ℝ, ℝ) I n (γ ∘ θ) := by
  -- A monotone function which starts at `a` and ends at `b` takes values in `[a, b]`.
  suffices hθ : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ Monotone θ ∧ (∀ τ ≤ 0, θ τ = a) ∧
      (∀ τ, 1 ≤ τ → θ τ = b) ∧ ContMDiff 𝓘(ℝ, ℝ) I n (γ ∘ θ) by
    obtain ⟨θ, hd, hm, h₀, h₁, hγ⟩ := hθ
    exact ⟨θ, hd, hm, h₀, h₁, fun τ ↦
      ⟨(h₀ _ (min_le_right τ 0)).symm.trans_le (hm (min_le_left τ 0)),
        (hm (le_max_left τ 1)).trans_eq (h₁ _ (le_max_right τ 1))⟩, hγ⟩
  refine h.induction_on (P := fun u v ↦ ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ Monotone θ ∧
    (∀ τ ≤ 0, θ τ = u) ∧ (∀ τ, 1 ≤ τ → θ τ = v) ∧ ContMDiff 𝓘(ℝ, ℝ) I n (γ ∘ θ))
    (fun u v huv hγ ↦ ?_) fun u v w _ _ h₁ h₂ ↦ ?_
  · -- On one piece, use a smooth transition from `u` to `v`.
    have huv' : 0 ≤ v - u := sub_nonneg.2 huv.le
    have hd (m : ℕ∞) : ContDiff ℝ m fun τ ↦ u + Real.smoothTransition τ * (v - u) :=
      contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
    have hmem (τ : ℝ) : u + Real.smoothTransition τ * (v - u) ∈ Icc u v :=
      ⟨le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg τ) huv'), by
        linarith [mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one τ) huv']⟩
    refine ⟨fun τ ↦ u + Real.smoothTransition τ * (v - u), hd ⊤, fun σ τ hστ ↦ ?_, fun τ hτ ↦ ?_,
      fun τ hτ ↦ ?_, hγ.comp_contMDiff (hd n).contMDiff hmem⟩
    · exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone hστ) huv')
    · simp [Real.smoothTransition.zero_of_nonpos hτ]
    · simp [Real.smoothTransition.one_of_one_le hτ]
  · -- Join the changes of time of two consecutive pieces, which both rest at `v`.
    obtain ⟨θ₁, hd₁, hm₁, hu₁, hv₁, hγ₁⟩ := h₁
    obtain ⟨θ₂, hd₂, hm₂, hv₂, hw₂, hγ₂⟩ := h₂
    refine ⟨curveConcat θ₁ θ₂, ?_, hm₁.curveConcat hm₂ hv₁ hv₂,
      fun τ hτ ↦ curveConcat_eq_of_nonpos hu₁ hτ, fun τ hτ ↦ curveConcat_eq_of_one_le hw₂ hτ, ?_⟩
    · exact contMDiff_iff_contDiff.1 (hd₁.contMDiff.curveConcat hd₂.contMDiff hv₁ hv₂)
    · rw [comp_curveConcat]
      exact hγ₁.curveConcat hγ₂ (y := γ v) (fun τ hτ ↦ congrArg γ (hv₁ τ hτ))
        fun τ hτ ↦ congrArg γ (hv₂ τ hτ)

end TauCeti.Manifold
