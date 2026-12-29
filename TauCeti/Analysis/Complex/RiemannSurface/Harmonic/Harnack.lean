/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Harmonic.Basic
import TauCeti.Analysis.PDE.Harnack.Basic
import TauCeti.Topology.Compactness.LocalComparison
import TauCeti.Topology.OpenPartialHomeomorph.ClosedBall
import TauCeti.Topology.OpenPartialHomeomorph.Ball

/-!
# Harnack's inequality for harmonic functions on Riemann surfaces

A nonnegative harmonic function on a Riemann surface satisfies Harnack's inequality on every
compact subset of a preconnected open set: there is a constant `C`, depending only on the compact
set and the open set, comparing any two values of the function on it.

The compact-set inequality `IsCompact.harnack_inequality_riemannSurface` follows from the local
Harnack estimate `InnerProductSpace.HarmonicOnNhd.le_three_pow_mul_of_nonneg` of
`TauCeti.Analysis.PDE.Harnack.Basic` applied in charts to the chart representatives
`TauCeti.RiemannSurface.harmonicOnNhd_comp_symm` (see `exists_local_harnack`), together with
propagation over a preconnected set by `IsPreconnected.exists_forall_le_mul_of_locally`.

## Main declarations

* `IsCompact.harnack_inequality_riemannSurface`: the global Harnack inequality on a compact
  subset of a preconnected open set of a Riemann surface.

## References

* L. C. Evans, *Partial Differential Equations*, Chapter 2, Section 2.2, Theorem 11.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 2.5.
-/

public section

noncomputable section

open Filter Function IsManifold Metric Set Topology

open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {f : X → ℝ} {U : Set X}

/-! ### The global Harnack inequality -/

/-- Local Harnack estimate: at every point `a` and every neighbourhood `U` of `a`, a coordinate
ball around `a` gives a common constant comparing all nonnegative harmonic functions on `U` at `a`
and at points of a smaller coordinate ball. -/
private theorem exists_local_harnack [IsManifold 𝓘(ℂ) 1 X]
    {U : Set X} {a : X} (hU : U ∈ 𝓝 a) :
    ∃ V ∈ 𝓝[U] a, ∃ C : ℝ, 0 < C ∧
      ∀ f : X → ℝ, HarmonicOnNhd f U → (∀ z ∈ U, 0 ≤ f z) →
        ∀ z ∈ V, f z ≤ C * f a ∧ f a ≤ C * f z := by
  set e := chartAt ℂ a
  have hae : a ∈ e.source := mem_chart_source ℂ a
  have he : e ∈ maximalAtlas 𝓘(ℂ) 1 X := chart_mem_maximalAtlas a
  -- A radius `R > 0` such that the closed coordinate ball of radius `R` about `e a` lies in the
  -- chart target and is mapped back into `U`.
  obtain ⟨R, hR, hballR, hclU, -⟩ :=
    e.exists_symm_image_closedBall_subset hae hU
  -- Use the ball of radius `R / 4`, on which the local Harnack factor is `3 ^ finrank ℝ ℂ`.
  set r : ℝ := R / 4 with hr_def
  have hr : 0 < r := by rw [hr_def]; exact div_pos hR (by norm_num)
  have h4r : 4 * r = R := by rw [hr_def]; ring
  let V : Set X := e.chartBall a r
  have hV_nhds : V ∈ 𝓝 a :=
    (e.isOpen_chartBall a r).mem_nhds (e.mem_chartBall_self hae hr)
  refine ⟨V, nhdsWithin_le_nhds hV_nhds, 3 ^ Module.finrank ℝ ℂ, by positivity, ?_⟩
  intro f hf hnonneg z hz
  have hz_mem : z ∈ e.source ∧ e z ∈ Metric.ball (e a) r := by
    simpa only [V, OpenPartialHomeomorph.mem_chartBall] using hz
  have hball4 : Metric.ball (e a) (4 * r) ⊆ e.target := by
    rw [h4r]
    exact Metric.ball_subset_closedBall.trans hballR
  have hmap4 : MapsTo e.symm (Metric.ball (e a) (4 * r)) U := by
    rw [h4r]
    intro w hw
    exact hclU ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
  have hnonneg' : ∀ w ∈ Metric.ball (e a) (4 * r), 0 ≤ f (e.symm w) :=
    fun w hw => hnonneg _ (hmap4 hw)
  have hu := harmonicOnNhd_comp_symm (f := f) (U := U) he hf hball4 hmap4
  have h₁ := hu.le_three_pow_mul_of_nonneg hnonneg' hz_mem.2 (Metric.mem_ball_self hr)
  have h₂ := hu.le_three_pow_mul_of_nonneg hnonneg' (Metric.mem_ball_self hr) hz_mem.2
  simp only [Function.comp_apply] at h₁ h₂
  rw [e.left_inv hz_mem.1, e.left_inv hae] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **Global Harnack inequality on a Riemann surface.** Let `K` be a compact subset of a
preconnected open set `U` of a Riemann surface. There is a constant `C`, depending only on `K`
and `U`, such that every function `f : X → ℝ` harmonic and nonnegative on `U` satisfies
`f x ≤ C * f y` for all `x, y ∈ K`; that is, `sup_K f ≤ C * inf_K f`. -/
theorem _root_.IsCompact.harnack_inequality_riemannSurface [IsManifold 𝓘(ℂ) 1 X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hUc : IsPreconnected U) (hKU : K ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ f : X → ℝ, HarmonicOnNhd f U → (∀ z ∈ U, 0 ≤ f z) →
      ∀ x ∈ K, ∀ y ∈ K, f x ≤ C * f y := by
  let F := {f : X → ℝ // HarmonicOnNhd f U ∧ ∀ z ∈ U, 0 ≤ f z}
  have hloc : ∀ a ∈ U, ∃ V ∈ 𝓝[U] a, ∃ C : ℝ, 0 < C ∧
      ∀ f : F, ∀ z ∈ V, f.val z ≤ C * f.val a ∧ f.val a ≤ C * f.val z := by
    intro a ha
    obtain ⟨V, hV, C, hC, h⟩ := exists_local_harnack (hU.mem_nhds ha)
    exact ⟨V, hV, C, hC, fun f z hz => h f.val f.property.1 f.property.2 z hz⟩
  obtain ⟨C, hC, h⟩ := hUc.exists_forall_le_mul_of_locally (R := ℝ)
    (u := fun f : F => f.val) hK hKU
    (fun f x hx => f.property.2 x (hKU hx)) hloc
  exact ⟨C, zero_le_one.trans hC, fun f hf h0 x hx y hy => h ⟨f, hf, h0⟩ x hx y hy⟩

end TauCeti.RiemannSurface
