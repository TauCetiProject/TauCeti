/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Circle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.FixedLocus
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual

/-!
# Checks of the metric cone and of prescribed values on the circle

Genericity arguments for Riemannian metrics run over the open cone of positive-definite symmetric
sections, often restricted to the metrics with prescribed values on a closed set
(`Bundle.ContMDiffRiemannianMetric.fixedOn`). This file tests both on the metrics `a(θ) dθ²` of
the circle, the conformal rescalings `a • g` of its round metric `g = dθ²`
(`TauCeti.roundMetricCircleSmooth`) by positive smooth functions `a`
(`Bundle.ContMDiffRiemannianMetric.rescale`).

* **Positivity.** The factor `a = 1` gives the round metric itself
  (`Bundle.ContMDiffRiemannianMetric.rescale_one`), while `a = 0` gives no metric: no Riemannian
  metric of the circle has the vanishing form `0 • g` at any point
  (`TauCeti.Examples.CircleMetric.inner_ne_zero_smul_roundMetricCircleSmooth`).
* **A `C⁰` neighbourhood of `a = 1` gives metrics.** A smooth factor with `‖a - 1‖ < 1` in the
  supremum norm is positive everywhere, so `a • g` is a metric
  (`TauCeti.Examples.CircleMetric.exists_inner_eq_smul_of_norm_sub_one_lt`). Only the values of
  `a` enter, not its derivatives.
* **Prescribed values on a closed arc.** On the closed quarter arc `A` of the points with
  nonnegative real and imaginary parts (`TauCeti.Examples.CircleMetric.quarterArc`), the metric
  `a • g` equals `g` exactly when `a = 1` on `A`, the tangent lines being nonzero
  (`Bundle.ContMDiffRiemannianMetric.rescale_mem_fixedOn_iff`). This condition passes to pointwise,
  and in particular uniform, limits of the factors
  (`TauCeti.Examples.CircleMetric.rescale_mem_fixedOn_quarterArc_of_tendsto`), while the constant
  factor `a = 2` violates it
  (`TauCeti.Examples.CircleMetric.rescale_two_notMem_fixedOn_quarterArc`).
-/

public section

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace TauCeti.Examples.CircleMetric

/-- The closed quarter arc of the unit circle, of the points with nonnegative real and imaginary
parts. -/
def quarterArc : Set Circle := {z | 0 ≤ (z : ℂ).re ∧ 0 ≤ (z : ℂ).im}

/-- A point lies on the quarter arc exactly when its real and imaginary parts are nonnegative. -/
@[simp]
theorem mem_quarterArc {z : Circle} : z ∈ quarterArc ↔ 0 ≤ (z : ℂ).re ∧ 0 ≤ (z : ℂ).im :=
  Iff.rfl

/-- The point `1` lies on the quarter arc. -/
theorem one_mem_quarterArc : (1 : Circle) ∈ quarterArc := by
  simp

/-- The quarter arc is closed. -/
theorem isClosed_quarterArc : IsClosed quarterArc :=
  (isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtypeVal)).inter
    (isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtypeVal))

/-- **The factor `a = 0` gives no metric.** No Riemannian metric of the circle is the vanishing form
`0 • g` at any point, since a metric is positive on the nonzero tangent vectors. -/
theorem inner_ne_zero_smul_roundMetricCircleSmooth {n : ℕ∞ω}
    (h : ContMDiffRiemannianMetric (𝓡 1) n (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x)) (x : Circle) :
    h.inner x ≠ (0 : ℝ) • roundMetricCircleSmooth.inner x := by
  intro hx
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace (𝓡 1) x)
  have hpos := h.pos x v hv
  rw [hx] at hpos
  simp at hpos

/-- **A `C⁰` neighbourhood of `a = 1` gives metrics.** A smooth factor `a` on the circle with
`‖a - 1‖ < 1` in the supremum norm is positive everywhere, so `a(θ) dθ²` is a smooth Riemannian
metric of the circle. Only the values of `a` enter, not its derivatives. -/
theorem exists_inner_eq_smul_of_norm_sub_one_lt (a : C(Circle, ℝ))
    (ha : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ a) (h1 : ‖a - 1‖ < 1) :
    ∃ h : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Circle ↦ TangentSpace (𝓡 1) x),
      ∀ x, h.inner x = a x • roundMetricCircleSmooth.inner x := by
  have hpos (x : Circle) : 0 < a x := by
    have hx := ((a - 1).norm_coe_le_norm x).trans_lt h1
    rw [sub_apply, one_apply, Real.norm_eq_abs] at hx
    linarith [(abs_lt.1 hx).1]
  refine ⟨roundMetricCircleSmooth.rescale a ha hpos, fun x ↦ ?_⟩
  ext v w
  simp

/-- **Prescribed values pass to limits.** If positive smooth factors `aᵢ` equal to `1` on the
quarter arc converge pointwise, in particular uniformly, to a positive smooth factor `b`, then the
rescaled metric `b • g` is again equal to `g` on the arc. -/
theorem rescale_mem_fixedOn_quarterArc_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {a : ι → Circle → ℝ} {ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (a i)} {ha_pos : ∀ i x, 0 < a i x}
    {b : Circle → ℝ} {hb : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ b} {hb_pos : ∀ x, 0 < b x}
    (hfix : ∀ i, roundMetricCircleSmooth.rescale (a i) (ha i) (ha_pos i) ∈
      ContMDiffRiemannianMetric.fixedOn roundMetricCircleSmooth quarterArc)
    (hlim : ∀ x, Tendsto (fun i ↦ a i x) l (𝓝 (b x))) :
    roundMetricCircleSmooth.rescale b hb hb_pos ∈
      ContMDiffRiemannianMetric.fixedOn roundMetricCircleSmooth quarterArc := by
  simp only [ContMDiffRiemannianMetric.rescale_mem_fixedOn_iff _ fun _ _ ↦ inferInstance]
    at hfix ⊢
  intro x hx
  exact tendsto_nhds_unique (hlim x)
    (tendsto_const_nhds.congr fun i ↦ (hfix i x hx).symm)

/-- **The constant factor `a = 2` is not equal to `1` on the quarter arc**, so the metric `2 g`
does not have the prescribed values `g` there. -/
theorem rescale_two_notMem_fixedOn_quarterArc :
    roundMetricCircleSmooth.rescale (fun _ ↦ 2) contMDiff_const (fun _ ↦ two_pos) ∉
      ContMDiffRiemannianMetric.fixedOn roundMetricCircleSmooth quarterArc := by
  rw [ContMDiffRiemannianMetric.rescale_mem_fixedOn_iff _ fun _ _ ↦ inferInstance]
  exact fun h ↦ absurd (h 1 one_mem_quarterArc) (by norm_num)

end TauCeti.Examples.CircleMetric
