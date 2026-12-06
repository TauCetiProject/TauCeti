/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Surface.LogCutoff.Profile
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# The logarithmic cutoff at the centre of a normal ball

Let `p` be the centre of a native normal ball of radius `R` and let `0 < 2ε ≤ δ < R`. The
logarithmic cutoff `χ_ε = ψ_ε (d(p, ·))`, with `ψ_ε = logCutoffProfile ε δ`, is a smooth
function with values in `[0, 1]`. It vanishes on the closed `ε`-ball about `p` and equals `1`
outside the open `δ`-ball. Since distance from the centre has a unit gradient on the punctured
normal ball, the gradient of `χ_ε` has norm `ψ_ε' (d(p, ·))` everywhere.

## Main results

* `TauCeti.Manifold.IsNormalDomain.contMDiff_logCutoff`: `χ_ε` is smooth.
* `TauCeti.Manifold.IsNormalDomain.norm_mgradient_logCutoff`: `|grad χ_ε| = ψ_ε' ∘ d(p, ·)`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 6, for the
  distance from the centre of a normal ball.
-/

public noncomputable section

open Bundle Filter Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {M : Type*} [MetricSpace M] {p : M} {ε δ : ℝ}

section Values

variable (hε : 0 < ε) (hεδ : 2 * ε ≤ δ)
include hεδ

/-- The logarithmic cutoff vanishes on the closed `ε`-ball about its centre. -/
theorem logCutoffProfile_dist_eq_zero {x : M} (hx : x ∈ closedBall p ε) :
    logCutoffProfile ε δ (dist p x) = 0 :=
  logCutoffProfile_eq_zero_of_le hεδ (mem_closedBall'.1 hx)

include hε in
/-- The logarithmic cutoff equals `1` outside the open `δ`-ball about its centre. -/
theorem logCutoffProfile_dist_eq_one {x : M} (hx : x ∉ Metric.ball p δ) :
    logCutoffProfile ε δ (dist p x) = 1 :=
  logCutoffProfile_eq_one_of_ge hε hεδ (not_lt.1 (mt mem_ball'.2 hx))

include hε in
/-- The logarithmic cutoff takes values in the unit interval. -/
theorem logCutoffProfile_dist_mem_Icc (x : M) :
    logCutoffProfile ε δ (dist p x) ∈ Icc (0 : ℝ) 1 :=
  ⟨logCutoffProfile_nonneg hε hεδ _, logCutoffProfile_le_one hε hεδ _⟩

end Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mgradient_eq_zero_of_eventuallyEq_const {f : M → ℝ} {x : M} {c : ℝ}
    (hf : f =ᶠ[𝓝 x] fun _ ↦ c) : mgradient I f x = 0 := by
  rw [mgradient_def, hf.mvfderiv_eq, ← mgradient_def, mgradient_const]
  rfl

variable [I.Boundaryless] [IsRiemannianManifold I M] {R : ℝ}

/-- The logarithmic cutoff `ψ_ε (d(p, ·))` at the centre of a normal ball of radius `R > δ` is
smooth. -/
theorem IsNormalDomain.contMDiff_logCutoff
    (h : IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R))
    (hε : 0 < ε) (hεδ : 2 * ε ≤ δ) (hδR : δ < R) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ logCutoffProfile ε δ (dist p x)) := by
  intro x
  rcases lt_or_ge (dist p x) ε with hx | hx
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.2 hx)] with y hy
    exact logCutoffProfile_eq_zero_of_le hεδ (mem_ball'.1 hy).le
  rcases lt_or_ge δ (dist p x) with hx' | hx'
  · apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isOpen_lt continuous_const (continuous_const.dist continuous_id)
      |>.mem_nhds hx'] with y hy
    exact logCutoffProfile_eq_one_of_ge hε hεδ (le_of_lt hy)
  have hxR : x ∈ Metric.ball p R := mem_ball'.2 (hx'.trans_lt hδR)
  have hne : x ≠ p := by
    rintro rfl
    rw [dist_self] at hx
    exact hε.not_ge hx
  exact (contDiff_logCutoffProfile (ε := ε) (by linarith : δ ≠ 0)).contMDiff.contMDiffAt.comp x
    (h.contMDiffAt_dist subset_rfl hxR hne)

/-- The gradient of the logarithmic cutoff at the centre of a normal ball of radius `R > δ` has
norm `ψ_ε' (d(p, ·))` everywhere. -/
theorem IsNormalDomain.norm_mgradient_logCutoff
    (h : IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R))
    (hε : 0 < ε) (hεδ : 2 * ε ≤ δ) (hδR : δ < R) (x : M) :
    ‖mgradient I (fun y ↦ logCutoffProfile ε δ (dist p y)) x‖ =
      deriv (logCutoffProfile ε δ) (dist p x) := by
  rcases lt_or_ge (dist p x) ε with hx | hx
  · rw [deriv_logCutoffProfile_eq_zero_of_le hεδ hx.le, norm_eq_zero]
    apply mgradient_eq_zero_of_eventuallyEq_const (c := 0)
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.2 hx)] with y hy
    exact logCutoffProfile_eq_zero_of_le hεδ (mem_ball'.1 hy).le
  rcases lt_or_ge δ (dist p x) with hx' | hx'
  · rw [deriv_logCutoffProfile_eq_zero_of_ge hε hεδ hx'.le, norm_eq_zero]
    apply mgradient_eq_zero_of_eventuallyEq_const (c := 1)
    filter_upwards [isOpen_lt continuous_const (continuous_const.dist continuous_id)
      |>.mem_nhds hx'] with y hy
    exact logCutoffProfile_eq_one_of_ge hε hεδ (le_of_lt hy)
  have hxR : x ∈ Metric.ball p R := mem_ball'.2 (hx'.trans_lt hδR)
  have hne : x ≠ p := by
    rintro rfl
    rw [dist_self] at hx
    exact hε.not_ge hx
  have hd := (h.contMDiffAt_dist subset_rfl hxR hne).mdifferentiableAt (by simp)
  have hψ := (contDiff_logCutoffProfile (ε := ε) (by linarith : δ ≠ 0)).differentiable
    (by simp) (dist p x)
  rw [show (fun y ↦ logCutoffProfile ε δ (dist p y)) =
      logCutoffProfile ε δ ∘ fun y ↦ dist p y from rfl, mgradient_comp_deriv hψ hd,
    norm_smul, h.norm_mgradient_dist subset_rfl hxR hne, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (deriv_logCutoffProfile_nonneg hε hεδ _)]

end TauCeti.Manifold
