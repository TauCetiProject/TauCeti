/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Radial functions on a normal ball

Let `p` be the centre of a normal ball of radius `R`, and let `ψ : ℝ → ℝ` be constant on
`(-∞, ε]` and on `[δ, ∞)`, where `0 < ε` and `δ < R`. The radial function `ψ (d(p, ·))` is
locally constant off the closed annulus `ε ≤ d(p, ·) ≤ δ`, and on that annulus the distance from
`p` is smooth with unit gradient. Hence `ψ (d(p, ·))` inherits the smoothness of `ψ` on the whole
manifold, and its gradient has norm `|ψ' (d(p, ·))|` everywhere.

## Main results

* `TauCeti.Manifold.IsNormalDomain.contMDiff_comp_dist_of_eqOn`: `ψ (d(p, ·))` is smooth if `ψ` is.
* `TauCeti.Manifold.IsNormalDomain.norm_mgradient_comp_dist_of_eqOn`:
  `|grad (ψ ∘ d(p, ·))| = |ψ' ∘ d(p, ·)|` for differentiable `ψ`.

## References

* Generalized from the logarithmic cutoff in Giada Franz's formalization,
  [ColdingMinicozziTheory at commit bd800bbe](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/bd800bbeea7e67e3f9a40a82d7f01b6eb45d71e9).

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 6, for the
  distance from the centre of a normal ball.
-/

public noncomputable section

open Bundle Filter Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

section RadialCases

variable {M : Type*} [PseudoMetricSpace M] {p : M} {ε δ R : ℝ}

private theorem radialCutoff_cases {ψ : ℝ → ℝ} {a b : ℝ}
    (hε : 0 < ε) (hδR : δ < R)
    (hψε : EqOn ψ (fun _ ↦ a) (Iic ε)) (hψδ : EqOn ψ (fun _ ↦ b) (Ici δ)) (x : M) :
    (∃ c, (ψ ∘ (fun y ↦ dist p y)) =ᶠ[𝓝 x] (fun _ ↦ c) ∧
      deriv ψ (dist p x) = 0) ∨ (x ∈ Metric.ball p R ∧ x ≠ p) := by
  rcases lt_or_ge (dist p x) ε with hx | hx
  · have heq := hψε.eventuallyEq_of_mem (Iic_mem_nhds hx)
    exact Or.inl ⟨a, heq.comp_tendsto (continuous_const.dist continuous_id).continuousAt,
      heq.deriv_eq.trans (deriv_const _ _)⟩
  rcases lt_or_ge δ (dist p x) with hx' | hx'
  · have heq := hψδ.eventuallyEq_of_mem (Ici_mem_nhds hx')
    exact Or.inl ⟨b, heq.comp_tendsto (continuous_const.dist continuous_id).continuousAt,
      heq.deriv_eq.trans (deriv_const _ _)⟩
  refine Or.inr ⟨mem_ball'.2 (hx'.trans_lt hδR), ?_⟩
  rintro rfl
  rw [dist_self] at hx
  exact hε.not_ge hx

end RadialCases

variable {M : Type*} [MetricSpace M] {p : M} {ε δ R : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [IsRiemannianManifold I M] {U : Set (TangentSpace I p)}

/-- A smooth radial profile constant below a positive inner radius and above an outer radius
strictly inside a normal ball gives a smooth function on the whole manifold. -/
theorem IsNormalDomain.contMDiff_comp_dist_of_eqOn
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    {ψ : ℝ → ℝ} {a b : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hε : 0 < ε) (hδR : δ < R)
    (hψε : EqOn ψ (fun _ ↦ a) (Iic ε)) (hψδ : EqOn ψ (fun _ ↦ b) (Ici δ)) :
    ContMDiff I 𝓘(ℝ) ∞ (ψ ∘ (fun x ↦ dist p x)) := by
  intro x
  rcases radialCutoff_cases (p := p) hε hδR hψε hψδ x with ⟨c, heq, -⟩ | ⟨hxR, hne⟩
  · exact contMDiffAt_const.congr_of_eventuallyEq heq
  · exact hψ.contMDiff.contMDiffAt.comp x (h.contMDiffAt_dist hU hxR hne)

/-- For a differentiable profile constant on the inner and outer regions of a normal ball, the
gradient norm of its radial composition at any point is the absolute value of the profile
derivative. -/
theorem IsNormalDomain.norm_mgradient_comp_dist_of_eqOn
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    {ψ : ℝ → ℝ} {a b : ℝ} (hψ : Differentiable ℝ ψ) (hε : 0 < ε) (hδR : δ < R)
    (hψε : EqOn ψ (fun _ ↦ a) (Iic ε)) (hψδ : EqOn ψ (fun _ ↦ b) (Ici δ)) (x : M) :
    ‖mgradient I (ψ ∘ (fun y ↦ dist p y)) x‖ = |deriv ψ (dist p x)| := by
  rcases radialCutoff_cases (p := p) hε hδR hψε hψδ x with ⟨c, heq, hd⟩ | ⟨hxR, hne⟩
  · simp only [heq.mgradient_eq, mgradient_const, Pi.zero_apply, norm_zero, hd, abs_zero]
  · rw [mgradient_comp_deriv (hψ _)
      ((h.contMDiffAt_dist hU hxR hne).mdifferentiableAt (by simp)),
      norm_smul, h.norm_mgradient_dist hU hxR hne, mul_one, Real.norm_eq_abs]

end TauCeti.Manifold
