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

* `TauCeti.Manifold.IsNormalDomain.contMDiff_comp_dist_of_eqOn`: `ψ (d(p, ·))` is `C^n` if `ψ` is.
* `TauCeti.Manifold.IsNormalDomain.contMDiff_comp_dist_sq`: `G(d(p, ·)²)` is smooth on the whole
  manifold when `G` vanishes past a radius inside the normal ball.
* `TauCeti.Manifold.IsNormalDomain.norm_mgradient_comp_dist_of_eqOn`:
  `|grad (ψ ∘ d(p, ·))| = |ψ' ∘ d(p, ·)|` for differentiable `ψ`.
* `TauCeti.Manifold.IsNormalDomain.norm_mgradient_dist_sq`: `|grad d(p, ·)²| = 2 d(p, ·)` on a
  normal ball.

## References

* Generalized from Giada Franz's logarithmic cutoff in ColdingMinicozziTheory at `bd800bbeea7e`.
  https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/bd800bbeea7e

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

/-- A `C^n` radial profile constant below a positive inner radius and above an outer radius
strictly inside a normal ball gives a `C^n` function on the whole manifold. -/
theorem IsNormalDomain.contMDiff_comp_dist_of_eqOn
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
    {n : ℕ∞} {ψ : ℝ → ℝ} {a b : ℝ} (hψ : ContDiff ℝ n ψ) (hε : 0 < ε) (hδR : δ < R)
    (hψε : EqOn ψ (fun _ ↦ a) (Iic ε)) (hψδ : EqOn ψ (fun _ ↦ b) (Ici δ)) :
    ContMDiff I 𝓘(ℝ) n (ψ ∘ (fun x ↦ dist p x)) := by
  intro x
  rcases radialCutoff_cases (p := p) hε hδR hψε hψδ x with ⟨c, heq, -⟩ | ⟨hxR, hne⟩
  · exact contMDiffAt_const.congr_of_eventuallyEq heq
  · exact hψ.contMDiff.contMDiffAt.comp x
      ((h.contMDiffAt_dist hU hxR hne).of_le (WithTop.coe_le_coe.2 le_top))

/-- A function `G (d(p, ·)²)` of the squared distance from the centre of a normal ball of radius
`R` is `C^n` on the whole manifold when `G` is `C^n` on `[0, ∞)` and vanishes on `[δ², ∞)` for
some `0 ≤ δ < R`. -/
theorem IsNormalDomain.contMDiff_comp_dist_sq {n : ℕ∞} {G : ℝ → ℝ}
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U) (hδ : 0 ≤ δ) (hδR : δ < R)
    (hG : ∀ t, 0 ≤ t → ContDiffAt ℝ n G t) (hG0 : ∀ t, δ ^ 2 ≤ t → G t = 0) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ G (dist p y ^ 2)) := by
  intro y
  rcases lt_or_ge (dist p y) R with hy | hy
  · have hd := (h.contMDiffOn_dist_sq hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.2 hy))
    exact ContMDiffAt.comp (f := fun y ↦ dist p y ^ 2) y
      (hG _ (by positivity)).contMDiffAt (hd.of_le (WithTop.coe_le_coe.2 le_top))
  · have hopen : IsOpen {y | δ < dist p y} :=
      isOpen_lt continuous_const (continuous_const.dist continuous_id)
    refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (hδR.trans_le hy)] with z (hz : δ < dist p z)
    exact hG0 _ (pow_le_pow_left₀ hδ hz.le 2)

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

/-- The gradient of the squared distance from the centre of a normal ball has norm twice the
distance. -/
theorem IsNormalDomain.norm_mgradient_dist_sq {q : M} (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 R ⊆ U) (hq : q ∈ Metric.ball p R) :
    ‖mgradient I (fun x ↦ dist p x ^ 2) q‖ = 2 * dist p q := by
  rcases eq_or_ne q p with rfl | hne
  · simp
  have hd := (h.contMDiffAt_dist hU hq hne).mdifferentiableAt (by simp)
  have hcomp : (fun x ↦ dist p x ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ fun x ↦ dist p x := rfl
  rw [hcomp, mgradient_comp_deriv (differentiableAt_pow 2) hd, norm_smul,
    h.norm_mgradient_dist hU hq hne]
  simp

end TauCeti.Manifold
