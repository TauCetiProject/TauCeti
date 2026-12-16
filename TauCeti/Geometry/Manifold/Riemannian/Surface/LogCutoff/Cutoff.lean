/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Radial
public import TauCeti.Geometry.Manifold.Riemannian.Surface.LogCutoff.Profile

/-!
# The logarithmic cutoff at the centre of a normal ball

Let `p` be the centre of a native normal ball of radius `R` and let `0 < 2ε ≤ δ < R`. The
logarithmic cutoff `χ_ε = ψ_ε (d(p, ·))`, with `ψ_ε = logCutoffProfile ε δ`, is a smooth
function with values in `[0, 1]`. It vanishes on the closed `ε`-ball about `p` and equals `1`
outside the open `δ`-ball. Since distance from the centre has a unit gradient on the punctured
normal ball, the gradient of `χ_ε` has norm `ψ_ε' (d(p, ·))` there. On the constant inner
and outer regions both derivatives vanish, giving the same identity everywhere. These regions
localize the Dirichlet energy to the transition annulus, where its density is the square of the
scalar profile derivative. Smoothness and the norm identity are instances of the general facts
about radial functions in `Geodesic.Gauss.Radial`.

## Main results

* `TauCeti.Manifold.IsNormalDomain.contMDiff_logCutoffProfile_dist`: `χ_ε` is smooth.
* `TauCeti.Manifold.IsNormalDomain.norm_mgradient_logCutoffProfile_dist`:
  `|grad χ_ε| = ψ_ε' ∘ d(p, ·)`.

## References

* Adapted from Giada Franz's formalization in
  [ColdingMinicozziTheory at commit bd800bbe](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/bd800bbeea7e67e3f9a40a82d7f01b6eb45d71e9).

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 6, for the
  distance from the centre of a normal ball.
-/

public noncomputable section

open Bundle Filter Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {M : Type*} [MetricSpace M] {p : M} {ε δ R : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [IsRiemannianManifold I M] {U : Set (TangentSpace I p)}

/-- The logarithmic cutoff `ψ_ε (d(p, ·))` centred at `p` in a normal ball of radius `R > δ`
is smooth. -/
theorem IsNormalDomain.contMDiff_logCutoffProfile_dist
    (h : IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R))
    (hε : 0 < ε) (hεδ : 2 * ε ≤ δ) (hδR : δ < R) :
    ContMDiff I 𝓘(ℝ) ∞ (logCutoffProfile ε δ ∘ (fun x ↦ dist p x)) :=
  h.contMDiff_comp_dist_of_eqOn subset_rfl
    (contDiff_logCutoffProfile (by linarith : δ ≠ 0)) hε hδR
    (fun _ hr ↦ logCutoffProfile_eq_zero_of_le hεδ hr)
    (fun _ hr ↦ logCutoffProfile_eq_one_of_ge hε hεδ hr)

/-- For the logarithmic cutoff centred at `p` with `0 < 2ε ≤ δ < R`, the gradient norm at any
`x : M` equals `ψ_ε' (d(p, x))`. -/
theorem IsNormalDomain.norm_mgradient_logCutoffProfile_dist
    (h : IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R))
    (hε : 0 < ε) (hεδ : 2 * ε ≤ δ) (hδR : δ < R) (x : M) :
    ‖mgradient I (logCutoffProfile ε δ ∘ (fun y ↦ dist p y)) x‖ =
      deriv (logCutoffProfile ε δ) (dist p x) := by
  rw [h.norm_mgradient_comp_dist_of_eqOn subset_rfl
    ((contDiff_logCutoffProfile (by linarith : δ ≠ 0)).differentiable (by simp)) hε hδR
    (fun _ hr ↦ logCutoffProfile_eq_zero_of_le hεδ hr)
    (fun _ hr ↦ logCutoffProfile_eq_one_of_ge hε hεδ hr),
    abs_of_nonneg (deriv_logCutoffProfile_nonneg hε hεδ _)]

/-- The gradient of the logarithmic cutoff vanishes on the closed inner ball, including its
boundary sphere. -/
theorem IsNormalDomain.mgradient_logCutoffProfile_dist_eq_zero_of_mem_closedBall
    (h : IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R))
    (hε : 0 < ε) (hεδ : 2 * ε ≤ δ) (hδR : δ < R) {x : M} (hx : x ∈ closedBall p ε) :
    mgradient I (logCutoffProfile ε δ ∘ (fun y ↦ dist p y)) x = 0 := by
  rw [← norm_eq_zero, h.norm_mgradient_logCutoffProfile_dist hε hεδ hδR,
    deriv_logCutoffProfile_eq_zero_of_le hεδ (mem_closedBall'.1 hx)]

/-- The gradient of the logarithmic cutoff vanishes outside the open outer ball, including its
boundary sphere. -/
theorem IsNormalDomain.mgradient_logCutoffProfile_dist_eq_zero_of_notMem_ball
    (h : IsNormalDomain I M p (Metric.ball (0 : TangentSpace I p) R))
    (hε : 0 < ε) (hεδ : 2 * ε ≤ δ) (hδR : δ < R) {x : M} (hx : x ∉ Metric.ball p δ) :
    mgradient I (logCutoffProfile ε δ ∘ (fun y ↦ dist p y)) x = 0 := by
  rw [← norm_eq_zero, h.norm_mgradient_logCutoffProfile_dist hε hεδ hδR,
    deriv_logCutoffProfile_eq_zero_of_ge hε hεδ (not_lt.1 (mt mem_ball'.2 hx))]

end TauCeti.Manifold
