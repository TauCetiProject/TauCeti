/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Topology.MetricSpace.Busemann.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance.LaplacianComparison
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SquaredDistance
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.Order.Compact

/-!
# Busemann comparison under nonnegative Ricci curvature

For an isometric ray `γ` in a complete boundaryless Riemannian manifold with nonnegative
Ricci curvature, the Busemann function satisfies two comparison results:

* If `K` is compact, `φ` is continuous on `K` and `C²` in its interior, `Δφ < 0` in the
  interior, and `busemann γ ≤ φ` on `K \ interior K`, then `busemann γ ≤ φ`
  on `K`.
* If `φ` is `C²` at `x` and `busemann γ - φ` has a local maximum at `x`, then
  `0 ≤ Δφ x`.

These express subharmonicity in the test-function sense, as used in the splitting theorem.
The proof uses distance Laplacian comparison for Busemann approximants whose poles escape
each compact set.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 2.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Filter Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {γ : Ici (0 : ℝ) → M}

private theorem laplaceBeltrami_neg_le_of_isLocalMax_busemannApprox_sub
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      0 ≤ (leviCivitaConnection I M).ricciTensor y v v)
    {t : Ici (0 : ℝ)} {x : M} (htx : γ t ≠ x) {φ : M → ℝ}
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hmax : IsLocalMax (busemannApprox γ t - φ) x) :
    -laplaceBeltrami I φ x ≤ ((Module.finrank ℝ E : ℝ) - 1) / dist (γ t) x := by
  let c : ℝ := φ x + dist (γ t) x
  let g (y : M) := c - φ y
  have hg : ContMDiffAt I 𝓘(ℝ) 2 g x := contMDiffAt_const.sub hφ
  have heq : g x = dist (γ t) x := by simp [g, c]
  have hle : ∀ᶠ y in 𝓝 x, g y ≤ dist (γ t) y := by
    filter_upwards [hmax] with y hy
    simp only [Pi.sub_apply, busemannApprox_apply] at hy
    dsimp only [g, c]
    linarith only [hy]
  have hΔ : laplaceBeltrami I g x = -laplaceBeltrami I φ x := by
    simpa only [g, sub_eq_neg_add, Pi.neg_apply] using
      (I.laplaceBeltrami_add_const (-φ) c x).trans
        (I.laplaceBeltrami_neg_of_mdifferentiableAt_mgradient (mdifferentiableAt_mgradient hφ))
  rw [← hΔ]
  exact laplaceBeltrami_le_of_touching_dist_from_below htx hRic hg heq hle

/-- Under nonnegative Ricci curvature, the Busemann function of an isometric ray lies below a
test on a compact set `K` if it lies below the test on `K \ interior K`. The test must be
continuous on `K` and `C²` with uniformly negative Laplacian in its interior. -/
private theorem busemann_le_on_compact_of_laplaceBeltrami_le_neg (hγ : Isometry γ)
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      0 ≤ (leviCivitaConnection I M).ricciTensor y v v)
    {K : Set M} (hK : IsCompact K) {φ : M → ℝ} (hφc : ContinuousOn φ K)
    (hφ : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 φ x)
    {ε : ℝ} (hε : 0 < ε) (hΔ : ∀ x ∈ interior K, laplaceBeltrami I φ x ≤ -ε)
    (hboundary : ∀ x ∈ K, x ∉ interior K → busemann γ x ≤ φ x) :
    ∀ x ∈ K, busemann γ x ≤ φ x := by
  intro x hx
  by_contra! hpos
  let n : ℝ := Module.finrank ℝ E
  let R := (|n - 1| + 1) / ε
  have hR : 0 < R := div_pos (by positivity) hε
  let o : Ici (0 : ℝ) := ⟨0, le_rfl⟩
  have hγ_top : Tendsto γ atTop (Bornology.cobounded M) := by
    apply (Metric.tendsto_dist_right_atTop_iff (γ o)).1
    have hv : Tendsto ((↑) : Ici (0 : ℝ) → ℝ) atTop atTop := (map_val_Ici_atTop _).le
    refine hv.congr fun t ↦ ?_
    simpa only [hγ.dist_eq, Subtype.dist_eq, Real.dist_eq, o, sub_zero] using
      (abs_of_nonneg t.property).symm
  have hKc : Kᶜ ∈ Bornology.cobounded M := hK.isBounded
  have hfar := ((Metric.tendsto_closedBall_cobounded_smallSets (X := M) R).comp hγ_top).eventually
    (Filter.eventually_smallSets_subset.2 hKc)
  obtain ⟨t, ht, htR⟩ := (((tendsto_busemannApprox hγ x).eventually (lt_mem_nhds hpos)).and
    hfar).exists
  have hnot : ∀ ⦃y⦄, y ∈ interior K → ¬ IsLocalMax (busemannApprox γ t - φ) y := by
    intro y hy hloc
    have hyR : R ≤ dist (γ t) y :=
      (lt_of_not_ge fun h ↦ htR (Metric.mem_closedBall'.2 h) (interior_subset hy)).le
    have hypos := hR.trans_le hyR
    have htest := laplaceBeltrami_neg_le_of_isLocalMax_busemannApprox_sub hRic
      (dist_pos.mp hypos) (hφ y hy) hloc
    have herr := (le_div_iff₀ hypos).mp htest
    have herr' := mul_le_mul_of_nonneg_right (neg_le_neg (hΔ y hy)) hypos.le
    have hgap := mul_le_mul_of_nonneg_left hyR hε.le
    have hRε : ε * R = |n - 1| + 1 := by dsimp only [R]; field_simp
    rw [hRε] at hgap
    dsimp only [n] at hgap
    linarith only [herr, herr', hgap, le_abs_self (n - 1)]
  obtain ⟨y, hy, hmax⟩ := hK.exists_mem_frontier_isMaxOn_of_forall_mem_interior_not_isLocalMax
    ⟨x, hx⟩ ((lipschitzWith_busemannApprox γ t).continuous.continuousOn.sub hφc) hnot
  have hle := (busemannApprox_le_busemann hγ t y).trans
    (hboundary y (hK.isClosed.frontier_subset hy) (show y ∉ interior K from hy.2))
  exact ((sub_pos.mpr ht).trans_le (hmax hx)).not_ge (sub_nonpos.mpr hle)

/-- At a local maximum of the Busemann function of an isometric ray minus a `C²` test,
the test has nonnegative Laplacian if the ambient Ricci curvature is nonnegative. -/
theorem laplaceBeltrami_nonneg_of_isLocalMax_busemann_sub (hγ : Isometry γ)
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      0 ≤ (leviCivitaConnection I M).ricciTensor y v v) {x : M} {φ : M → ℝ}
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hmax : IsLocalMax (busemann γ - φ) x) :
    0 ≤ laplaceBeltrami I φ x := by
  by_contra! hneg
  let d (y : M) := (dist x y ^ 2) ^ 2
  let f := φ + d
  have hd : ContMDiffAt I 𝓘(ℝ) 2 d x := ((contMDiffAt_dist_sq_self x).of_le (by simp)).pow 2
  have hf : ContMDiffAt I 𝓘(ℝ) 2 f x := hφ.add hd
  have hΔ : laplaceBeltrami I f x < 0 := by
    have heq : d = (fun y ↦ dist x y ^ 4) := by
      funext y
      dsimp [d]
      ring
    -- Unfold `f` to put the sum in the form used by Laplacian additivity.
    change laplaceBeltrami I (φ + d) x < 0
    rw [laplaceBeltrami_add_of_contMDiffAt I hφ hd, heq, laplaceBeltrami_dist_pow_four_self,
      add_zero]
    exact hneg
  let ε := -(laplaceBeltrami I f x) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hΔ]
  have hnear : ∀ᶠ y in 𝓝 x, laplaceBeltrami I f y < -ε :=
    (continuousAt_laplaceBeltrami hf).eventually
      (gt_mem_nhds (show laplaceBeltrami I f x < -ε by dsimp [ε]; linarith only [hΔ]))
  have hsmooth := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hnear.and (hsmooth.and hmax))
  let c := busemann γ x - φ x - (r ^ 2) ^ 2
  let g (y : M) := f y + c
  have : ProperSpace M := properSpace_of_completeSpace I
  have hsign (y : M) (hy : y ∈ closedBall x r) : laplaceBeltrami I g y ≤ -ε := by
    simpa only [g, I.laplaceBeltrami_add_const] using (hball hy).1.le
  have hboundary (y : M) (hy : y ∈ closedBall x r) (hyi : y ∉ interior (closedBall x r)) :
      busemann γ y ≤ g y := by
    have hdist : dist x y = r := by
      exact le_antisymm (Metric.mem_closedBall'.mp hy)
        (le_of_not_gt fun h ↦ hyi (ball_subset_interior_closedBall (Metric.mem_ball'.mpr h)))
    have hymax := (hball hy).2.2
    simp only [Pi.sub_apply] at hymax
    dsimp only [g, f, d, c, Pi.add_apply]
    rw [hdist]
    linarith only [hymax]
  have h := busemann_le_on_compact_of_laplaceBeltrami_le_neg (φ := g) hγ hRic
    (isCompact_closedBall x r)
    (fun y hy ↦ ((hball hy).2.1.add contMDiffAt_const).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hball (interior_subset hy)).2.1.add contMDiffAt_const)
    hε (fun y hy ↦ hsign y (interior_subset hy)) hboundary x (mem_closedBall_self hr.le)
  have hquartic : 0 < (r ^ 2) ^ 2 := by positivity
  simp only [g, f, d, Pi.add_apply, dist_self, zero_pow two_ne_zero, add_zero, c] at h
  linarith only [h, hquartic]

/-- Under nonnegative Ricci curvature, the Busemann function of an isometric ray stays below a
continuous test on a compact set if it lies below the test on the boundary and the test is `C²`
with negative Laplacian throughout the interior. -/
theorem busemann_le_on_compact_of_laplaceBeltrami_neg (hγ : Isometry γ)
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      0 ≤ (leviCivitaConnection I M).ricciTensor y v v)
    {K : Set M} (hK : IsCompact K) {φ : M → ℝ} (hφc : ContinuousOn φ K)
    (hφ : ∀ x ∈ interior K, ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hΔ : ∀ x ∈ interior K, laplaceBeltrami I φ x < 0)
    (hboundary : ∀ x ∈ K, x ∉ interior K → busemann γ x ≤ φ x) :
    ∀ x ∈ K, busemann γ x ≤ φ x := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_mem_frontier_isMaxOn_of_forall_mem_interior_not_isLocalMax
    ⟨x, hx⟩ ((lipschitzWith_busemann hγ).continuous.continuousOn.sub hφc)
    (fun {y} hy hloc ↦ (hΔ y hy).not_ge
      (laplaceBeltrami_nonneg_of_isLocalMax_busemann_sub hγ hRic (hφ y hy) hloc))
  have hle := hboundary y (hK.isClosed.frontier_subset hy) (show y ∉ interior K from hy.2)
  exact sub_nonpos.mp ((hmax hx).trans (sub_nonpos.mpr hle))

end TauCeti.Manifold
