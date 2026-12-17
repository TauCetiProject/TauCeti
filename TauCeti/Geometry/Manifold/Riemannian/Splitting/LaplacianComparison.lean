/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance.LaplacianComparison
public import TauCeti.Topology.MetricSpace.Busemann.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance

/-!
# Busemann comparison under nonnegative Ricci curvature

Distance Laplacian comparison applies to an upper test of a Busemann approximant after
subtracting the test from the ray parameter. The comparison error tends to zero because
the pole escapes each compact set. The limiting Busemann function satisfies the smooth
upper test inequality.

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
  exact laplaceBeltrami_le_of_touching_dist htx hRic hg heq hle

omit [CompleteSpace M] in
private theorem eventually_dist_ge_on_compact (hγ : Isometry γ)
    {K : Set M} (hK : IsCompact K) (R : ℝ) :
    ∀ᶠ t in atTop, ∀ x ∈ K, R ≤ dist (γ t) x := by
  let o : Ici (0 : ℝ) := ⟨0, le_rfl⟩
  obtain ⟨B, hB⟩ := (hK.image (continuous_const.dist continuous_id :
    Continuous (dist (γ o)))).bddAbove
  let T : Ici (0 : ℝ) := ⟨max 0 (R + B), le_max_left _ _⟩
  filter_upwards [eventually_ge_atTop T] with t ht x hx
  have ht' : max 0 (R + B) ≤ (t : ℝ) := ht
  have hbound := busemannApprox_le_dist hγ t x
  rw [busemannApprox_apply] at hbound
  have hxB := hB (mem_image_of_mem _ hx)
  dsimp only [o] at hxB
  linarith only [le_max_right 0 (R + B), ht', hbound, hxB]

/-- A Busemann function cannot cross a test with uniformly negative Laplacian on a compact
set if it lies below the test at all points outside the interior. -/
theorem busemann_le_on_compact_of_laplaceBeltrami_le_neg (hγ : Isometry γ)
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      0 ≤ (leviCivitaConnection I M).ricciTensor y v v)
    {K : Set M} (hK : IsCompact K) {φ : M → ℝ} (hφ : ∀ x ∈ K, ContMDiffAt I 𝓘(ℝ) 2 φ x)
    {ε : ℝ} (hε : 0 < ε) (hΔ : ∀ x ∈ K, laplaceBeltrami I φ x ≤ -ε)
    (hboundary : ∀ x ∈ K, x ∉ interior K → busemann γ x ≤ φ x) :
    ∀ x ∈ K, busemann γ x ≤ φ x := by
  intro x hx
  by_contra! hpos
  let n : ℝ := Module.finrank ℝ E
  let R := (|n - 1| + 1) / ε
  have hR : 0 < R := div_pos (by positivity) hε
  obtain ⟨t, ht, htR⟩ := (((tendsto_busemannApprox hγ x).eventually (lt_mem_nhds hpos)).and
    (eventually_dist_ge_on_compact hγ hK R)).exists
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩
    ((lipschitzWith_busemannApprox γ t).continuous.continuousOn.sub
      (fun z hz ↦ (hφ z hz).continuousAt.continuousWithinAt))
  have hpos' : 0 < (busemannApprox γ t - φ) y :=
    (sub_pos.mpr ht).trans_le (hmax hx)
  have hy' : y ∈ interior K := by
    by_contra hy'
    exact hpos'.not_ge (sub_nonpos.mpr <|
      (busemannApprox_le_busemann hγ t y).trans (hboundary y hy hy'))
  have hyR := htR y hy
  have hypos := hR.trans_le hyR
  have hloc := hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hy')
  have htest := laplaceBeltrami_neg_le_of_isLocalMax_busemannApprox_sub hRic
    (dist_pos.mp hypos) (hφ y hy) hloc
  have herr := (le_div_iff₀ hypos).mp htest
  have herr' := mul_le_mul_of_nonneg_right (neg_le_neg (hΔ y hy)) hypos.le
  have hgap := mul_le_mul_of_nonneg_left hyR hε.le
  have hRε : ε * R = |n - 1| + 1 := by dsimp only [R]; field_simp
  rw [hRε] at hgap
  dsimp only [n] at hgap
  linarith only [herr, herr', hgap, le_abs_self (n - 1)]

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem exists_eventually_laplaceBeltrami_le_neg {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hΔ : laplaceBeltrami I f x < 0) :
    ∃ ε > 0, ∀ᶠ y in 𝓝 x, laplaceBeltrami I f y ≤ -ε := by
  obtain ⟨U, hU, hfU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hf
  obtain ⟨g, hg⟩ := hfU.exists_contMDiffMap_eventuallyEq hU
  have hΔg := (laplaceBeltrami_congr_of_eventuallyEq I (g.contMDiff x) hg).trans_lt hΔ
  refine ⟨-(laplaceBeltrami I g x) / 2, by linarith only [hΔg], ?_⟩
  have hnear := (continuous_laplaceBeltrami g.contMDiff).continuousAt.eventually
    (gt_mem_nhds (show laplaceBeltrami I g x < -(-(laplaceBeltrami I g x) / 2) by
      linarith only [hΔg]))
  filter_upwards [hnear, (eventually_eventually_nhds.2 hg)] with y hy hgy
  exact (laplaceBeltrami_congr_of_eventuallyEq I (g.contMDiff y) hgy) ▸ hy.le

omit [CompleteSpace M] in
private theorem laplaceBeltrami_add_dist_fourth_self {φ : M → ℝ} {x : M}
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) :
    laplaceBeltrami I (fun y ↦ φ y + (dist x y ^ 2) ^ 2) x = laplaceBeltrami I φ x := by
  let d (y : M) := dist x y ^ 2
  have hd : ContMDiffAt I 𝓘(ℝ) 2 d x :=
    (contMDiffAt_dist_sq_self x).of_le (by simp)
  have hzero : laplaceBeltrami I (d * d) x = 0 := by
    rw [laplaceBeltrami_mul_of_contMDiffAt I hd hd]
    simp only [d, dist_self, zero_pow two_ne_zero, mgradient_dist_sq_self,
      inner_zero_left, zero_mul, mul_zero, add_zero]
  simp only [pow_two (dist x _ ^ 2)]
  -- Expose the function sum and product for the Laplacian addition law.
  change laplaceBeltrami I (φ + d * d) x = laplaceBeltrami I φ x
  rw [laplaceBeltrami_add_of_contMDiffAt I hφ (hd.mul hd), hzero, add_zero]

/-- At a local maximum of a Busemann function minus a `C²` test, the test has nonnegative
Laplacian if the ambient Ricci curvature is nonnegative. -/
theorem laplaceBeltrami_nonneg_of_isLocalMax_busemann_sub (hγ : Isometry γ)
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      0 ≤ (leviCivitaConnection I M).ricciTensor y v v) {x : M} {φ : M → ℝ}
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hmax : IsLocalMax (busemann γ - φ) x) :
    0 ≤ laplaceBeltrami I φ x := by
  by_contra! hneg
  let f (y : M) := φ y + (dist x y ^ 2) ^ 2
  have hf : ContMDiffAt I 𝓘(ℝ) 2 f x :=
    hφ.add (((contMDiffAt_dist_sq_self x).of_le (by simp)).pow 2)
  have hΔ : laplaceBeltrami I f x < 0 :=
    (laplaceBeltrami_add_dist_fourth_self hφ).trans_lt hneg
  obtain ⟨ε, hε, hnear⟩ := exists_eventually_laplaceBeltrami_le_neg hf hΔ
  have hsmooth := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hnear.and (hsmooth.and hmax))
  let c := busemann γ x - φ x - (r ^ 2) ^ 2
  let g (y : M) := f y + c
  let : ProperSpace M := properSpace_of_completeSpace I
  have hcompare x' (hx' : x' ∈ closedBall x r) := hball hx'
  have hsign (y : M) (hy : y ∈ closedBall x r) : laplaceBeltrami I g y ≤ -ε := by
    simpa only [g, I.laplaceBeltrami_add_const] using (hcompare y hy).1
  have hboundary (y : M) (hy : y ∈ closedBall x r) (hyi : y ∉ interior (closedBall x r)) :
      busemann γ y ≤ g y := by
    have hdist : dist x y = r := by
      rw [dist_comm]
      exact le_antisymm hy (le_of_not_gt fun h ↦ hyi (ball_subset_interior_closedBall h))
    have hymax := (hcompare y hy).2.2
    simp only [Pi.sub_apply] at hymax
    dsimp only [g, f, c]
    rw [hdist]
    linarith only [hymax]
  have h := busemann_le_on_compact_of_laplaceBeltrami_le_neg (φ := g) hγ hRic
    (isCompact_closedBall x r) (fun y hy ↦ (hcompare y hy).2.1.add contMDiffAt_const)
    hε hsign hboundary x (mem_closedBall_self hr.le)
  have hquartic : 0 < (r ^ 2) ^ 2 := by positivity
  simp only [g, f, dist_self, zero_pow two_ne_zero, add_zero, c] at h
  linarith only [h, hquartic]

end TauCeti.Manifold
