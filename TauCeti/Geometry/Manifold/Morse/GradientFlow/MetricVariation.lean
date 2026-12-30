/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Sobolev.Path.TrajectorySection
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.Morse.GradientFlow.Residual
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ExponentialDichotomy
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Metric
import TauCeti.Geometry.Manifold.Sobolev.Path.LocalizedVariation

/-!
# Localized metric variations make the universal gradient trajectory section a submersion

Let `f` be a smooth function on a finite-dimensional manifold `N` without boundary, and `g` a smooth
Riemannian metric. The trajectories of the negative gradient `X = -grad_g f` between two critical
points `x` and `y` are the zeros of the trajectory section `β ↦ β' - X (β)` on the Sobolev paths
from `x` to `y`. When the critical points are nondegenerate, its linearization at a trajectory is a
Fredholm operator, but it need not be onto. This file shows that it becomes onto when the metric is
varied as well, near one point of the trajectory.

Along a trajectory `β` the function `f` decreases, strictly near a point `β s₀` which is not a
critical point of `f`. So `β` passes near `β s₀` only at times near `s₀`, and finitely many smooth
vector fields `Y i` with small support near `β s₀` fill the cokernel of the linearization
(`TauCeti.IsPathTube.exists_hasStrictFDerivAt_trajectorySection_add_sum_smul_surjective`). These
variations of the field come from variations of the metric: for small parameters `l`, the function
`f` still decreases along `X + ∑ i, l i • Y i` on the supports of the `Y i`, so this field is the
negative gradient of `f` for a metric near `g`, equal to `g` away from these supports
(`Bundle.ContMDiffRiemannianMetric.eventually_exists_mem_inner_add_eq_neg_mvfderiv`).

On an inner product space, `TauCeti.Analysis.Calculus.Morse.MorseSmale.MetricVariation` proves the
corresponding statement for the metrics `⟪(1 + H x) u, v⟫`, with `H` a field of symmetric operators.

## Main results

* `IsMIntegralCurve.comap_nhds_le_nhds_of_inner_eq_neg_mvfderiv`: a negative gradient trajectory
  passes near a point which is not critical only at nearby times.
* `TauCeti.IsPathTube.exists_metricVariation_hasStrictFDerivAt_trajectorySection_surjective`: the
  universal gradient trajectory section, in the trajectory and in finitely many parameters of the
  metric, is a submersion.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.3.
* D. Salamon, *Morse theory, the Conley index and Floer homology*, Bull. London Math. Soc. **22**
  (1990), 113--140.
-/

public section

open Bundle Filter Function MeasureTheory Set TopologicalSpace TauCeti
  TauCeti.Manifold TauCeti.WeakDerivStep
open scoped ContDiff ENNReal Manifold TauCeti.MetricCInfty Topology

/-- **A gradient trajectory passes near a regular point only at nearby times.** Let `X` be the
negative gradient of the differentiable function `f` for the metric `g`, and `γ` an integral curve
of `X`. If `γ s₀` is not a critical point of `f`, then `γ s → γ s₀` forces `s → s₀`. -/
theorem IsMIntegralCurve.comap_nhds_le_nhds_of_inner_eq_neg_mvfderiv {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J 1 N] {m : ℕ∞ω}
    {g : ContMDiffRiemannianMetric J m E (fun n : N ↦ TangentSpace J n)} {f : N → ℝ}
    (hf : MDifferentiable J 𝓘(ℝ) f) {X : (n : N) → TangentSpace J n}
    (hgX : ∀ n v, g.inner n (X n) v = -mvfderiv J f n v) {γ : ℝ → N} (hγ : IsMIntegralCurve γ X)
    {s₀ : ℝ} (hs₀ : γ s₀ ∉ criticalPoints J f) : comap γ (𝓝 (γ s₀)) ≤ 𝓝 s₀ := by
  have hfX (n : N) (hn : X n ≠ 0) : mvfderiv J f n (X n) < 0 :=
    neg_pos.1 ((g.pos n (X n) hn).trans_eq (hgX n (X n)))
  refine hγ.comap_nhds_le_nhds_of_mvfderiv_apply_lt_zero (fun _ ↦ hf _) (fun s ↦ ?_)
    (hfX _ fun h0 ↦ hs₀ (mem_criticalPoints.2 (ContinuousLinearMap.ext fun v ↦ ?_)))
  · by_cases hn : X (γ s) = 0
    · rw [hn, map_zero]
    · exact (hfX _ hn).le
  · simpa [h0] using (hgX (γ s₀) v).symm

namespace TauCeti.IsPathTube

variable {E H N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] [TopologicalSpace N]
  [T2Space N] [ChartedSpace H N] [IsManifold J ∞ N] {x y : N} {hp : (2 : ℝ≥0∞) ≠ ⊤}
  {Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}

/-- **Localized metric variations make the universal gradient trajectory section a submersion.** Let
`X` be the negative gradient of the smooth function `f` for the smooth metric `g`, and `β` an
integral curve of `X` between nondegenerate critical points `x` and `y`, with graph in a tube. Let
`U` be a neighbourhood of a point `β s₀` which is not a critical point of `f`, and `𝒲` a
neighbourhood of `g` in the `C^∞` topology.

There are finitely many smooth compactly supported fields `Y i` with support in `U` such that, for
small `l`, the field `X + ∑ i, l i • Y i` is the negative gradient of `f` for a metric in `𝒲` equal
to `g` outside `U`, and such that the trajectory section of these fields, as a map of the path, read
in the chart of the tube, and of the parameters `l`, has a surjective strict derivative at `β` and
`l = 0`. The derivative sends `(ξ, l)` to `D ξ - ∑ i, l i • c i`, for the linearized operator `D`
of the metric `g` and the classes `c i` of the paths `s ↦ Y i (β s)`, in the coordinates of the
tube. -/
theorem exists_metricVariation_hasStrictFDerivAt_trajectorySection_surjective
    (h : IsPathTube J x y Θ)
    {g : ContMDiffRiemannianMetric J ∞ E (fun n : N ↦ TangentSpace J n)} {f : N → ℝ}
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) {X : (n : N) → TangentSpace J n}
    (hgX : ∀ n v, g.inner n (X n) v = -mvfderiv J f n v)
    (hx : IsManifoldNondegenerateCriticalPoint J f x)
    (hy : IsManifoldNondegenerateCriticalPoint J f y)
    {β : SobolevPathSpace J hp x y} (hβ : β ∈ (h.sobolevChart hp).source)
    (hβX : IsMIntegralCurve β X) {s₀ : ℝ} (hs₀ : β s₀ ∉ criticalPoints J f) {U : Set N}
    (hU : U ∈ 𝓝 (β s₀)) {𝒲 : Set (ContMDiffRiemannianMetric J ∞ E fun n : N ↦ TangentSpace J n)}
    (h𝒲 : 𝒲 ∈ 𝓝 g) :
    ∃ (k : ℕ) (Y : Fin k → Cₛ^∞⟮J; E, (TangentSpace J : N → Type _)⟯)
      (c : Fin k → Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
      (∀ i, IsCompact (Y i).tsupport ∧ (Y i).tsupport ⊆ U ∧
        c i =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦
          pathTubeTangentCoord J Θ s (β s) (Y i (β s))) ∧
      (∀ᶠ l : Fin k → ℝ in 𝓝 0, ∃ g' ∈ 𝒲, (∀ n ∉ U, g'.inner n = g.inner n) ∧
        ∀ n v, g'.inner n (X n + ∑ i, l i • Y i n) v = -mvfderiv J f n v) ∧
      HasStrictFDerivAt
        (fun z : SobolevPath 2 E × (Fin k → ℝ) ↦ h.trajectorySection hp
          (fun _ n ↦ X n + ∑ i, z.2 i • Y i n) ((h.sobolevChart hp).symm z.1))
        ((fderiv ℝ (h.trajectorySection hp (fun _ ↦ X) ∘ (h.sobolevChart hp).symm)
          (h.sobolevChart hp β)).coprod
            (Fintype.linearCombination ℝ fun i ↦ -c i).toContinuousLinearMap)
        (h.sobolevChart hp β, 0) ∧
      Surjective ((fderiv ℝ (h.trajectorySection hp (fun _ ↦ X) ∘ (h.sobolevChart hp).symm)
        (h.sobolevChart hp β)).coprod
          (Fintype.linearCombination ℝ fun i ↦ -c i).toContinuousLinearMap) := by
  have : IsManifold J ((∞ : ℕ∞ω) + 1) N := .of_le (n := ∞) (by simp)
  let : RiemannianBundle (fun n : N ↦ TangentSpace J n) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun n : N ↦ TangentSpace J n) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
  -- The field `X` is the negative gradient of `f`; it is smooth, and hyperbolic at `x` and `y`.
  obtain rfl : -mgradient J f = X :=
    funext fun n ↦ g.neg_mgradient_eq_of_inner_eq_neg_mvfderiv (hgX n)
  have hgrad := contMDiff_mgradient (n := ∞) (hf.of_le (by simp))
  have hX := contMDiff_neg_mgradient (n := ∞) (hf.of_le (by simp))
  have hzero {n : N} (hn : IsManifoldNondegenerateCriticalPoint J f n) :
      (-mgradient J f) n = 0 := by
    rw [Pi.neg_apply, neg_eq_zero, mgradient_eq_zero_iff]
    exact (isManifoldNondegenerateCriticalPoint_iff_criticalHessian.1 hn).2.1
  have hvisit := hβX.comap_nhds_le_nhds_of_inner_eq_neg_mvfderiv (hf.mdifferentiable (by simp)) hgX
    hs₀
  have hU' : U ∩ (criticalPoints J f)ᶜ ∈ 𝓝 (β s₀) := inter_mem hU
    ((isClosed_criticalPoints (hf.of_le (by simp))).isOpen_compl.mem_nhds hs₀)
  obtain ⟨k, Y, c, hY, hd, hsurj⟩ :=
    h.exists_hasStrictFDerivAt_trajectorySection_add_sum_smul_surjective hβ
      ((hX.of_le (by simp)).comp contMDiff_snd) (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
      (hzero hx) (hzero hy) hvisit hU'
      (hx.hasLyapunovForm_neg_mgradient
        (hgrad.mdifferentiable (by simp) x))
      (hy.hasLyapunovForm_neg_mgradient
        (hgrad.mdifferentiable (by simp) y))
  refine ⟨k, Y, c, fun i ↦ ⟨(hY i).1, (hY i).2.1.trans inter_subset_left, (hY i).2.2.2.2⟩, ?_,
    hd, hsurj⟩
  -- The perturbed fields are negative gradients for nearby metrics.
  have hKU : ⋃ i, (Y i).tsupport ⊆ U ∩ (criticalPoints J f)ᶜ := iUnion_subset fun i ↦ (hY i).2.1
  let W (n : N) : (Fin k → ℝ) →L[ℝ] TangentSpace J n :=
    (Fintype.linearCombination ℝ fun i ↦ Y i n).toContinuousLinearMap
  have hW (n : N) (l : Fin k → ℝ) : W n l = ∑ i, l i • Y i n := by
    simp [W, Fintype.linearCombination_apply]
  filter_upwards [g.eventually_exists_mem_inner_add_eq_neg_mvfderiv hf hX hgX (W := W)
    (fun l ↦ by
      simp only [hW]
      exact .sum_section fun i _ ↦ (Y i).contMDiff.const_smul_section)
    (isCompact_iUnion fun i ↦ (hY i).1) (disjoint_left.2 fun n hn ↦ (hKU hn).2)
    (fun n hn ↦ ContinuousLinearMap.ext fun l ↦ (hW n l).trans <|
      Finset.sum_eq_zero fun i _ ↦ by
        rw [by_contra fun h0 ↦ hn (mem_iUnion.2 ⟨i, (Y i).mem_tsupport_of_ne_zero h0⟩), smul_zero])
    h𝒲] with l hl
  obtain ⟨g', hg', hg'K, hg'X⟩ := hl
  exact ⟨g', hg', fun n hn ↦ hg'K n fun h0 ↦ hn (hKU h0).1, fun n v ↦ by
    rw [← hW]
    exact hg'X n v⟩

end TauCeti.IsPathTube
