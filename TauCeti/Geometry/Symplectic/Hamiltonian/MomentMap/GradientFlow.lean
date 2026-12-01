/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.ExponentialConvergence
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Lojasiewicz
-- Private: a `C¹` metric is continuous, which is used only inside proofs.
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The negative gradient flow of the norm square of a torus moment map

Let a compact commutative Lie group `G`, such as a torus, act smoothly on a finite-dimensional
symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ : M → 𝔤*`, and
let `T : 𝔤* → V` be a linear map into a real inner product space, for instance an isometry for an
inner product on `𝔤*`. Equip `M` with a Riemannian metric, and let `f = ‖T ∘ μ‖²`. This file
proves that the negative gradient flow of `f` converges, with a bound on the length of its tails.

Near every point `x₀`, the function `f` satisfies Łojasiewicz's gradient inequality with exponent
`3 / 4` in the preferred chart at `x₀`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm`).
Near `x₀` the differential of `f` read in that chart is bounded by a multiple of the Riemannian
length of the gradient, so the inequality holds for the gradient:

`c |f x - f x₀| ^ (3 / 4) ≤ ‖grad f x‖` for `x` near `x₀`

(`TauCeti.SmoothTwoForm.IsMomentMap.exists_mul_abs_sub_rpow_le_norm_mgradient`), for any continuous
Riemannian metric. On a compact set `K` on which `f` takes a single value `b`, such as a compact
connected component of the critical set, finitely many of these neighbourhoods cover `K`, and the
smallest of their constants gives the inequality

`c |f x - b| ^ (3 / 4) ≤ ‖grad f x‖` for `x` near `K`

with a single constant `c > 0`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet`). Since
the exponent is the same at every point, no restriction such as `|f - b| < 1` is needed to combine
the local inequalities.

Now let `M` be compact and the metric `C¹`. The maximal integral curve `γ` of `-grad f` through
any point is defined for all positive time and stays in the compact manifold `M`, and since the
Łojasiewicz inequality holds near every critical point, `γ` converges to a single critical point
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_tendsto_maximalIntegralCurve_neg_mgradient`), by
Łojasiewicz's convergence theorem
(`TauCeti.exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz`). The critical
points of `f` are in general not isolated, and the Morse–Bott inequality with exponent `1 / 2`
fails, so neither the convergence theorem for isolated critical points nor the exponential rate
of a Morse–Bott function applies.

The tails of these trajectories have finite length, with a bound that is uniform on each level of
`f`. For every value `b` there is one constant `c > 0` such that every trajectory `γ` converging to
a point at level `b` has, for all large `t`, tail length and distance to its limit `p` after time
`t` at most

`4 (f (γ t) - b) ^ (1 / 4) / c`

(`exists_forall_eventually_pathELength_le_and_riemannianEDist_le`, in the namespace
`TauCeti.SmoothTwoForm.IsMomentMap`).
This is Łojasiewicz's bound `(f (γ t) - b) ^ (1 - θ) / (c (1 - θ))` for `θ = 3 / 4`
(`TauCeti.eventually_pathELength_maximalIntegralCurve_neg_mgradient_le_rpow`), with the constant
of the inequality near the compact level set `f⁻¹(b)`.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_mul_abs_sub_rpow_le_norm_mgradient`: Łojasiewicz's inequality with exponent `3 / 4` for
  the Riemannian gradient of `‖T ∘ μ‖²`, near every point.
* `exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet`: the same inequality, with one constant, on
  a neighbourhood of a compact set on which `‖T ∘ μ‖²` is constant.
* `exists_tendsto_maximalIntegralCurve_neg_mgradient`: on a compact manifold, every negative
  gradient trajectory of `‖T ∘ μ‖²` converges to a critical point.
* `exists_forall_eventually_pathELength_le_and_riemannianEDist_le`: on a compact manifold, the
  tail lengths of the trajectories converging into one level set are bounded by
  `4 (f (γ t) - b) ^ (1 / 4) / c`, with one constant `c` for the whole level set.

## References

* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (convergence of the gradient flow through Łojasiewicz's
  inequality).
* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, CNRS, Paris, 1963, 87–89.
-/

public section

open Bundle Filter Function Set Topology TauCeti.Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsMomentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
  (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  (T : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] V)
include h hσ hG

/-! ### Łojasiewicz's inequality for the Riemannian gradient -/

section Lojasiewicz

variable [IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x)]

/-- **Łojasiewicz's gradient inequality for the norm square of a torus moment map.** Let a compact
commutative Lie group act smoothly on a finite-dimensional symplectic manifold without boundary,
preserving the symplectic form, with moment map `μ`, let `T : 𝔤* → V` be a linear map into a real
inner product space, and equip the manifold with a continuous Riemannian metric. Near every point
`x₀`, the function `f = ‖T ∘ μ‖²` satisfies `c |f x - f x₀| ^ (3 / 4) ≤ ‖grad f x‖` for some
`c > 0`. -/
theorem exists_mul_abs_sub_rpow_le_norm_mgradient (x₀ : M) :
    ∃ c > 0, ∀ᶠ x in 𝓝 x₀, c * |‖T (μ x)‖ ^ 2 - ‖T (μ x₀)‖ ^ 2| ^ (3 / 4 : ℝ) ≤
      ‖mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2) x‖ :=
  exists_mul_abs_sub_rpow_le_norm_mgradient_of_fderiv_comp_extChartAt_symm
    (h.exists_mul_abs_sub_rpow_le_norm_fderiv_comp_extChartAt_symm hσ hG T x₀)

/-- **Łojasiewicz's gradient inequality for the norm square of a torus moment map near a compact
set.** In the setting of `exists_mul_abs_sub_rpow_le_norm_mgradient`, let `K` be a compact set on
which `f = ‖T ∘ μ‖²` takes the single value `b`, such as a compact connected component of the
critical set of `f`. Then one constant `c > 0` gives `c |f x - b| ^ (3 / 4) ≤ ‖grad f x‖` on a
whole neighbourhood of `K`. -/
theorem exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet {K : Set M} (hK : IsCompact K) {b : ℝ}
    (hb : ∀ x ∈ K, ‖T (μ x)‖ ^ 2 = b) :
    ∃ c > 0, ∀ᶠ x in 𝓝ˢ K, c * |‖T (μ x)‖ ^ 2 - b| ^ (3 / 4 : ℝ) ≤
      ‖mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2) x‖ := by
  -- Each point of `K` has a neighbourhood on which every smaller constant works; compactness of
  -- `K` patches these into one constant on a neighbourhood of `K`.
  have hloj : ∀ᶠ q : ℝ × M in 𝓝 0 ×ˢ 𝓝ˢ K,
      q.1 * |‖T (μ q.2)‖ ^ 2 - b| ^ (3 / 4 : ℝ) ≤ ‖mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2) q.2‖ := by
    refine hK.mem_prod_nhdsSet_of_forall fun x hx ↦ ?_
    obtain ⟨c, hc, hx₀⟩ := h.exists_mul_abs_sub_rpow_le_norm_mgradient hσ hG T x
    filter_upwards [(eventually_lt_nhds hc).prod_mk hx₀] with q hq
    exact (mul_le_mul_of_nonneg_right hq.1.le (by positivity)).trans (hb x hx ▸ hq.2)
  exact hloj.curry.exists_gt

end Lojasiewicz

/-! ### Convergence of the negative gradient flow -/

section Flow

variable [CompactSpace M] [IsContMDiffRiemannianBundle I' 1 E' (fun x : M ↦ TangentSpace I' x)]

/-- **The negative gradient flow of the norm square of a torus moment map converges.** Let a
compact commutative Lie group act smoothly on a compact symplectic manifold without boundary,
preserving the symplectic form, with moment map `μ`, let `T : 𝔤* → V` be a linear map into a real
inner product space, and equip the manifold with a `C¹` Riemannian metric. Then the maximal
integral curve of `-grad f` through any point, for `f = ‖T ∘ μ‖²`, converges to a critical point of
`f`. It is defined for all positive time
(`TauCeti.Ici_subset_maximalIntegralCurveInterval_neg_mgradient`). The critical points of `f` need
not be isolated. -/
theorem exists_tendsto_maximalIntegralCurve_neg_mgradient (x : M) :
    ∃ p ∈ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2),
      Tendsto (maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) x) atTop (𝓝 p) := by
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := 1)
  obtain ⟨p, hp, hconv⟩ := exists_tendsto_maximalIntegralCurve_neg_mgradient_of_lojasiewicz
    ((h.contMDiff_norm_apply_sq T).of_le (by simp)) isCompact_univ (mapsTo_univ _ _)
    fun y _ ↦ ⟨3 / 4, by norm_num, h.exists_mul_abs_sub_rpow_le_norm_mgradient hσ hG T y⟩
  exact ⟨p, hp.1, hconv⟩

/-- **The tails of the negative gradient flow of the norm square of a torus moment map have
uniformly bounded length.** In the setting of `exists_tendsto_maximalIntegralCurve_neg_mgradient`,
for every value `b` there is a constant `c > 0` with the following property. If the maximal
integral curve `γ` of `-grad f` through `x`, for `f = ‖T ∘ μ‖²`, converges to a point `p` with
`f p = b`, then for all large `t` both the Riemannian length of every piece of `γ` starting at time
`t` and the Riemannian distance from `γ t` to `p` are at most `4 (f (γ t) - b) ^ (1 / 4) / c`. -/
theorem exists_forall_eventually_pathELength_le_and_riemannianEDist_le (b : ℝ) :
    ∃ c > 0, ∀ x p, ‖T (μ p)‖ ^ 2 = b →
      Tendsto (maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) x) atTop (𝓝 p) →
      ∀ᶠ t in atTop,
        (∀ s, Manifold.pathELength I'
          (maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) x) t s ≤
            ENNReal.ofReal (4 * (‖T (μ (maximalIntegralCurve
              (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) x t))‖ ^ 2 - b) ^ (1 / 4 : ℝ) / c)) ∧
        Manifold.riemannianEDist I'
          (maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) x t) p ≤
            ENNReal.ofReal (4 * (‖T (μ (maximalIntegralCurve
              (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) x t))‖ ^ 2 - b) ^ (1 / 4 : ℝ) / c) := by
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := 1)
  set f : M → ℝ := fun y ↦ ‖T (μ y)‖ ^ 2
  have hf : ContMDiff I' 𝓘(ℝ) 2 f := (h.contMDiff_norm_apply_sq T).of_le (by simp)
  -- One Łojasiewicz constant serves the whole level set `f⁻¹(b)`, which is compact.
  obtain ⟨c, hc, hloj⟩ := h.exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet hσ hG T
    ((isClosed_singleton.preimage hf.continuous).isCompact) (b := b) fun _ hx ↦ hx
  refine ⟨c, hc, fun x p hp hconv ↦ ?_⟩
  -- The limit is critical, as a cluster point of a trajectory in the compact manifold `M`.
  have hpc : p ∈ criticalPoints I' f :=
    mem_criticalPoints_of_mapClusterPt_maximalIntegralCurve_neg_mgradient isCompact_univ
      (mapsTo_univ _ _) hf hconv.mapClusterPt
  have hlojp : ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ (3 / 4 : ℝ) ≤ ‖mgradient I' f y‖ := by
    rw [show f p = b from hp]
    exact nhds_le_nhdsSet (show p ∈ f ⁻¹' {b} from hp) hloj
  -- Łojasiewicz's bound `(f (γ t) - b) ^ (1 - 3 / 4) / (c * (1 - 3 / 4))` is the stated one.
  have hbound (e : ℝ) : e ^ (1 - 3 / 4 : ℝ) / (c * (1 - 3 / 4)) = 4 * e ^ (1 / 4 : ℝ) / c := by
    rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num]
    field_simp
  filter_upwards [eventually_pathELength_maximalIntegralCurve_neg_mgradient_le_rpow hf hpc
    (by norm_num) hc hlojp hconv,
    eventually_riemannianEDist_maximalIntegralCurve_neg_mgradient_le_rpow hf hpc
    (by norm_num) hc hlojp hconv] with t hlen hdist
  rw [hbound, show f p = b from hp] at hlen hdist
  exact ⟨hlen, hdist⟩

end Flow

end TauCeti.SmoothTwoForm.IsMomentMap
