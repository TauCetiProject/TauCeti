/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.ExponentialConvergence
public import TauCeti.Geometry.Manifold.Morse.Lojasiewicz.Retraction
public import TauCeti.Geometry.Manifold.Morse.Stable.Lojasiewicz
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Lojasiewicz
-- Public: the smoothness of `‖T ∘ μ‖²` enters the statement of the retraction of a stable stratum,
-- and makes its critical points rest points of the gradient flow.
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq
-- Private: a `C¹` metric is continuous, which is used only inside proofs.
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.Algebra.Order.Field

/-!
# The negative gradient flow of the norm square of a torus moment map

Let a compact commutative Lie group `G`, such as a torus, act smoothly on a finite-dimensional
symplectic manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ : M → 𝔤*`, and
let `T : 𝔤* → V` be a linear map into a real inner product space, for instance an isometry for an
inner product on `𝔤*`. Equip `M` with a Riemannian metric, and let `f = ‖T ∘ μ‖²`. This file
proves that the negative gradient flow of `f` converges, with a bound on the length of its tails,
and that the stable stratum of each compact set of critical points on one level of `f` strong
deformation retracts onto it.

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

Let `C` be a compact set on which `f` is constant, such as a compact connected component of the
critical set of `f` on which `f` is constant. Its **stable stratum** is the set of points whose
trajectory converges into `C` (`TauCeti.negGradientStableSet`). Since the Łojasiewicz inequality
holds near `C`, the results on Łojasiewicz critical sets of
`TauCeti.Geometry.Manifold.Morse.Lojasiewicz.Retraction` apply. The trajectories converge to their
limits locally uniformly on the stable stratum, hence uniformly on its compact subsets, the limit
map is continuous there, and when `C` consists of critical points the stable stratum strong
deformation retracts onto `C` (`exists_strong_deformation_retraction_negGradientStableSet`).

At a critical point `q` near `x₀` the inequality reads `c |f q - f x₀| ^ (3 / 4) ≤ 0`, so `f` is
locally constant on its critical set, hence constant on every connected component of it
(`norm_apply_sq_eq_of_isPreconnected`). Let `C` be a compact set of critical points on which
`f = b`, such as one of these components when it is compact (as every component is when `M` is
compact), and let `φ` be any flow of `-grad f`, for instance `TauCeti.globalFlow` on a compact
manifold. The stable stratum of `C` is then also its stable set `⋃ p ∈ C, φ.stableSet p`, the
points whose trajectories converge into `C`. By the results of
`TauCeti.Geometry.Manifold.Morse.Stable.Lojasiewicz` for Łojasiewicz critical sets, which need
neither compactness of `M` nor a manifold structure on `C`:

* trajectories that start close enough to `C`, with `f ≥ b` along them, stay in any given
  neighbourhood of `C` (`eventually_nhdsSet_forall_apply_mem`);
* on the stable stratum the trajectories converge locally uniformly in the starting point
  (`eventually_riemannianEDist_limUnder_apply_lt`), hence uniformly on its compact subsets
  (`eventually_riemannianEDist_limUnder_apply_lt_of_isCompact`), so the limit map is continuous
  there (`continuousOn_limUnder`);
* the stable stratum strong deformation retracts onto `C`
  (`exists_strong_deformation_retraction`).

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
* `exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt` and
  `eventually_forall_riemannianEDist_lt`: on the stable stratum of a compact set `C` on which
  `‖T ∘ μ‖²` is constant, the trajectories converge to their limits locally uniformly, and
  uniformly on compact subsets.
* `continuousOn_limUnder_negGradientStableSet`: the limit map is continuous on the stable stratum.
* `exists_strong_deformation_retraction_negGradientStableSet`: the stable stratum of a compact set
  of critical points on which `‖T ∘ μ‖²` is constant strong deformation retracts onto it.
* `norm_apply_sq_eq_of_isPreconnected`: `‖T ∘ μ‖²` is constant on each connected component of its
  critical set.
* `eventually_nhdsSet_forall_apply_mem`: trapping neighbourhoods of a compact critical set.
* `eventually_riemannianEDist_limUnder_apply_lt`, `continuousOn_limUnder`: locally uniform
  convergence on a stable stratum, and continuity of the limit map there.
* `eventually_riemannianEDist_limUnder_apply_lt_of_isCompact`: uniform convergence on compact
  subsets of a stable stratum.
* `exists_strong_deformation_retraction`: a stable stratum strong deformation retracts onto its
  critical set.

## References

* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (convergence of the gradient flow through Łojasiewicz's
  inequality, and the retraction of the stable strata, Theorem 1.1).
* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, CNRS, Paris, 1963, 87–89.
-/

public section

open Bundle Filter Function Set Topology TauCeti.Manifold
open scoped ENNReal Manifold ContDiff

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
  -- Compactness of `K` patches the constants at its points into one constant.
  refine hK.exists_pos_eventually_nhdsSet_mul_le (fun _ ↦ by positivity) fun x hx ↦ ?_
  exact hb x hx ▸ h.exists_mul_abs_sub_rpow_le_norm_mgradient hσ hG T x

/-- **The norm square of a torus moment map is constant on its critical components.** In the
setting of `exists_mul_abs_sub_rpow_le_norm_mgradient`, the function `f = ‖T ∘ μ‖²` takes the same
value at all points of a preconnected set of its critical points, such as a connected component of
its critical set. -/
theorem norm_apply_sq_eq_of_isPreconnected {K : Set M} (hK : IsPreconnected K)
    (hKc : K ⊆ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)) {x y : M} (hx : x ∈ K) (hy : y ∈ K) :
    ‖T (μ x)‖ ^ 2 = ‖T (μ y)‖ ^ 2 :=
  hK.constant_of_subset_criticalPoints hKc (fun p _ ↦
    let ⟨c, hc, hp⟩ := h.exists_mul_abs_sub_rpow_le_norm_mgradient hσ hG T p
    ⟨c, hc, 3 / 4, hp⟩) hx hy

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
    (h.contMDiff_two_norm_apply_sq T) isCompact_univ (mapsTo_univ _ _)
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
  have hf : ContMDiff I' 𝓘(ℝ) 2 f := h.contMDiff_two_norm_apply_sq T
  -- One Łojasiewicz constant serves the whole level set `f⁻¹(b)`, which is compact.
  obtain ⟨c, hc, hloj⟩ := h.exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet hσ hG T
    ((isClosed_singleton.preimage hf.continuous).isCompact) (b := b) fun _ hx ↦ hx
  refine ⟨c, hc, fun x p hp hconv ↦ ?_⟩
  -- The limit is critical, as a cluster point of a trajectory in the compact manifold `M`.
  have hpc : p ∈ criticalPoints I' f :=
    mem_criticalPoints_of_mapClusterPt_maximalIntegralCurve_neg_mgradient isCompact_univ
      (mapsTo_univ _ _) hf hconv.mapClusterPt
  have hfp : f p = b := hp
  have hlojp : ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ (3 / 4 : ℝ) ≤ ‖mgradient I' f y‖ := by
    rw [hfp]
    exact nhds_le_nhdsSet (Set.mem_preimage.2 (Set.mem_singleton_iff.2 hfp)) hloj
  -- Łojasiewicz's bound `(f (γ t) - b) ^ (1 - 3 / 4) / (c * (1 - 3 / 4))` is the stated one.
  have hbound (e : ℝ) : e ^ (1 - 3 / 4 : ℝ) / (c * (1 - 3 / 4)) = 4 * e ^ (1 / 4 : ℝ) / c := by
    rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num]
    field_simp
  filter_upwards [eventually_pathELength_maximalIntegralCurve_neg_mgradient_le_rpow hf hpc
    (by norm_num) hc hlojp hconv,
    eventually_riemannianEDist_maximalIntegralCurve_neg_mgradient_le_rpow hf hpc
    (by norm_num) hc hlojp hconv] with t hlen hdist
  rw [hbound, hfp] at hlen hdist
  exact ⟨hlen, hdist⟩

/-! ### Stable strata -/

variable {C : Set M} {b : ℝ} (hC : IsCompact C) (hCb : ∀ p ∈ C, ‖T (μ p)‖ ^ 2 = b)
include hC hCb

/-- The hypotheses of the results on Łojasiewicz critical sets for `f = ‖T ∘ μ‖²` near `C`: `f` is
`C²`, `-grad f` is complete, and `f` satisfies a Łojasiewicz inequality with exponent `3 / 4` near
`C`, in the one-sided form where `f ≥ b`. -/
private theorem contMDiff_and_isCompleteVectorField_and_exists_lojasiewicz :
    ContMDiff I' 𝓘(ℝ) 2 (fun y ↦ ‖T (μ y)‖ ^ 2) ∧
      IsCompleteVectorField (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) ∧
      ∃ c > 0, ∀ᶠ y in 𝓝ˢ C, b ≤ ‖T (μ y)‖ ^ 2 → c * (‖T (μ y)‖ ^ 2 - b) ^ (3 / 4 : ℝ) ≤
        ‖mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2) y‖ := by
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := 1)
  have hf : ContMDiff I' 𝓘(ℝ) 2 fun y ↦ ‖T (μ y)‖ ^ 2 :=
    h.contMDiff_two_norm_apply_sq T
  obtain ⟨c, hc, hloj⟩ := h.exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet hσ hG T hC hCb
  exact ⟨hf, isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf), c, hc,
    hloj.mono fun y hy hby ↦ by rwa [abs_of_nonneg (sub_nonneg.2 hby)] at hy⟩

/-- **Trajectories of the norm square of a torus moment map converge locally uniformly on a
stable stratum.** In the setting of `exists_tendsto_maximalIntegralCurve_neg_mgradient`, let `C`
be a compact set on which `f = ‖T ∘ μ‖²` takes a single value, such as a compact connected
component of the critical set of `f`. Near every point `x` of the stable stratum of `C`, the set
of points whose trajectory of `-grad f` converges into `C`, relative to that stratum, the
trajectories are eventually within Riemannian distance `ε` of their limits, after one common
time. -/
theorem exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt [Nonempty M] {x : M}
    (hx : x ∈ negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2) C) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝[negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2) C] x, ∀ᶠ t in atTop, ∀ y ∈ V,
      Manifold.riemannianEDist I'
        (maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) y t)
        (limUnder atTop (maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) y)) <
        ENNReal.ofReal ε := by
  obtain ⟨hf, hcomp, c, hc, hloj⟩ :=
    contMDiff_and_isCompleteVectorField_and_exists_lojasiewicz h hσ hG T hC hCb
  exact exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt_of_lojasiewicz
    hf hcomp hC hCb hc (by norm_num) hloj hx hε

/-- **Trajectories of the norm square of a torus moment map converge uniformly on compact subsets
of a stable stratum.** In the setting of
`exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt`, on a compact subset `K` of the
stable stratum of `C` the trajectories of `-grad f`, for `f = ‖T ∘ μ‖²`, are eventually within
Riemannian distance `ε` of their limits, after one common time. -/
theorem eventually_forall_riemannianEDist_lt [Nonempty M] {K : Set M} (hK : IsCompact K)
    (hKS : K ⊆ negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2) C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x ∈ K,
      Manifold.riemannianEDist I'
        (maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) x t)
        (limUnder atTop (maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) x)) <
        ENNReal.ofReal ε := by
  obtain ⟨hf, hcomp, c, hc, hloj⟩ :=
    contMDiff_and_isCompleteVectorField_and_exists_lojasiewicz h hσ hG T hC hCb
  exact eventually_forall_riemannianEDist_lt_of_lojasiewicz
    hf hcomp hC hCb hc (by norm_num) hloj hK hKS hε

/-- **The limit map of the norm square of a torus moment map is continuous on a stable
stratum.** In the setting of `exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt`, the map
sending a point of the stable stratum of `C` to the limit of its trajectory of `-grad f`, for
`f = ‖T ∘ μ‖²`, is continuous on that stratum. -/
theorem continuousOn_limUnder_negGradientStableSet [Nonempty M] :
    ContinuousOn
      (fun x ↦ limUnder atTop (maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) x))
      (negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2) C) := by
  obtain ⟨hf, hcomp, c, hc, hloj⟩ :=
    contMDiff_and_isCompleteVectorField_and_exists_lojasiewicz h hσ hG T hC hCb
  exact continuousOn_limUnder_negGradientStableSet_of_lojasiewicz
    hf hcomp hC hCb hc (by norm_num) hloj

/-- **A stable stratum of the norm square of a torus moment map deformation retracts onto its
critical set.** In the setting of `exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt`,
let `C` consist of critical points of `f = ‖T ∘ μ‖²`, such as a compact connected component of
the critical set on which `f` is constant. Then the stable stratum of `C` strong deformation
retracts onto `C`. -/
theorem exists_strong_deformation_retraction_negGradientStableSet
    (hCcrit : C ⊆ criticalPoints I' (fun y ↦ ‖T (μ y)‖ ^ 2)) :
    ∃ r : C(negGradientStableSet I' (fun y ↦ ‖T (μ y)‖ ^ 2) C, C),
      (∀ p, r (ContinuousMap.inclusion
        (subset_negGradientStableSet (h.contMDiff_two_norm_apply_sq T) hCcrit) p) = p) ∧
      (ContinuousMap.id _).HomotopicRel
        ((ContinuousMap.inclusion
          (subset_negGradientStableSet (h.contMDiff_two_norm_apply_sq T) hCcrit)).comp r)
        {x | (x : M) ∈ C} := by
  obtain ⟨hf, hcomp, c, hc, hloj⟩ :=
    contMDiff_and_isCompleteVectorField_and_exists_lojasiewicz h hσ hG T hC hCb
  exact exists_strong_deformation_retraction_negGradientStableSet_of_lojasiewicz
    hf hcomp hC hCb hc (by norm_num) hloj hCcrit

end Flow

/-! ### Stable strata of an arbitrary flow of `-grad f` -/

section StableStratum

variable [IsContMDiffRiemannianBundle I' 1 E' (fun x : M ↦ TangentSpace I' x)] {φ : Flow ℝ M}
  (hφ : ∀ x, IsMIntegralCurve (fun t ↦ φ t x) (-mgradient I' fun y ↦ ‖T (μ y)‖ ^ 2))
  {C : Set M} {b : ℝ} (hC : IsCompact C) (hCb : ∀ p ∈ C, ‖T (μ p)‖ ^ 2 = b)
include hφ hC hCb

omit hφ in
/-- Łojasiewicz's inequality for `‖T ∘ μ‖²` near `C`, where the function is at least `b`, in the
form taken by the results on stable sets of negative gradient flows. -/
private theorem exists_lojasiewicz_nhdsSet :
    ∃ c > 0, ∀ᶠ y in 𝓝ˢ C, b ≤ ‖T (μ y)‖ ^ 2 →
      c * (‖T (μ y)‖ ^ 2 - b) ^ (3 / 4 : ℝ) ≤ ‖mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2) y‖ := by
  have : IsContinuousRiemannianBundle E' (fun x : M ↦ TangentSpace I' x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := 1)
  obtain ⟨c, hc, hL⟩ := h.exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet hσ hG T hC hCb
  exact ⟨c, hc, hL.mono fun y hy hby ↦ by rwa [abs_of_nonneg (sub_nonneg.2 hby)] at hy⟩

/-- **Trapping near a critical set of the norm square of a torus moment map.** Let a compact
commutative Lie group act smoothly on a symplectic manifold without boundary, preserving the
symplectic form, with moment map `μ`, let `T : 𝔤* → V` be a linear map into a real inner product
space, equip the manifold with a `C¹` Riemannian metric, and let `φ` be a flow of `-grad f` for
`f = ‖T ∘ μ‖²`. Let `C` be a compact set on which `f = b`. Then for every neighbourhood `W` of `C`,
every forward orbit of `φ` starting close enough to `C` along which `f` stays at least `b` remains
in `W`. -/
theorem eventually_nhdsSet_forall_apply_mem {W : Set M} (hW : W ∈ 𝓝ˢ C) :
    ∀ᶠ y in 𝓝ˢ C, (∀ t, 0 ≤ t → b ≤ ‖T (μ (φ t y))‖ ^ 2) → ∀ t, 0 ≤ t → φ t y ∈ W := by
  obtain ⟨c, hc, hL⟩ := h.exists_lojasiewicz_nhdsSet hσ hG T hC hCb
  exact eventually_nhdsSet_forall_apply_mem_of_lojasiewicz
    (h.contMDiff_two_norm_apply_sq T) hφ hC hCb hc (by norm_num) hL hW

variable [Nonempty M]

/-- **The negative gradient flow of the norm square of a torus moment map converges locally
uniformly on a stable stratum.** In the setting of `eventually_nhdsSet_forall_apply_mem`, on the
stable set `⋃ p ∈ C, φ.stableSet p` of `C` the orbits of `φ` converge to their limits locally
uniformly in the starting point, for the Riemannian distance. -/
theorem eventually_riemannianEDist_limUnder_apply_lt {x : M}
    (hx : x ∈ ⋃ p ∈ C, φ.stableSet p) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ q in atTop ×ˢ 𝓝[⋃ p ∈ C, φ.stableSet p] x,
      Manifold.riemannianEDist I' (limUnder atTop fun t ↦ φ t q.2) (φ q.1 q.2) < ε := by
  obtain ⟨c, hc, hL⟩ := h.exists_lojasiewicz_nhdsSet hσ hG T hC hCb
  exact eventually_riemannianEDist_limUnder_apply_lt_of_lojasiewicz
    (h.contMDiff_two_norm_apply_sq T) hφ hC hCb hc (by norm_num) hL hx hε

/-- **The negative gradient flow of the norm square of a torus moment map converges uniformly on
compact subsets of a stable stratum.** In the setting of `eventually_nhdsSet_forall_apply_mem`, on
every compact subset `K` of the stable set `⋃ p ∈ C, φ.stableSet p` of `C` the orbits of `φ`
converge to their limits uniformly, for the Riemannian distance. -/
theorem eventually_riemannianEDist_limUnder_apply_lt_of_isCompact {K : Set M} (hK : IsCompact K)
    (hKS : K ⊆ ⋃ p ∈ C, φ.stableSet p) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ y ∈ K,
      Manifold.riemannianEDist I' (limUnder atTop fun s ↦ φ s y) (φ t y) < ε := by
  obtain ⟨c, hc, hL⟩ := h.exists_lojasiewicz_nhdsSet hσ hG T hC hCb
  exact eventually_riemannianEDist_limUnder_apply_lt_of_isCompact_of_lojasiewicz
    (h.contMDiff_two_norm_apply_sq T) hφ hC hCb hc (by norm_num) hL hK hKS hε

/-- **The limit map of the negative gradient flow of the norm square of a torus moment map is
continuous on a stable stratum.** In the setting of `eventually_nhdsSet_forall_apply_mem`, the map
sending a point of the stable set `⋃ p ∈ C, φ.stableSet p` of `C` to the limit of its orbit is
continuous on that stable set. -/
theorem continuousOn_limUnder :
    ContinuousOn (fun x ↦ limUnder atTop fun t ↦ φ t x) (⋃ p ∈ C, φ.stableSet p) := by
  obtain ⟨c, hc, hL⟩ := h.exists_lojasiewicz_nhdsSet hσ hG T hC hCb
  exact continuousOn_limUnder_of_lojasiewicz (h.contMDiff_two_norm_apply_sq T) hφ
    hC hCb hc (by norm_num) hL

omit [Nonempty M]

/-- **A stable stratum of the norm square of a torus moment map deformation retracts onto its
critical set.** In the setting of `eventually_nhdsSet_forall_apply_mem`, let `C` be a compact set
of critical points of `f = ‖T ∘ μ‖²` on which `f = b`, such as a compact connected component of
the critical set (`norm_apply_sq_eq_of_isPreconnected`), which every component is when the
manifold is compact. Then the stable set
`⋃ p ∈ C, φ.stableSet p` of `C`, the points whose orbits under the negative gradient flow converge
into `C`, strong deformation retracts onto `C`. -/
theorem exists_strong_deformation_retraction
    (hCcrit : C ⊆ criticalPoints I' fun y ↦ ‖T (μ y)‖ ^ 2) :
    ∃ r : C(↥(⋃ p ∈ C, φ.stableSet p), C),
      (∀ p, r (ContinuousMap.inclusion (Flow.subset_biUnion_stableSet fun _ hp ↦
        apply_eq_self_of_mem_criticalPoints_of_isMIntegralCurve_neg_mgradient
          (h.contMDiff_two_norm_apply_sq T) hφ (hCcrit hp)) p) = p) ∧
      (ContinuousMap.id _).HomotopicRel
        ((ContinuousMap.inclusion (Flow.subset_biUnion_stableSet fun _ hp ↦
          apply_eq_self_of_mem_criticalPoints_of_isMIntegralCurve_neg_mgradient
            (h.contMDiff_two_norm_apply_sq T) hφ (hCcrit hp))).comp r) {x | (x : M) ∈ C} := by
  obtain ⟨c, hc, hL⟩ := h.exists_lojasiewicz_nhdsSet hσ hG T hC hCb
  exact exists_strong_deformation_retraction_of_lojasiewicz
    (h.contMDiff_two_norm_apply_sq T) hφ hC hCb hc (by norm_num) hL hCcrit

end StableStratum

end TauCeti.SmoothTwoForm.IsMomentMap
