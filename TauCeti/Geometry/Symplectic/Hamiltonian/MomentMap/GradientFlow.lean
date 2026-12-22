/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.ExponentialConvergence
public import TauCeti.Geometry.Manifold.Morse.Lojasiewicz.Retraction
-- Public: the product metric enters the statement of the product of stable strata.
public import TauCeti.Geometry.Manifold.Morse.GradientFlow.StableSet
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Lojasiewicz
-- Public: the smoothness of `‖T ∘ μ‖²` enters the statement of the retraction of a stable stratum.
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Basic
-- Private: a `C¹` metric is continuous, which is used only inside proofs.
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.Compactness.Compact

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

At a critical point `q` near `x₀` the inequality reads `c |f q - f x₀| ^ (3 / 4) ≤ 0`, so `f` is
locally constant on its critical set, hence constant on every connected component of it
(`norm_apply_sq_eq_of_isPreconnected`).

Let `C` be a compact set on which `f` is constant, such as a compact connected component of the
critical set of `f` on which `f` is constant. Its **stable stratum** is the set of points whose
trajectory converges into `C` (`TauCeti.negGradientStableSet`). Since the Łojasiewicz inequality
holds near `C`, the results on Łojasiewicz critical sets of
`TauCeti.Geometry.Manifold.Morse.Lojasiewicz.Retraction` apply. Trajectories that start close
enough to `C`, with `f ≥ b` along them, stay in any given neighbourhood of `C`
(`eventually_nhdsSet_forall_maximalIntegralCurve_mem`). The trajectories converge to their
limits locally uniformly on the stable stratum, hence uniformly on its compact subsets, the limit
map is continuous there, and when `C` consists of critical points the stable stratum strong
deformation retracts onto `C` (`exists_strong_deformation_retraction_negGradientStableSet`).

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
* `norm_apply_sq_eq_of_isPreconnected`: `‖T ∘ μ‖²` is constant on each connected component of its
  critical set.
* `eventually_nhdsSet_forall_maximalIntegralCurve_mem`: trapping neighbourhoods of a compact set
  on which `‖T ∘ μ‖²` is constant.
* `exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt` and
  `eventually_forall_riemannianEDist_lt`: on the stable stratum of a compact set `C` on which
  `‖T ∘ μ‖²` is constant, the trajectories converge to their limits locally uniformly, and
  uniformly on compact subsets.
* `continuousOn_limUnder_negGradientStableSet`: the limit map is continuous on the stable stratum.
* `exists_strong_deformation_retraction_negGradientStableSet`: the stable stratum of a compact set
  of critical points on which `‖T ∘ μ‖²` is constant strong deformation retracts onto it.
* `negGradientStableSet_prod`: the stable strata of a product of two Hamiltonian spaces, for the
  product metric and the orthogonal sum of the two norms, are the products of the stable strata
  of the factors.

The stable strata are also natural: a Riemannian isometry `Φ : N → M` identifies the stable
stratum of `Φ⁻¹(C)` for `‖T ∘ μ ∘ Φ‖²` with the preimage of the stable stratum of `C` for
`‖T ∘ μ‖²` (`TauCeti.negGradientStableSet_comp_riemannianIsometry`, applied to the `C²` function
`‖T ∘ μ‖²`). When `Φ` is moreover an equivariant symplectomorphism, `μ ∘ Φ` is a moment map of the
action on `N`, so this is the naturality of the stable strata under equivariant symplectic
isometries.

## References

* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (convergence of the gradient flow through Łojasiewicz's
  inequality, and the retraction of the stable strata, Theorem 1.1).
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
  -- Compactness of `K` patches the constants at its points into one constant.
  refine hK.exists_pos_eventually_nhdsSet_mul_le (.of_forall fun _ ↦ by positivity) fun x hx ↦ ?_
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
  have hf : ContMDiff I' 𝓘(ℝ) 2 fun y ↦ ‖T (μ y)‖ ^ 2 := h.contMDiff_two_norm_apply_sq T
  obtain ⟨c, hc, hloj⟩ := h.exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet hσ hG T hC hCb
  exact ⟨hf, isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf), c, hc,
    hloj.mono fun y hy hby ↦ by rwa [abs_of_nonneg (sub_nonneg.2 hby)] at hy⟩

/-- **Trapping near a level set of the norm square of a torus moment map.** In the setting of
`exists_tendsto_maximalIntegralCurve_neg_mgradient`, let `C` be a compact set on which
`f = ‖T ∘ μ‖²` takes the single value `b`. Then for every neighbourhood `W` of `C`, every forward
trajectory of `-grad f` starting close enough to `C` along which `f` stays at least `b` remains in
`W`. -/
theorem eventually_nhdsSet_forall_maximalIntegralCurve_mem {W : Set M} (hW : W ∈ 𝓝ˢ C) :
    ∀ᶠ y in 𝓝ˢ C, (∀ t, 0 ≤ t → b ≤ ‖T (μ (maximalIntegralCurve
        (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) y t))‖ ^ 2) →
      ∀ t, 0 ≤ t → maximalIntegralCurve (-mgradient I' (fun y ↦ ‖T (μ y)‖ ^ 2)) y t ∈ W := by
  obtain ⟨hf, hcomp, c, hc, hloj⟩ :=
    contMDiff_and_isCompleteVectorField_and_exists_lojasiewicz h hσ hG T hC hCb
  exact eventually_nhdsSet_forall_maximalIntegralCurve_mem_of_lojasiewicz
    hf hcomp hC hCb hc (by norm_num) hloj hW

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
        (subset_negGradientStableSet (fun y _ ↦ h.contMDiff_two_norm_apply_sq T y) hCcrit) p) = p) ∧
      (ContinuousMap.id _).HomotopicRel
        ((ContinuousMap.inclusion
          (subset_negGradientStableSet (fun y _ ↦ h.contMDiff_two_norm_apply_sq T y)
            hCcrit)).comp r)
        {x | (x : M) ∈ C} := by
  obtain ⟨hf, hcomp, c, hc, hloj⟩ :=
    contMDiff_and_isCompleteVectorField_and_exists_lojasiewicz h hσ hG T hC hCb
  exact exists_strong_deformation_retraction_negGradientStableSet_of_lojasiewicz
    hf hcomp hC hCb hc (by norm_num) hloj hCcrit

end Flow

end TauCeti.SmoothTwoForm.IsMomentMap

/-! ### Products -/

namespace TauCeti.SmoothTwoForm.IsMomentMap

open scoped TauCeti

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {𝔤₁ 𝔤₂ : Type*} [LieRing 𝔤₁] [LieAlgebra ℝ 𝔤₁] [FiniteDimensional ℝ 𝔤₁]
  [LieRing 𝔤₂] [LieAlgebra ℝ 𝔤₂] [FiniteDimensional ℝ 𝔤₂]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H' M₁] [IsManifold I' ∞ M₁] [T2Space M₁]
  [BoundarylessManifold I' M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' 1 E' (fun x : M₁ ↦ TangentSpace I' x)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace G' M₂] [IsManifold J' ∞ M₂] [T2Space M₂]
  [BoundarylessManifold J' M₂] [RiemannianBundle (fun y : M₂ ↦ TangentSpace J' y)]
  [IsContMDiffRiemannianBundle J' 1 F' (fun y : M₂ ↦ TangentSpace J' y)]
  {σ₁ : SmoothTwoForm I' M₁} {a₁ : InfinitesimalAction 𝔤₁ I' M₁} {μ₁ : M₁ → Module.Dual ℝ 𝔤₁}
  {σ₂ : SmoothTwoForm J' M₂} {a₂ : InfinitesimalAction 𝔤₂ J' M₂} {μ₂ : M₂ → Module.Dual ℝ 𝔤₂}
  {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup V₂]
  [InnerProductSpace ℝ V₂]

/-- **The stable strata of a product of Hamiltonian spaces.** Let `μ₁ : M₁ → 𝔤₁*` and
`μ₂ : M₂ → 𝔤₂*` be moment maps, `T₁ : 𝔤₁* → V₁` and `T₂ : 𝔤₂* → V₂` linear maps into real inner
product spaces, and equip `M₁ × M₂` with the product metric and `V₁ × V₂` with the `L²` norm of the
orthogonal sum. The norm square of `(T₁ (μ₁ x), T₂ (μ₂ y))` is `‖T₁ (μ₁ x)‖² + ‖T₂ (μ₂ y)‖²`, so the
stable set of `C × D` for its negative gradient flow is the product of the stable set of `C` for
`‖T₁ ∘ μ₁‖²` and the stable set of `D` for `‖T₂ ∘ μ₂‖²`.

For two Lie groups acting on `M₁` and `M₂`, the pair `(μ₁ x, μ₂ y)` is the moment map of the
product action on `M₁ × M₂` under the identification of the dual of the Lie algebra of the product
group with the product of the duals (`TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual`). -/
theorem negGradientStableSet_prod (h₁ : σ₁.IsMomentMap a₁ μ₁) (h₂ : σ₂.IsMomentMap a₂ μ₂)
    (T₁ : Module.Dual ℝ 𝔤₁ →ₗ[ℝ] V₁) (T₂ : Module.Dual ℝ 𝔤₂ →ₗ[ℝ] V₂) (C : Set M₁) (D : Set M₂) :
    negGradientStableSet (I'.prod J')
        (fun p ↦ ‖WithLp.toLp 2 (T₁ (μ₁ p.1), T₂ (μ₂ p.2))‖ ^ 2) (C ×ˢ D) =
      negGradientStableSet I' (fun x ↦ ‖T₁ (μ₁ x)‖ ^ 2) C ×ˢ
        negGradientStableSet J' (fun y ↦ ‖T₂ (μ₂ y)‖ ^ 2) D := by
  have hsum : (fun p : M₁ × M₂ ↦ ‖WithLp.toLp 2 (T₁ (μ₁ p.1), T₂ (μ₂ p.2))‖ ^ 2) =
      (fun x ↦ ‖T₁ (μ₁ x)‖ ^ 2) ∘ Prod.fst + (fun y ↦ ‖T₂ (μ₂ y)‖ ^ 2) ∘ Prod.snd := by
    funext p
    simp [WithLp.prod_norm_sq_eq_of_L2]
  rw [hsum]
  exact negGradientStableSet_comp_fst_add_comp_snd (h₁.contMDiff_two_norm_apply_sq T₁)
    (h₂.contMDiff_two_norm_apply_sq T₂) C D

end TauCeti.SmoothTwoForm.IsMomentMap
