/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, jcguu95
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Hessian
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Family
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.SecondFundamentalForm.Family
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Bilinear

/-!
# Strict convexity of the boundary in a family of metrics

Let `M` be a smooth manifold with boundary modelled on the half-space `𝓡∂ (n + 1)`, and let
`(g p)_{p ∈ P}` be a family of smooth Riemannian metrics on `M`, parametrized by a `C¹` manifold
`P`, whose pairings depend jointly `C¹` on `(p, x) ∈ P × M`, as in
`TauCeti.Manifold.contMDiffOn_hessian_family`. With jointly `C^∞` pairings such a family is a
smooth metric family `TauCeti.Manifold.ContMDiffNondegenerateMetricFamily` whose forms are positive
definite
(`TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.exists_metric_eq_toNondegenerateMetric`).

This file proves that strict convexity of the boundary is stable under such perturbations of the
metric:

* `TauCeti.isOpen_setOf_isStrictlyConvexAt_family`: the set of `(p, q) ∈ P × ∂M` such that `∂M` is
  strictly convex at `q` for `g p` is open; likewise for strict concavity
  (`TauCeti.isOpen_setOf_isStrictlyConcaveAt_family`);
* `TauCeti.eventually_isStrictlyConvexOn_family`: if `∂M` is strictly convex for `g p₀` on a
  compact set `K ⊆ ∂M`, it is strictly convex on `K` for every `g p` with `p` near `p₀`;
* `TauCeti.eventually_isStrictlyConvexBoundary_family`: in particular, if `∂M` is compact and
  strictly convex for `g p₀`, it is strictly convex for every `g p` with `p` near `p₀`.

Only the strict predicates are treated: convexity without strictness is not an open condition, as
the boundary of `{y ≥ x³} ⊆ ℝ²` is convex exactly at its points with `x ≥ 0`.

The proof reads strict convexity at a boundary point `q` off the Hessian of the normal coordinate
`x⁰` of a fixed half-space chart around `q`, which is a boundary defining function
(`TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_forall_hessian_neg`): `∂M` is
strictly convex at `q` iff `Hess x⁰` is negative definite on `T_q∂M`, the vectors whose chart
coordinates lie in the hyperplane `{v⁰ = 0}`. In the tangent trivialization of that chart,
`Hess x⁰` for `g p` at `x` becomes a bilinear form on the fixed hyperplane, continuous in `(p, x)`
by `TauCeti.Manifold.contMDiffOn_hessian_family`, and negative definiteness on a fixed
finite-dimensional space is an open condition
(`TauCeti.isOpen_setOf_forall_bilinear_apply_self_pos`).
The compact case follows by the tube lemma.

For a positive smooth metric family `g : TauCeti.Manifold.ContMDiffNondegenerateMetricFamily`,
the same statements are also derived from the joint continuity of the family boundary second
fundamental form (`SecondFundamentalForm.Family`), using the bilinear positivity results in
`Topology.VectorBundle.Bilinear`, for the slice metrics `g.riemannianMetric hpos p`:

* `TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.isOpen_setOf_isStrictlyConvexAt`: joint
  openness;
* `IsCompact.isOpen_setOf_metricFamily_isStrictlyConvexOn`: openness in the parameter of strict
  convexity on a compact subset of the boundary;
* `TauCeti.Manifold.ContMDiffNondegenerateMetricFamily.eventually_isStrictlyConvexBoundary`:
  stability of a compact strictly convex boundary.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Section 3.1 (Definition 3.1.7) and Section 3.3,
  discussion around Proposition 3.3.1.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83–120, Section 1.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] {P : Type*}
  (g : P → ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x))

/-- `σ` times the Hessian, for the metric `g p`, of the normal coordinate `x⁰` of the preferred
chart at `α`, at the point `x`, read on the coordinate hyperplane `{v⁰ = 0}` through the tangent
trivialization at `α`. -/
private def chartHessianForm (σ : ℝ) (α : M) (z : P × M) :
    euclideanHalfSpaceBoundary n →L[ℝ] euclideanHalfSpaceBoundary n →L[ℝ] ℝ :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(g z.1).toRiemannianMetric⟩
  σ • ((𝓡∂ (n + 1)).hessianForm (fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) α y).val 0)
    z.2).bilinearComp
      (((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α).symmL
        ℝ z.2).comp (euclideanHalfSpaceBoundary n).subtypeL)
      (((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α).symmL
        ℝ z.2).comp (euclideanHalfSpaceBoundary n).subtypeL)

/-- The values of `chartHessianForm`: `σ` times the Hessian on the vectors with the given chart
coordinates. -/
private theorem chartHessianForm_apply (σ : ℝ) (α : M) (z : P × M)
    (v w : euclideanHalfSpaceBoundary n) :
    chartHessianForm g σ α z v w =
      σ * (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g z.1).toRiemannianMetric⟩
      Manifold.hessian (𝓡∂ (n + 1)) (fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) α y).val 0)
        z.2
        ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α).symmL
          ℝ z.2 v)
        ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α).symmL
          ℝ z.2 w)) := by
  simp [chartHessianForm, ModelWithCorners.hessianForm_apply]

/-- At a boundary point `q` in the source of the preferred chart at `α`, the sign condition
`0 < σ Hess x⁰(dι u, dι u)` on the nonzero `u ∈ T_q∂M`, for the metric `g p`, is positivity of
`chartHessianForm g σ α (p, q)` on the nonzero vectors of the coordinate hyperplane. -/
private theorem forall_mul_hessian_pos_iff (σ : ℝ) (α : M) (p : P)
    {q : (𝓡∂ (n + 1)).boundary M}
    (hq : (q : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g p).toRiemannianMetric⟩
      ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q, u ≠ 0 →
        0 < σ * Manifold.hessian (𝓡∂ (n + 1))
          (fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) α y).val 0) q
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) ↔
    ∀ v : euclideanHalfSpaceBoundary n, v ≠ 0 → 0 < chartHessianForm g σ α (p, q) v v := by
  let T := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α
  have hqT : (q : M) ∈ T.baseSet := by simpa [T] using hq
  have hext : (q : M) ∈ (extChartAt (𝓡∂ (n + 1)) α).source := by simpa using hq
  -- A tangent vector at `q` is tangent to the boundary iff its coordinates in the chart at `α`
  -- lie in the hyperplane `{v⁰ = 0}`.
  have hmem (w : TangentSpace (𝓡∂ (n + 1)) (q : M)) :
      w ∈ boundaryTangentSpace q ↔
        T.continuousLinearMapAt ℝ q w ∈ euclideanHalfSpaceBoundary n := by
    rw [mem_boundaryTangentSpace_iff_tangentCoordChange hext, mem_euclideanHalfSpaceBoundary,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq]
    -- `tangentCoordChange` is an abbreviation for this coordinate change of the tangent bundle
    -- core.
    exact Iff.rfl
  constructor
  · intro h v hv
    have hv' : T.symmL ℝ q v ∈ boundaryTangentSpace q := by
      rw [hmem, T.continuousLinearMapAt_symmL hqT]
      exact v.property
    rw [boundaryTangentSpace_def] at hv'
    obtain ⟨u, hu⟩ := hv'
    rw [ContinuousLinearMap.coe_coe] at hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      refine hv (Subtype.ext ?_)
      rw [map_zero] at hu
      rw [← T.continuousLinearMapAt_symmL (R := ℝ) hqT (v : EuclideanSpace ℝ (Fin (n + 1))), ← hu,
        map_zero, Submodule.coe_zero]
    rw [chartHessianForm_apply, ← hu]
    exact h u hu0
  · intro h u hu
    set w := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u with hw_def
    have hw : T.continuousLinearMapAt ℝ q w ∈ euclideanHalfSpaceBoundary n :=
      (hmem w).1 (mfderiv_subtypeVal_mem_boundaryTangentSpace q u)
    have hw0 : (⟨_, hw⟩ : euclideanHalfSpaceBoundary n) ≠ 0 := by
      intro h0
      refine hu (injective_mfderiv_subtypeVal_boundary q ?_)
      rw [map_zero, ← hw_def, ← T.symmL_continuousLinearMapAt (R := ℝ) hqT w]
      have h0' : T.continuousLinearMapAt ℝ q w = 0 := congrArg Subtype.val h0
      rw [h0', map_zero]
    have := h _ hw0
    rwa [chartHessianForm_apply, T.symmL_continuousLinearMapAt hqT] at this

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  (hg : ContMDiff (IP.prod (𝓡∂ (n + 1)))
    ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) 1
    (fun z : P × M ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ)
      z.2 ((g z.1).inner z.2)))

include hg

/-- `chartHessianForm g σ α` is continuous in the parameter and the point on the chart source. -/
private theorem continuousOn_chartHessianForm
    (σ : ℝ) (α : M) :
    ContinuousOn (chartHessianForm g σ α)
      (univ ×ˢ (chartAt (EuclideanHalfSpace (n + 1)) α).source) := by
  refine (continuousOn_clm_apply (X := P × M) (𝕜 := ℝ) (E := euclideanHalfSpaceBoundary n)
    (F := euclideanHalfSpaceBoundary n →L[ℝ] ℝ)).2 fun v ↦ ?_
  apply (continuousOn_clm_apply (X := P × M) (𝕜 := ℝ) (E := euclideanHalfSpaceBoundary n)).2
  intro w
  simp only [chartHessianForm_apply]
  refine ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.congr (Manifold.contMDiffOn_hessian_family g hg.contMDiffOn
    (chartAt (EuclideanHalfSpace (n + 1)) α).open_source
    ((isBoundaryDefiningFunctionOn_normal (IsManifold.chart_mem_maximalAtlas α)).contMDiffOn.of_le
      (by simp))
    (Manifold.contMDiffOn_symm_baseSet (n := 1)
      (e := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α)
      (v : EuclideanSpace ℝ (Fin (n + 1))))
    (Manifold.contMDiffOn_symm_baseSet (n := 1)
      (e := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) α)
      (w : EuclideanSpace ℝ (Fin (n + 1))))).continuousOn
    fun z hz ↦ ?_
  have hz' : z.2 ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) α).baseSet := by simpa using hz.2
  simp only [Trivialization.symmL_apply _ hz']

/-- A predicate `Q p q` on parameters and boundary points which agrees, in the source of every
preferred chart, with positivity of `chartHessianForm g σ α` is an open condition on `P × ∂M`. -/
private theorem isOpen_of_iff_chartHessianForm
    (σ : ℝ) {Q : P → (𝓡∂ (n + 1)).boundary M → Prop}
    (hQ : ∀ p (q : (𝓡∂ (n + 1)).boundary M) α,
      (q : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source →
      (Q p q ↔ ∀ v : euclideanHalfSpaceBoundary n, v ≠ 0 → 0 < chartHessianForm g σ α (p, q) v v)) :
    IsOpen {z : P × (𝓡∂ (n + 1)).boundary M | Q z.1 z.2} := by
  refine isOpen_iff_mem_nhds.2 fun z₀ h ↦ ?_
  let U := (chartAt (EuclideanHalfSpace (n + 1)) (z₀.2 : M)).source
  have hz₀ : (z₀.2 : M) ∈ U := mem_chart_source _ _
  have hval : Continuous (fun z : P × (𝓡∂ (n + 1)).boundary M ↦ (z.2 : M)) :=
    continuous_subtypeVal.comp continuous_snd
  have hA : ContinuousAt (chartHessianForm g σ (z₀.2 : M)) (z₀.1, (z₀.2 : M)) :=
    (continuousOn_chartHessianForm g hg σ _).continuousAt
      ((isOpen_univ.prod (chartAt _ _).open_source).mem_nhds ⟨mem_univ _, hz₀⟩)
  have hpos : ∀ᶠ z in 𝓝 z₀, ∀ v : euclideanHalfSpaceBoundary n, v ≠ 0 →
      0 < chartHessianForm g σ (z₀.2 : M) (z.1, (z.2 : M)) v v :=
    (ContinuousAt.comp (f := fun z : P × (𝓡∂ (n + 1)).boundary M ↦ (z.1, (z.2 : M))) (x := z₀)
      hA (continuous_fst.prodMk hval).continuousAt).eventually
      (isOpen_setOf_forall_bilinear_apply_self_pos.mem_nhds ((hQ z₀.1 z₀.2 _ hz₀).1 h))
  filter_upwards [hpos, (chartAt _ _).open_source.preimage hval |>.mem_nhds hz₀] with z hz hzU
  exact (hQ z.1 z.2 _ hzU).2 hz

/-- **Strict convexity is open in a family of metrics.** For a family `g` of smooth Riemannian
metrics on `M` depending jointly `C¹` on a parameter `p ∈ P`, the set of pairs `(p, q)` such that
`∂M` is strictly convex at `q` for the metric `g p` is open in `P × ∂M`. -/
theorem isOpen_setOf_isStrictlyConvexAt_family :
    IsOpen {z : P × (𝓡∂ (n + 1)).boundary M |
      letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g z.1).toRiemannianMetric⟩
      IsStrictlyConvexAt z.2} :=
  isOpen_of_iff_chartHessianForm g hg (-1) (Q := fun p q ↦
    letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(g p).toRiemannianMetric⟩
    IsStrictlyConvexAt q) fun p q α hq ↦ by
    let : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(g p).toRiemannianMetric⟩
    have hρ := isBoundaryDefiningFunctionOn_normal (n := n)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ (n + 1)) (n := ∞) α)
    rw [← forall_mul_hessian_pos_iff g (-1) α p hq, hρ.isStrictlyConvexAt_iff_forall_hessian_neg hq]
    simp only [neg_one_mul, neg_pos]

/-- **Strict concavity is open in a family of metrics.** For a family `g` of smooth Riemannian
metrics on `M` depending jointly `C¹` on a parameter `p ∈ P`, the set of pairs `(p, q)` such that
`∂M` is strictly concave at `q` for the metric `g p` is open in `P × ∂M`. -/
theorem isOpen_setOf_isStrictlyConcaveAt_family :
    IsOpen {z : P × (𝓡∂ (n + 1)).boundary M |
      letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g z.1).toRiemannianMetric⟩
      IsStrictlyConcaveAt z.2} :=
  isOpen_of_iff_chartHessianForm g hg 1 (Q := fun p q ↦
    letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(g p).toRiemannianMetric⟩
    IsStrictlyConcaveAt q) fun p q α hq ↦ by
    let : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(g p).toRiemannianMetric⟩
    have hρ := isBoundaryDefiningFunctionOn_normal (n := n)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ (n + 1)) (n := ∞) α)
    rw [← forall_mul_hessian_pos_iff g 1 α p hq, hρ.isStrictlyConcaveAt_iff_forall_hessian_pos hq]
    simp only [one_mul]

/-- **Stability of strict convexity on a compact set.** For a family `g` of smooth Riemannian
metrics on `M` depending jointly `C¹` on a parameter `p ∈ P`, if `∂M` is strictly convex for
`g p₀` at every point of a compact set `K ⊆ ∂M`, then it is strictly convex on `K` for `g p` for
every `p` near `p₀`. -/
theorem eventually_isStrictlyConvexOn_family
    {K : Set ((𝓡∂ (n + 1)).boundary M)} (hK : IsCompact K) {p₀ : P}
    (h : letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g p₀).toRiemannianMetric⟩
      IsStrictlyConvexOn K) :
    ∀ᶠ p in 𝓝 p₀,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g p).toRiemannianMetric⟩
      IsStrictlyConvexOn K := by
  have h' : ∀ q ∈ K, ∀ᶠ z in 𝓝 (p₀, q), z ∈ {z : P × (𝓡∂ (n + 1)).boundary M |
      letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g z.1).toRiemannianMetric⟩
      IsStrictlyConvexAt z.2} := fun q hq ↦ by
    let : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := ⟨(g p₀).toRiemannianMetric⟩
    exact (isOpen_setOf_isStrictlyConvexAt_family g hg).mem_nhds (isStrictlyConvexOn_iff.1 h q hq)
  refine (hK.eventually_forall_of_forall_eventually (P := fun p q ↦
    letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := ⟨(g p).toRiemannianMetric⟩
    IsStrictlyConvexAt q) h').mono fun p hp ↦ ?_
  let : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := ⟨(g p).toRiemannianMetric⟩
  exact isStrictlyConvexOn_iff.2 hp

/-- **Stability of a compact strictly convex boundary.** For a family `g` of smooth Riemannian
metrics on `M` depending jointly `C¹` on a parameter `p ∈ P`, if `∂M` is compact and strictly
convex for `g p₀`, then it is strictly convex for `g p` for every `p` near `p₀`. -/
theorem eventually_isStrictlyConvexBoundary_family [CompactSpace ((𝓡∂ (n + 1)).boundary M)]
    {p₀ : P}
    (h : letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g p₀).toRiemannianMetric⟩
      IsStrictlyConvexBoundary n M) :
    ∀ᶠ p in 𝓝 p₀,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g p).toRiemannianMetric⟩
      IsStrictlyConvexBoundary n M := by
  refine (eventually_isStrictlyConvexOn_family g hg isCompact_univ ?_).mono fun p hp ↦ ?_
  · let : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := ⟨(g p₀).toRiemannianMetric⟩
    exact isStrictlyConvexOn_iff.2 fun q _ ↦ isStrictlyConvexBoundary_iff.1 h q
  · let : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := ⟨(g p).toRiemannianMetric⟩
    exact isStrictlyConvexBoundary_iff.2 fun q ↦ isStrictlyConvexOn_iff.1 hp q (mem_univ q)

end TauCeti

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  (g : ContMDiffNondegenerateMetricFamily (𝓡∂ (n + 1)) M IP P)
  (hpos : ∀ q : P × M, ∀ v : TangentSpace (𝓡∂ (n + 1)) q.2,
    v ≠ 0 → 0 < g q v v)

/-- The boundary carries its native smooth manifold structure. -/
local instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
    ((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M

/-- Strict convexity is an open condition jointly in the smooth metric parameter and the
boundary point. The predicate is the existing strict-convexity predicate of the slice metric. -/
theorem isOpen_setOf_isStrictlyConvexAt :
    IsOpen {z : P × (𝓡∂ (n + 1)).boundary M |
      let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos z.1).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexAt z.2} := by
  have h := TauCeti.isOpen_setOf_forall_bilinear_bundle_apply_self_pos.preimage
    (g.continuous_boundarySecondFundamentalForm hpos)
  convert h using 1
  ext z
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos z.1).toRiemannianMetric⟩
  simp only [mem_preimage, mem_ofPred_eq, TauCeti.isStrictlyConvexAt_iff,
    LinearMap.toContinuousBilinearMap_apply, boundarySecondFundamentalForm_def]

/-- Strict convexity on a compact subset of the boundary is an open condition on the
smooth metric parameter. No compactness or separation assumption is needed on the parameter. -/
theorem _root_.IsCompact.isOpen_setOf_metricFamily_isStrictlyConvexOn
    {K : Set ((𝓡∂ (n + 1)).boundary M)} (hK : IsCompact K) :
    IsOpen {p : P |
      let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexOn K} := by
  have h := hK.isOpen_setOf_forall_mem_forall_bilinear_apply_self_pos
    (fun p q ↦ (g.boundarySecondFundamentalForm hpos p q).toContinuousBilinearMap)
    (g.continuous_boundarySecondFundamentalForm hpos)
  convert h using 1
  ext p
  let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
    ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
  simp only [mem_ofPred_eq, TauCeti.isStrictlyConvexOn_iff, TauCeti.isStrictlyConvexAt_iff,
    LinearMap.toContinuousBilinearMap_apply, boundarySecondFundamentalForm_def]

/-- A compact boundary that is strictly convex for one metric slice stays strictly convex
for all nearby parameters of a positive smooth native metric family. -/
theorem eventually_isStrictlyConvexBoundary
    [CompactSpace ((𝓡∂ (n + 1)).boundary M)] {p₀ : P}
    (hp₀ : let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p₀).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexBoundary n M) :
    ∀ᶠ p in nhds p₀,
      let : RiemannianBundle (TangentSpace (𝓡∂ (n + 1)) : M → Type _) :=
        ⟨(g.riemannianMetric hpos p).toRiemannianMetric⟩
      TauCeti.IsStrictlyConvexBoundary n M := by
  have hopen := IsCompact.isOpen_setOf_metricFamily_isStrictlyConvexOn g hpos
    (isCompact_univ : IsCompact (univ : Set ((𝓡∂ (n + 1)).boundary M)))
  rw [Filter.eventually_iff]
  simpa only [mem_ofPred_eq, TauCeti.isStrictlyConvexOn_univ_iff] using hopen.mem_nhds
    (by simpa only [mem_ofPred_eq, TauCeti.isStrictlyConvexOn_univ_iff] using hp₀)

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
