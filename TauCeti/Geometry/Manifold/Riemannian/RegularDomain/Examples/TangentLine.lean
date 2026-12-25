/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.CentredBall.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.CentredExterior
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.GraphEpigraph.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Geodesic.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Contact of tangent lines with balls, exteriors of balls and regions above graphs

Examples for the second-order contact of geodesics with the boundary, in Euclidean space, where
the geodesics are the affine lines. Write `ι : ∂M → M` and `j : M → E` for the inclusions.

* For the closed ball `M = {‖x - c‖ ≤ R}` and a line `γ t = q + t v` tangent to the sphere at `q`,
  the defining function `ρ = R² - ‖x - c‖²` has `(ρ ∘ γ)''(0) = -2 ‖v‖²`, and this is
  `-|grad ρ| II_q(v, v)` (`TauCeti.deriv_deriv_sq_sub_norm_add_smul_sub_sq`,
  `TauCeti.norm_mgradient_mul_boundarySecondFundamentalForm_closedBallSublevel`).
* The boundary of the exterior `M = {‖x - c‖ ≥ R}` is strictly concave, and for every vector tangent
  to it there is a geodesic of `M` on all of `ℝ` with this initial velocity
  (`TauCeti.exists_isGeodesicCurveOnFrom_univ_closedExteriorSublevel_of_tangent`).
* For every vector tangent to the boundary of the half-plane `{y ≥ 0}`, where `II = 0`, there is a
  geodesic on all of `ℝ` with this initial velocity which stays in the boundary
  (`TauCeti.exists_isGeodesicCurveOnFrom_univ_graphEpigraph_zero_of_tangent`).
* In `{y ≥ x⁴}` the second fundamental form vanishes at the origin, so the boundary is not strictly
  convex there, and still no geodesic on a neighbourhood of `0` within `[0, ∞)` starts at the origin
  with a nonzero velocity tangent to the boundary
  (`TauCeti.boundarySecondFundamentalForm_graphEpigraph_pow_four_eq_zero`,
  `TauCeti.not_exists_isGeodesicCurveOnFrom_graphEpigraph_pow_four`). That tangent geodesics leave
  does not imply strict convexity.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (c : E) {R : ℝ} (hR : 0 < R) (hn : finrank ℝ E = n + 1)

omit [FiniteDimensional ℝ E] in
/-- Along any line `s ↦ q + s v`, the defining function `R² - ‖x - c‖²` of the closed ball has
second derivative `-2 ‖v‖²` at every parameter `t`. The line need not be tangent to the sphere
`‖x - c‖ = R`. -/
theorem deriv_deriv_sq_sub_norm_add_smul_sub_sq (c q v : E) (R t : ℝ) :
    deriv (deriv fun s : ℝ ↦ R ^ 2 - ‖q + s • v - c‖ ^ 2) t = -2 * ‖v‖ ^ 2 := by
  have h : (fun s : ℝ ↦ R ^ 2 - ‖q + s • v - c‖ ^ 2) =
      fun s ↦ (R ^ 2 - ‖q - c‖ ^ 2) + -2 * ⟪v, q - c⟫ * s + -‖v‖ ^ 2 * s ^ 2 :=
    funext fun s ↦ by rw [norm_add_smul_sub_sq]; ring
  rw [h, deriv_deriv_quadratic]
  ring

/-- For the closed ball `{‖x - c‖ ≤ R}` and its defining function `ρ = R² - ‖x - c‖²`,
`|grad ρ| II_q(u, u) = 2 ‖dj dι u‖²` at a boundary point `q`. -/
theorem norm_mgradient_mul_boundarySecondFundamentalForm_closedBallSublevel
    (q : letI := closedBallSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)})
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := closedBallSublevelChartedSpace c hR hn
    haveI := isManifold_closedBallSublevel c hR hn
    letI := closedBallSublevelRiemannianBundle c hR hn
    haveI := isContMDiffRiemannianBundle_closedBallSublevel c hR hn
    ‖Manifold.mgradient 𝓘(ℝ, E) (fun x : E ↦ R ^ (2 : ℕ) - ‖x - c‖ ^ (2 : ℕ))
        ((q : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) : E)‖ *
        boundarySecondFundamentalForm q u u =
      2 * ‖(mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} → E) q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} →
            {x : E | ‖x - c‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) q u) : E)‖ ^ 2 := by
  rw [boundarySecondFundamentalForm_closedBallSublevel_apply, Manifold.mgradient_const_sub,
    norm_neg, Manifold.norm_mgradient_norm_sub_sq_model_space,
    norm_sub_eq_of_mem_boundary_closedBallSublevel c hR hn q, real_inner_self_eq_norm_sq]
  field_simp

/-- **Tangent lines stay in the exterior of a ball.** In the closed exterior `{‖x - c‖ ≥ R}` with
the flat metric, for every vector `u` tangent to the boundary sphere at `q` there is a geodesic on
all of `ℝ` which starts at `q` with velocity `dι u`. -/
theorem exists_isGeodesicCurveOnFrom_univ_closedExteriorSublevel_of_tangent
    (q : letI := closedExteriorSublevelChartedSpace c hR hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)})
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := closedExteriorSublevelChartedSpace c hR hn
    haveI := isManifold_closedExteriorSublevel c hR hn
    letI := closedExteriorSublevelRiemannianBundle c hR hn
    ∃ γ : ℝ → {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)},
      Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ univ q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)} →
            {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) q u) := by
  let := closedExteriorSublevelChartedSpace c hR hn
  have := isManifold_closedExteriorSublevel c hR hn
  let := closedExteriorSublevelRiemannianBundle c hR hn
  have hreg := isRegularValue_neg_norm_sub_sq c (neg_ne_zero.2 (pow_ne_zero 2 hR.ne'))
  -- The image `v` of `dι u` in `E` is orthogonal to `q - c`.
  set v : E := mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
    (Subtype.val : {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)} → E) q
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)} →
        {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) q u)
  have hv : ⟪((q : {x : E | -‖x - c‖ ^ (2 : ℕ) ≤ -R ^ (2 : ℕ)}) : E) - c, v⟫ = 0 := by
    have h0 := (mvfderiv_mfderiv_subtypeVal_scalarRegularSublevel_eq_zero_iff
      ((contMDiff_neg_norm_sub_sq c).of_le (by simp)) hn hreg _).2
      (mfderiv_subtypeVal_mem_boundaryTangentSpace q u)
    rw [← Manifold.inner_mgradient, Manifold.inner_tangentSpace_vectorSpace,
      Manifold.fromTangentSpace_mgradient_neg_norm_sub_sq_model_space, inner_neg_left,
      real_inner_smul_left] at h0
    exact (mul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_left two_ne_zero
  obtain ⟨γ, -, hγ⟩ := exists_isGeodesicCurveOnFrom_scalarRegularSublevel_of_mapsTo
    (contMDiff_neg_norm_sub_sq c) hreg hn (Manifold.isGeodesicCurveOnFrom_add_smul _ v)
    fun t _ ↦ by
      have h := norm_add_smul_sub_sq_sub_sq_of_inner_eq_zero
        (norm_sub_eq_of_mem_boundary_closedExteriorSublevel c hR hn q) hv t
      have : 0 ≤ t ^ 2 * ‖v‖ ^ 2 := by positivity
      exact neg_le_neg (sub_nonneg.1 (this.trans h.ge))
  exact ⟨γ, hγ⟩

end Sphere

section Graph

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

/-- **Tangent lines of a half-plane stay in the boundary.** In the half-plane `{y ≥ 0}` with the
flat metric, for every vector `u` tangent to the boundary at `q` there is a geodesic on all of `ℝ`
which starts at `q` with velocity `dι u` and stays in the boundary. -/
theorem exists_isGeodesicCurveOnFrom_univ_graphEpigraph_zero_of_tangent
    (q : letI := graphEpigraphChartedSpace (w := fun _ ↦ 0) contDiff_const
      (𝓡∂ (1 + 1)).boundary (graphEpigraph fun _ ↦ 0))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q) :
    letI := graphEpigraphChartedSpace (w := fun _ ↦ 0) contDiff_const
    haveI := isManifold_graphEpigraph (w := fun _ ↦ 0) contDiff_const
    letI := graphEpigraphRiemannianBundle (w := fun _ ↦ 0) contDiff_const
    ∃ γ : ℝ → graphEpigraph fun _ ↦ 0,
      Manifold.IsGeodesicCurveOnFrom (𝓡∂ (1 + 1)) γ univ q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ (1 + 1))
          (Subtype.val : (𝓡∂ (1 + 1)).boundary (graphEpigraph fun _ ↦ 0) →
            graphEpigraph fun _ ↦ 0) q u) ∧
      ∀ t, γ t ∈ (𝓡∂ (1 + 1)).boundary (graphEpigraph fun _ ↦ 0) := by
  have hw : ContDiff ℝ ∞ fun _ : ℝ ↦ (0 : ℝ) := contDiff_const
  let := graphEpigraphChartedSpace hw
  have := isManifold_graphEpigraph hw
  let := graphEpigraphRiemannianBundle hw
  set v : ℝ² := mfderiv (𝓡∂ (1 + 1)) 𝓘(ℝ, ℝ²) (Subtype.val : graphEpigraph (fun _ ↦ 0) → ℝ²) q
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ (1 + 1))
      (Subtype.val : (𝓡∂ (1 + 1)).boundary (graphEpigraph fun _ ↦ 0) →
        graphEpigraph fun _ ↦ 0) q u) with hv_def
  have hv : EuclideanSpace.proj (1 : Fin 2) v = 0 := by
    rw [hv_def, proj_one_mfderiv_graphEpigraph hw q u, deriv_const', zero_mul]
  simp only [PiLp.proj_apply] at hv
  have hq : ((q : graphEpigraph fun _ ↦ 0) : ℝ²) 1 = 0 :=
    (Set.ext_iff.1 (boundary_graphEpigraph hw) q).1 q.property
  have hline (t : ℝ) : (((q : graphEpigraph fun _ ↦ 0) : ℝ²) + t • v) 1 = 0 := by
    simp [hq, hv]
  obtain ⟨γ, hγ, h⟩ := exists_isGeodesicCurveOnFrom_scalarRegularSublevel_of_mapsTo
    (contMDiff_graphSub hw) (isRegularValue_graphSub (hw.differentiable (by simp)) 0)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    (Manifold.isGeodesicCurveOnFrom_add_smul _ v)
    fun t _ ↦ mem_graphEpigraph_iff.2 (hline t).ge
  refine ⟨γ, h, fun t ↦ ?_⟩
  rw [boundary_graphEpigraph hw]
  exact (congrArg (fun p : ℝ² ↦ p 1) (hγ (mem_univ t))).trans (hline t)

variable {q : letI := graphEpigraphChartedSpace (w := fun x ↦ x ^ 4) (contDiff_id.pow 4)
  (𝓡∂ (1 + 1)).boundary (graphEpigraph fun x ↦ x ^ 4)}

/-- The second fundamental form of the boundary of `{y ≥ x⁴}` vanishes at the origin. -/
theorem boundarySecondFundamentalForm_graphEpigraph_pow_four_eq_zero
    (hq : ((q : graphEpigraph fun x ↦ x ^ 4) : ℝ²) = 0) :
    letI := graphEpigraphChartedSpace (w := fun x ↦ x ^ 4) (contDiff_id.pow 4)
    haveI := isManifold_graphEpigraph (w := fun x ↦ x ^ 4) (contDiff_id.pow 4)
    letI := graphEpigraphRiemannianBundle (w := fun x ↦ x ^ 4) (contDiff_id.pow 4)
    haveI := isContMDiffRiemannianBundle_graphEpigraph (w := fun x ↦ x ^ 4) (contDiff_id.pow 4)
    boundarySecondFundamentalForm q = 0 := by
  have h2 : deriv^[2] (fun x : ℝ ↦ x ^ 4) 0 = 0 := by simp
  ext u u'
  rw [boundarySecondFundamentalForm_graphEpigraph_apply, hq, PiLp.zero_apply, h2]
  simp

/-- **Leaving does not imply strict convexity.** At the origin, where the second fundamental form of
the boundary of `{y ≥ x⁴}` vanishes, no geodesic of `{y ≥ x⁴}` on a neighbourhood of `0` within
`[0, ∞)` starts with a nonzero initial velocity tangent to the boundary: along the tangent line,
`y - x⁴` is `-t⁴ v₀⁴`. -/
theorem not_exists_isGeodesicCurveOnFrom_graphEpigraph_pow_four
    (hq : ((q : graphEpigraph fun x ↦ x ^ 4) : ℝ²) = 0)
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q} (hu : u ≠ 0) {s : Set ℝ}
    (hs : s ∈ 𝓝[≥] 0) :
    letI := graphEpigraphChartedSpace (w := fun x ↦ x ^ 4) (contDiff_id.pow 4)
    haveI := isManifold_graphEpigraph (w := fun x ↦ x ^ 4) (contDiff_id.pow 4)
    letI := graphEpigraphRiemannianBundle (w := fun x ↦ x ^ 4) (contDiff_id.pow 4)
    ¬ ∃ γ : ℝ → graphEpigraph fun x ↦ x ^ 4, Manifold.IsGeodesicCurveOnFrom (𝓡∂ (1 + 1)) γ s q
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ (1 + 1))
        (Subtype.val : (𝓡∂ (1 + 1)).boundary (graphEpigraph fun x ↦ x ^ 4) →
          graphEpigraph fun x ↦ x ^ 4) q u) := by
  have hw : ContDiff ℝ ∞ fun x : ℝ ↦ x ^ 4 := contDiff_id.pow 4
  let := graphEpigraphChartedSpace hw
  have := isManifold_graphEpigraph hw
  let := graphEpigraphRiemannianBundle hw
  rintro ⟨γ, h⟩
  obtain ⟨ε, hε, hεs⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hs
  replace hε : 0 < ε := mem_Ioi.1 hε
  have hε0 : (0 : ℝ) ∈ Ico 0 ε := left_mem_Ico.2 hε
  have ht : ε / 2 ∈ Ico 0 ε := ⟨by positivity, by linarith⟩
  set v : ℝ² := NormedSpace.fromTangentSpace (𝕜 := ℝ) ((q : graphEpigraph fun x ↦ x ^ 4) : ℝ²)
    (mfderiv (𝓡∂ (1 + 1)) 𝓘(ℝ, ℝ²) (Subtype.val : graphEpigraph (fun x ↦ x ^ 4) → ℝ²) q
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ (1 + 1))
        (Subtype.val : (𝓡∂ (1 + 1)).boundary (graphEpigraph fun x ↦ x ^ 4) →
          graphEpigraph fun x ↦ x ^ 4) q u)) with hv_def
  have hd : deriv (fun x : ℝ ↦ x ^ 4) (((q : graphEpigraph fun x ↦ x ^ 4) : ℝ²) 0) = 0 := by
    simp [hq]
  have hv0 : EuclideanSpace.proj (0 : Fin 2) v ≠ 0 := by
    rw [hv_def, NormedSpace.fromTangentSpace_apply]
    exact proj_zero_mfderiv_graphEpigraph_ne_zero hw q hu
  have hv1 : EuclideanSpace.proj (1 : Fin 2) v = 0 := by
    rw [hv_def, NormedSpace.fromTangentSpace_apply, proj_one_mfderiv_graphEpigraph hw q u, hd,
      zero_mul]
  simp only [PiLp.proj_apply] at hv0 hv1
  have hγ : ((γ (ε / 2) : graphEpigraph fun x ↦ x ^ 4) : ℝ²) =
      ((q : graphEpigraph fun x ↦ x ^ 4) : ℝ²) + (ε / 2) • v :=
    (isGeodesicCurveOnFrom_graphEpigraph_iff hw (uniqueDiffOn_Ico _ _) isPreconnected_Ico
      hε0).1 (h.mono (uniqueDiffOn_Ico _ _) hεs hε0) ht
  rw [hq, zero_add] at hγ
  have hmem := mem_graphEpigraph_iff.1 (γ (ε / 2)).property
  rw [hγ, PiLp.smul_apply, PiLp.smul_apply, hv1, smul_zero, smul_eq_mul] at hmem
  exact hmem.not_gt (by positivity)

end Graph

end TauCeti
