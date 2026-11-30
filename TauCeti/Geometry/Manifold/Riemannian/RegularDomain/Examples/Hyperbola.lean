/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.GraphEpigraph
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Uniform
public import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# The region above a hyperbola branch as a regular domain

The region `M = {y ≥ √(1 + x²)}` above the upper branch of the hyperbola `y² - x² = 1` in the
Euclidean plane is the region above the graph of `w(x) = √(1 + x²)` (`TauCeti.graphEpigraph`), a
regular domain whose boundary is the hyperbola branch. Since `w'(x) = x / √(1 + x²)` and
`w''(x) = (1 + x²)^{-3/2}`, the curvature of the branch at `(x, √(1 + x²))` is
`w'' / (1 + w'²)^{3/2} = (1 + 2x²)^{-3/2}`:

* the second fundamental form of the boundary is `(1 + 2x²)^{-3/2}` times its induced metric
  (`TauCeti.boundarySecondFundamentalForm_graphEpigraph_sqrt_one_add_sq`), and this is the
  principal curvature (`TauCeti.boundaryPrincipalCurvatures_graphEpigraph_sqrt_one_add_sq`);
* the boundary is strictly convex at every point
  (`TauCeti.isStrictlyConvexBoundary_graphEpigraph_sqrt_one_add_sq`);
* but there is no `c > 0` with `II ≥ c h` on the whole boundary
  (`TauCeti.not_exists_pos_mul_le_boundarySecondFundamentalForm_graphEpigraph_sqrt_one_add_sq`),
  since the curvature tends to `0` as `|x| → ∞`.

So the uniform bound for a compact strictly convex boundary
(`TauCeti.IsStrictlyConvexBoundary.exists_pos_le_boundaryPrincipalCurvatures`) needs the
compactness of the boundary, and indeed the hyperbola branch is not compact
(`TauCeti.not_compactSpace_boundary_graphEpigraph_sqrt_one_add_sq`).
-/

public section

open Bundle Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The curvature `w'' / (1 + w'²)^{3/2}` of the graph of `w(x) = √(1 + x²)` at `x` is
`(1 + 2x²)^{-3/2}`. -/
theorem curvature_sqrt_one_add_sq (x : ℝ) :
    deriv^[2] (fun x : ℝ ↦ √(1 + x ^ 2)) x /
        √(1 + deriv (fun x : ℝ ↦ √(1 + x ^ 2)) x ^ 2) ^ 3 =
      (√(1 + 2 * x ^ 2) ^ 3)⁻¹ := by
  rw [Real.iter_deriv_two_sqrt_one_add_sq, (Real.hasDerivAt_sqrt_one_add_sq x).deriv]
  have hpos : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have ht : √(1 + (x / √(1 + x ^ 2)) ^ 2) = √(1 + 2 * x ^ 2) / √(1 + x ^ 2) := by
    have h2 : 1 + (x / √(1 + x ^ 2)) ^ 2 = (1 + 2 * x ^ 2) / √(1 + x ^ 2) ^ 2 := by
      rw [div_pow, hs]
      field_simp
      ring
    rw [h2, Real.sqrt_div (by positivity), Real.sqrt_sq hpos.le]
  rw [ht]
  field_simp

/-- **The second fundamental form of the hyperbola branch.** At `q = (x, √(1 + x²))` the second
fundamental form of the boundary of `{y ≥ √(1 + x²)}` is `(1 + 2x²)^{-3/2}` times its induced
metric. -/
theorem boundarySecondFundamentalForm_graphEpigraph_sqrt_one_add_sq
    (q : letI := graphEpigraphChartedSpace Real.contDiff_sqrt_one_add_sq
      (𝓡∂ (1 + 1)).boundary (graphEpigraph fun x : ℝ ↦ √(1 + x ^ 2))) :
    letI := graphEpigraphChartedSpace Real.contDiff_sqrt_one_add_sq
    haveI := isManifold_graphEpigraph Real.contDiff_sqrt_one_add_sq
    letI := graphEpigraphRiemannianBundle Real.contDiff_sqrt_one_add_sq
    haveI := isContMDiffRiemannianBundle_graphEpigraph Real.contDiff_sqrt_one_add_sq
    boundarySecondFundamentalForm q =
      (√(1 + 2 * (q : ℝ²) 0 ^ 2) ^ 3)⁻¹ • boundaryInducedForm q := by
  rw [boundarySecondFundamentalForm_graphEpigraph_eq_smul, curvature_sqrt_one_add_sq]

/-- **The principal curvature of the hyperbola branch** at `q = (x, √(1 + x²))` is
`(1 + 2x²)^{-3/2}`. -/
theorem boundaryPrincipalCurvatures_graphEpigraph_sqrt_one_add_sq
    (q : letI := graphEpigraphChartedSpace Real.contDiff_sqrt_one_add_sq
      (𝓡∂ (1 + 1)).boundary (graphEpigraph fun x : ℝ ↦ √(1 + x ^ 2))) (i : Fin 1) :
    letI := graphEpigraphChartedSpace Real.contDiff_sqrt_one_add_sq
    haveI := isManifold_graphEpigraph Real.contDiff_sqrt_one_add_sq
    letI := graphEpigraphRiemannianBundle Real.contDiff_sqrt_one_add_sq
    haveI := isContMDiffRiemannianBundle_graphEpigraph Real.contDiff_sqrt_one_add_sq
    boundaryPrincipalCurvatures q i = (√(1 + 2 * (q : ℝ²) 0 ^ 2) ^ 3)⁻¹ := by
  let := graphEpigraphChartedSpace Real.contDiff_sqrt_one_add_sq
  have := isManifold_graphEpigraph Real.contDiff_sqrt_one_add_sq
  let := graphEpigraphRiemannianBundle Real.contDiff_sqrt_one_add_sq
  have := isContMDiffRiemannianBundle_graphEpigraph Real.contDiff_sqrt_one_add_sq
  exact boundaryPrincipalCurvatures_eq_of_boundaryWeingarten_eq_smul
    ((boundaryWeingarten_eq_smul_id_iff q _).2
      (boundarySecondFundamentalForm_graphEpigraph_sqrt_one_add_sq q)) i

/-- **The hyperbola branch is strictly convex**: the boundary of `{y ≥ √(1 + x²)}` is strictly
convex at every point. -/
theorem isStrictlyConvexBoundary_graphEpigraph_sqrt_one_add_sq :
    letI := graphEpigraphChartedSpace Real.contDiff_sqrt_one_add_sq
    haveI := isManifold_graphEpigraph Real.contDiff_sqrt_one_add_sq
    letI := graphEpigraphRiemannianBundle Real.contDiff_sqrt_one_add_sq
    haveI := isContMDiffRiemannianBundle_graphEpigraph Real.contDiff_sqrt_one_add_sq
    IsStrictlyConvexBoundary 1 (graphEpigraph fun x : ℝ ↦ √(1 + x ^ 2)) := by
  let := graphEpigraphChartedSpace Real.contDiff_sqrt_one_add_sq
  have := isManifold_graphEpigraph Real.contDiff_sqrt_one_add_sq
  let := graphEpigraphRiemannianBundle Real.contDiff_sqrt_one_add_sq
  have := isContMDiffRiemannianBundle_graphEpigraph Real.contDiff_sqrt_one_add_sq
  refine isStrictlyConvexBoundary_iff.2 fun q ↦ ?_
  rw [isStrictlyConvexAt_graphEpigraph_iff, Real.iter_deriv_two_sqrt_one_add_sq]
  positivity

/-- **No uniform convexity bound on the hyperbola branch.** Although the boundary of
`{y ≥ √(1 + x²)}` is strictly convex everywhere, there is no `c > 0` with `II_q(u, u) ≥ c h_q(u, u)`
for all `q` and `u`: the curvature `(1 + 2x²)^{-3/2}` tends to `0` as `|x| → ∞`. -/
theorem not_exists_pos_mul_le_boundarySecondFundamentalForm_graphEpigraph_sqrt_one_add_sq :
    letI := graphEpigraphChartedSpace Real.contDiff_sqrt_one_add_sq
    haveI := isManifold_graphEpigraph Real.contDiff_sqrt_one_add_sq
    letI := graphEpigraphRiemannianBundle Real.contDiff_sqrt_one_add_sq
    haveI := isContMDiffRiemannianBundle_graphEpigraph Real.contDiff_sqrt_one_add_sq
    ¬∃ c > 0, ∀ (q : (𝓡∂ (1 + 1)).boundary (graphEpigraph fun x : ℝ ↦ √(1 + x ^ 2)))
      (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q),
      c * boundaryInducedForm q u u ≤ boundarySecondFundamentalForm q u u := by
  let := graphEpigraphChartedSpace Real.contDiff_sqrt_one_add_sq
  have := isManifold_graphEpigraph Real.contDiff_sqrt_one_add_sq
  let := graphEpigraphRiemannianBundle Real.contDiff_sqrt_one_add_sq
  have := isContMDiffRiemannianBundle_graphEpigraph Real.contDiff_sqrt_one_add_sq
  rintro ⟨c, hc, h⟩
  -- At `x = 1/c + 1` the curvature `(1 + 2x²)^{-3/2}` is below `c`.
  set x : ℝ := 1 / c + 1 with hx
  have hx1 : 1 < x := by rw [hx]; linarith [one_div_pos.2 hc]
  have hsx : x ≤ √(1 + 2 * x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hκ : (√(1 + 2 * x ^ 2) ^ 3)⁻¹ < c := by
    have h3 : x ≤ √(1 + 2 * x ^ 2) ^ 3 :=
      (le_self_pow₀ hx1.le (by norm_num)).trans (pow_le_pow_left₀ (by linarith) hsx 3)
    rw [inv_lt_comm₀ (by positivity) hc]
    calc c⁻¹ = 1 / c := (one_div c).symm
      _ < x := by rw [hx]; linarith
      _ ≤ _ := h3
  have hmem : (!₂[x, √(1 + x ^ 2)] : ℝ²) ∈ graphEpigraph fun x : ℝ ↦ √(1 + x ^ 2) := by
    rw [mem_graphEpigraph_iff]
    simp
  have hbd : (⟨!₂[x, √(1 + x ^ 2)], hmem⟩ : graphEpigraph fun x : ℝ ↦ √(1 + x ^ 2)) ∈
      (𝓡∂ (1 + 1)).boundary (graphEpigraph fun x : ℝ ↦ √(1 + x ^ 2)) := by
    rw [boundary_graphEpigraph, mem_ofPred_eq]
    simp
  let q : (𝓡∂ (1 + 1)).boundary (graphEpigraph fun x : ℝ ↦ √(1 + x ^ 2)) := ⟨⟨_, hmem⟩, hbd⟩
  let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) q := EuclideanSpace.single 0 1
  have hu : u ≠ 0 := (PiLp.single_eq_zero_iff 2 0).not.2 one_ne_zero
  have hle := h q u
  rw [boundarySecondFundamentalForm_graphEpigraph_sqrt_one_add_sq q, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul] at hle
  have hq0 : (q : ℝ²) 0 = x := by simp [q]
  rw [hq0] at hle
  exact absurd (le_of_mul_le_mul_right hle (boundaryInducedForm_self_pos q hu)) (not_le.2 hκ)

/-- **The hyperbola branch is not compact**, as the uniform convexity bound for compact strictly
convex boundaries shows: the boundary of `{y ≥ √(1 + x²)}` is strictly convex, without a uniform
bound. -/
theorem not_compactSpace_boundary_graphEpigraph_sqrt_one_add_sq :
    letI := graphEpigraphChartedSpace Real.contDiff_sqrt_one_add_sq
    ¬CompactSpace ((𝓡∂ (1 + 1)).boundary (graphEpigraph fun x : ℝ ↦ √(1 + x ^ 2))) := by
  let := graphEpigraphChartedSpace Real.contDiff_sqrt_one_add_sq
  have : IsManifold (𝓡∂ (1 + 1)) ∞ (graphEpigraph fun x : ℝ ↦ √(1 + x ^ 2)) :=
    isManifold_graphEpigraph Real.contDiff_sqrt_one_add_sq
  let := graphEpigraphRiemannianBundle Real.contDiff_sqrt_one_add_sq
  have := isContMDiffRiemannianBundle_graphEpigraph Real.contDiff_sqrt_one_add_sq
  have hconv := isStrictlyConvexBoundary_graphEpigraph_sqrt_one_add_sq
  -- The exponent is typed so that the bundle's topology is found before numerals are defaulted.
  have : IsContMDiffRiemannianBundle (𝓡∂ (1 + 1)) 1 (EuclideanSpace ℝ (Fin (1 + 1)))
      (fun p : graphEpigraph (fun x : ℝ ↦ √(1 + x ^ (2 : ℕ))) ↦ TangentSpace (𝓡∂ (1 + 1)) p) :=
    .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ (1 + 1)) 2 (graphEpigraph fun x : ℝ ↦ √(1 + x ^ 2)) :=
    .of_le (n := ∞) (by simp)
  intro hK
  exact not_exists_pos_mul_le_boundarySecondFundamentalForm_graphEpigraph_sqrt_one_add_sq
    hconv.exists_pos_mul_boundaryInducedForm_le_boundarySecondFundamentalForm

end TauCeti
