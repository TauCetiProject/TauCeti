/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Basic
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Analysis.Normed.Affine.Simplex
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.FDeriv
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.LinearAlgebra.AffineSpace.Basis

/-!
# Smooth triangulations of spheres by radial projection

Let `E` be a real inner product space of dimension `n + 1` and `b` an affine basis of `E`, indexed
by `Fin (n + 2)`, whose convex hull, a full-dimensional simplex, has the origin in its interior. A
point of the realization of the boundary `∂Δⁿ⁺¹` of the standard `(n + 1)`-simplex
(`AbstractSimplicialComplex.standardSuccSimplexBoundary n`) has barycentric coordinates `x`, and
`∑ i, x i • b i` is the corresponding point on the frontier of the simplex. Projecting it radially
onto the unit sphere gives a homeomorphism `|∂Δⁿ⁺¹| ≃ₜ Sⁿ`
(`AffineBasis.realizationBoundaryHomeomorphSphere`, in
`TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere`). It is an analytic smooth
triangulation of the sphere with its standard manifold structure
(`AffineBasis.isSmoothTriangulation_realizationBoundaryHomeomorphSphere`): on each closed face it
is the analytic map `v ↦ v / ‖v‖` composed with a linear map, and its differential is injective
because the affine span of a proper face of the simplex misses the origin
(`NormedSpace.eq_zero_of_fderiv_normalize_apply_eq_zero`). The definition of a
smooth triangulation asks for smoothness on each closed face only, not across the edges of the
simplex.

For `n = 1` this is the triangulation of the circle by `∂Δ²`, sending each edge radially onto an
arc, and for `n = 2` the triangulation of `S²` by the radially projected boundary of a
tetrahedron. Every unit sphere has such a triangulation
(`TauCeti.exists_isSmoothTriangulation_sphere`): translate any affine basis by its centroid.

## Main results

* `AffineBasis.isSmoothTriangulation_realizationBoundaryHomeomorphSphere`: the radial projection
  `|∂Δⁿ⁺¹| ≃ₜ Sⁿ` is an analytic smooth triangulation of the unit sphere.
* `TauCeti.exists_isSmoothTriangulation_sphere`: the unit sphere of an `(n + 1)`-dimensional
  inner product space has an analytic triangulation by `∂Δⁿ⁺¹`.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Definition 8.3 (`Cʳ` triangulations).
-/

public section

noncomputable section

open Set Function Metric Module NormedSpace Topology AbstractSimplicialComplex TauCeti.SetLike
open scoped Manifold ContDiff RealInnerProductSpace

namespace AffineBasis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = n + 1)]

/-- Read in `E`, the direction map `TauCeti.sphereDirection e` has the derivative of `v ↦ v / ‖v‖`:
a direction its derivative kills is killed by the latter. At the origin both derivatives vanish. -/
private theorem fderiv_normalize_apply_eq_zero (e : sphere (0 : E) 1) {x h : E}
    (hh0 : mfderiv 𝓘(ℝ, E) (𝓡 n) (TauCeti.sphereDirection e) x h = 0) :
    fderiv ℝ NormedSpace.normalize x h = 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [fderiv_normalize_zero]
  set ρ := TauCeti.sphereDirection e
  have hρx : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) ρ x :=
    (TauCeti.contMDiffAt_sphereDirection (m := 1) e hx0).mdifferentiableAt one_ne_zero
  have hcoe : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (ρ x) :=
    (contMDiff_coe_sphere (m := 1) (n := n)).mdifferentiableAt one_ne_zero
  have heq : NormedSpace.normalize =ᶠ[𝓝 x] ((↑) : sphere (0 : E) 1 → E) ∘ ρ :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx0) fun v hv =>
      (TauCeti.coe_sphereDirection_of_ne_zero e hv).symm
  set A := mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) (ρ x)
  set B := mfderiv 𝓘(ℝ, E) (𝓡 n) ρ x
  have hcomp : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (((↑) : sphere (0 : E) 1 → E) ∘ ρ) x (A.comp B) :=
    hcoe.hasMFDerivAt.comp x hρx.hasMFDerivAt
  have hN : HasFDerivAt (((↑) : sphere (0 : E) 1 → E) ∘ ρ) (fderiv ℝ NormedSpace.normalize x) x :=
    ((contDiffAt_normalize (n := 1) hx0).differentiableAt one_ne_zero).hasFDerivAt
      |>.congr_of_eventuallyEq heq.symm
  refine (DFunLike.congr_fun (hasMFDerivAt_unique hcomp hN.hasMFDerivAt) h).symm.trans ?_
  exact (congrArg A hh0).trans (map_zero A)

variable {b : AffineBasis (Fin (n + 2)) ℝ E} (h0 : (0 : E) ∈ interior (convexHull ℝ (range b)))

/-- **Radially projected simplex boundaries are smooth triangulations.** For an affine basis `b` of
the `(n + 1)`-dimensional inner product space `E` whose convex hull has the origin in its interior,
the radial projection `|∂Δⁿ⁺¹| ≃ₜ Sⁿ` of the boundary of the simplex onto the unit sphere is an
analytic triangulation of the sphere: on every closed face it is analytic with injective
differential. -/
theorem isSmoothTriangulation_realizationBoundaryHomeomorphSphere :
    TauCeti.IsSmoothTriangulation (𝓡 n) ω (realizationBoundaryHomeomorphSphere h0) := by
  classical
  rw [TauCeti.isSmoothTriangulation_iff]
  intro σ
  have hpos : ∀ i, 0 < b.coord i 0 := by simpa [b.interior_convexHull] using h0
  have hσ : σ.val ≠ Finset.univ :=
    (mem_standardSuccSimplexBoundary_iff.mp σ.property).2.ne
  -- A total map into the sphere which is `v ↦ v / ‖v‖` away from the origin.
  let ρ : E → sphere (0 : E) 1 := TauCeti.sphereDirection
    (realizationBoundaryHomeomorphSphere h0 (vertex (standardSuccSimplexBoundary n) 0))
  have hρsmooth : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ω ρ {v : E | v ≠ 0} := fun x hx =>
    (TauCeti.contMDiffAt_sphereDirection _ hx).contMDiffWithinAt
  -- The vertices of the face, an affinely independent family whose affine span misses `0`: a
  -- barycentric coordinate missing from the face vanishes on it, but is positive at `0`.
  let p : σ.val → E := fun a => b a
  have hp : AffineIndependent ℝ p := b.ind.comp_embedding (Function.Embedding.subtype _)
  have h0span : (0 : E) ∉ affineSpan ℝ (range p) := by
    obtain ⟨j, -, hj⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hσ)
    rw [show range p = b '' (σ.val : Set (Fin (n + 2))) by ext; simp [p],
      b.mem_affineSpan_image_iff]
    exact fun h => (hpos j).ne' (h j hj)
  have hhull : convexHull ℝ (range p) ⊆ {v : E | v ≠ 0} := fun v hv hv0 =>
    h0span (hv0 ▸ convexHull_subset_affineSpan _ hv)
  have hface : (realizationBoundaryHomeomorphSphere h0 ∘ faceInclusion _ σ) =
      fun y : StandardSimplex σ.val =>
        ρ (Fintype.linearCombination ℝ p fun a => y.val a) := by
    funext y
    have hsum : Fintype.linearCombination ℝ p (fun a => y.val a) =
        ∑ i, (faceInclusion _ σ y).val i • b i := by
      rw [Fintype.linearCombination_apply, faceInclusion_val]
      rw [Finset.sum_coe_sort σ.val fun i => y.val i • b i]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [Finsupp.notMem_support_iff.mp fun h => hi (StandardSimplex.support_subset y h),
        zero_smul]
    -- The point lies on the frontier of the simplex, which misses the interior point `0`.
    have hne : Fintype.linearCombination ℝ p (fun a => y.val a) ≠ 0 := hsum ▸ fun h =>
      (sum_smul_mem_frontier_convexHull b (faceInclusion _ σ y)).2 (h.symm ▸ h0)
    refine Subtype.ext ?_
    rw [comp_apply, coe_realizationBoundaryHomeomorphSphere_apply,
      TauCeti.coe_sphereDirection_of_ne_zero _ hne, hsum]
  rw [hface]
  refine TauCeti.isSimplexImmersion_comp_linearCombination hp (hρsmooth.mono hhull) fun x hx => ?_
  have hx0 : x ≠ 0 := hhull hx
  have hρx : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) ρ x :=
    (TauCeti.contMDiffAt_sphereDirection (m := 1) _ hx0).mdifferentiableAt one_ne_zero
  refine ⟨mfderiv 𝓘(ℝ, E) (𝓡 n) ρ x, hρx.hasMFDerivAt.hasMFDerivWithinAt, fun h hh hh0 => ?_⟩
  refine eq_zero_of_fderiv_normalize_apply_eq_zero h0span (convexHull_subset_affineSpan _ hx)
    ?_ (fderiv_normalize_apply_eq_zero _ hh0)
  rwa [direction_affineSpan]

end AffineBasis

namespace TauCeti

/-- **Smooth triangulations of spheres.** The unit sphere of an `(n + 1)`-dimensional real inner
product space has an analytic triangulation by the boundary `∂Δⁿ⁺¹` of the standard
`(n + 1)`-simplex: the radial projection of the boundary of any simplex with the origin in its
interior. -/
theorem exists_isSmoothTriangulation_sphere {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = n + 1)] :
    ∃ f : Realization (standardSuccSimplexBoundary n) ≃ₜ sphere (0 : E) 1,
      IsSmoothTriangulation (𝓡 n) ω f := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  obtain ⟨b, h0⟩ := AffineBasis.exists_mem_interior_convexHull (ι := Fin (n + 2))
    (by simp [(Fact.out : finrank ℝ E = n + 1)]) (0 : E)
  exact ⟨_, AffineBasis.isSmoothTriangulation_realizationBoundaryHomeomorphSphere h0⟩

end TauCeti
