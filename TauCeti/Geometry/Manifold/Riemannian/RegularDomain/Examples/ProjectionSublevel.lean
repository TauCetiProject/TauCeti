/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.PrincipalCurvatures
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Weingarten.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Quadric
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Projected-norm sublevels as regular domains, and the solid cylinder

Let `E` be a finite-dimensional real inner product space with its flat metric, `K ⊆ E` a subspace
with orthogonal projection `P`, and `c > 0`. Since `‖P x‖² = ⟪P x, x⟫`
(`Submodule.norm_sq_starProjection_eq_inner`), the set `D = {x | ‖P x‖² ≤ c}` is the quadric
sublevel `{⟪P x, x⟫ ≤ c}` of the symmetric operator `P`, a regular domain with the metric pulled
back along the inclusion `j : D → E` (`TauCeti.quadricSublevelChartedSpace`,
`TauCeti.quadricSublevelRiemannianBundle`). At a boundary point `q` we have `‖P q‖ = √c`
(`TauCeti.norm_starProjection_eq_sqrt_of_mem_boundary_starProjectionSublevel`), so the quadric
formulas give, writing `U = dj dι u` for the inclusion `ι : ∂D → D`:

* `dj(ν_in) = -P q / √c` (`TauCeti.mfderiv_inwardUnitNormal_starProjectionSublevel`);
* the vectors `U` are exactly those orthogonal to `P q`
  (`TauCeti.exists_mfderiv_boundary_quadricSublevel_eq_iff`);
* `II_q(u, w) = ⟪P U, W⟫ / √c`
  (`TauCeti.boundarySecondFundamentalForm_starProjectionSublevel_apply`);
* the Weingarten map is `P / √c` read through `dj dι`:
  `dj dι (S_q u) = P U / √c` (`TauCeti.mfderiv_boundaryWeingarten_starProjectionSublevel`); so `u`
  is an eigenvector with eigenvalue `1 / √c` when `U ∈ K`
  (`TauCeti.boundaryWeingarten_starProjectionSublevel_eq_smul_of_mem`) and with eigenvalue `0`
  when `U ∈ Kᗮ` (`TauCeti.boundaryWeingarten_starProjectionSublevel_eq_zero_of_mem_orthogonal`).

For `K = E` this is the ball of radius `√c`. For the plane `K = e₂ᗮ` of `ℝ³` and `c = 1` it is the
solid cylinder `{x₀² + x₁² ≤ 1}` (`TauCeti.mem_solidCylinder_iff`): at every boundary point the
principal curvatures are `1` and `0` (`TauCeti.boundaryPrincipalCurvatures_solidCylinder`) and the
mean curvature is `1/2` (`TauCeti.boundaryMeanCurvature_solidCylinder`). Hence the solid cylinder
is convex but nowhere strictly convex (`TauCeti.isConvexAt_solidCylinder`,
`TauCeti.not_isStrictlyConvexAt_solidCylinder`).

The sets are written `{x : E | ⟪K.starProjection x, x⟫ ≤ c}`, the form of the quadric sublevel.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (K : Submodule ℝ E)

/-! ### The sublevel `{‖P x‖² ≤ c}` -/

section Sublevel

variable {n : ℕ} {c : ℝ} (hc : 0 < c) (hn : finrank ℝ E = n + 1)

/-- A boundary point `q` of `{‖P x‖² ≤ c}` satisfies `‖P q‖ = √c`. -/
theorem norm_starProjection_eq_sqrt_of_mem_boundary_starProjectionSublevel
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c}) :
    ‖K.starProjection ((q : {x : E | ⟪K.starProjection x, x⟫ ≤ c}) : E)‖ = √c := by
  rw [← Real.sqrt_sq (norm_nonneg _), K.norm_sq_starProjection_eq_inner,
    inner_apply_self_eq_of_mem_boundary_quadricSublevel K.starProjection hc.ne' hn q]

/-- **The inward unit normal of `{‖P x‖² ≤ c}`.** The differential of the inclusion `j` maps the
inward unit normal at a boundary point `q` to `-P q / √c`. -/
theorem mfderiv_inwardUnitNormal_starProjectionSublevel
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c}) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    letI := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q (inwardUnitNormal q) =
      -((√c)⁻¹ • K.starProjection ((q : {x : E | ⟪K.starProjection x, x⟫ ≤ c}) : E)) := by
  rw [mfderiv_inwardUnitNormal_quadricSublevel K.starProjection_isSymmetric hc.ne' hn q,
    norm_starProjection_eq_sqrt_of_mem_boundary_starProjectionSublevel K hc hn q]

/-- **The second fundamental form of `{‖P x‖² ≤ c}`.** At a boundary point `q`,
`II_q(u, w) = ⟪P U, W⟫ / √c`, where `U = dj dι u`, `W = dj dι w` for the inclusions `ι : ∂D → D`
and `j : D → E`. -/
theorem boundarySecondFundamentalForm_starProjectionSublevel_apply
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    letI := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
    boundarySecondFundamentalForm q u w =
      ⟪K.starProjection (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
                {x : E | ⟪K.starProjection x, x⟫ ≤ c}) q u) : E),
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
                {x : E | ⟪K.starProjection x, x⟫ ≤ c}) q w) : E)⟫ / √c := by
  rw [boundarySecondFundamentalForm_quadricSublevel_apply K.starProjection_isSymmetric hc.ne' hn
    q u w, norm_starProjection_eq_sqrt_of_mem_boundary_starProjectionSublevel K hc hn q]

/-- **The Weingarten map of `{‖P x‖² ≤ c}`** is `P / √c` read through the inclusions: at a
boundary point `q`, `dj dι (S_q u) = P (dj dι u) / √c`. -/
theorem mfderiv_boundaryWeingarten_starProjectionSublevel
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c})
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    letI := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
                {x : E | ⟪K.starProjection x, x⟫ ≤ c}) q (boundaryWeingarten q u)) : E) =
      (√c)⁻¹ • K.starProjection (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
                {x : E | ⟪K.starProjection x, x⟫ ≤ c}) q u) : E) := by
  let := quadricSublevelChartedSpace K.starProjection hc.ne' hn
  have := isManifold_quadricSublevel K.starProjection hc.ne' hn
  let := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
  have := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
  have hj := isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel
    K.starProjection.contMDiff_inner_apply_self
    (K.starProjection.isRegularValue_inner_apply_self hc.ne') hn
  have hU := inner_mfderiv_boundary_quadricSublevel_eq_zero K.starProjection_isSymmetric hc.ne' hn
    q u
  obtain ⟨b, hb⟩ := (exists_mfderiv_boundary_quadricSublevel_eq_iff K.starProjection_isSymmetric
    hc.ne' hn q
    ((√c)⁻¹ • K.starProjection (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
                {x : E | ⟪K.starProjection x, x⟫ ≤ c}) q u) : E))).2 (by
      -- Stated over `E`, so that it applies to the tangent vector `dj dι u`.
      have aux (X z : E) (hX : ⟪X, K.starProjection z⟫ = 0) :
          ⟪(√c)⁻¹ • K.starProjection X, K.starProjection z⟫ = 0 := by
        rw [inner_smul_left, K.inner_starProjection_left_eq_right,
          K.starProjection_starProjection_apply, hX, mul_zero]
      exact aux _ _ hU)
  rw [← hb]
  -- `S_q u = b`, since both pair with every `w` through `h` to `II_q(u, w)`.
  have hSb : boundaryWeingarten q u - b = 0 := by
    refine (boundaryInducedForm_nondegenerate q).1 _ fun w ↦ ?_
    rw [LinearMap.map_sub₂, boundaryInducedForm_boundaryWeingarten,
      boundarySecondFundamentalForm_starProjectionSublevel_apply K hc hn q u w,
      boundaryInducedForm_apply, ← hj.inner_mfderiv]
    -- Stated over `E`, so that it applies to the tangent vectors `dj dι u` and `dj dι w`.
    have aux (X W : E) :
        ⟪K.starProjection X, W⟫ / √c - ⟪(√c)⁻¹ • K.starProjection X, W⟫ = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul, sub_self]
    rw [hb]
    exact aux _ _
  rw [sub_eq_zero.1 hSb]

/-- The differential of the composite inclusion `∂D → D → E` of `D = {‖P x‖² ≤ c}` is injective. -/
theorem injective_mfderiv_boundary_starProjectionSublevel
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c}) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    Function.Injective ((mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q) ∘
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
          {x : E | ⟪K.starProjection x, x⟫ ≤ c}) q)) := by
  let := quadricSublevelChartedSpace K.starProjection hc.ne' hn
  have := isManifold_quadricSublevel K.starProjection hc.ne' hn
  let := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
  exact ((isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel
    K.starProjection.contMDiff_inner_apply_self
    (K.starProjection.isRegularValue_inner_apply_self hc.ne') hn).mfderiv_injective q).comp
    (injective_mfderiv_subtypeVal_boundary q)

/-- **Principal directions along `K`.** At a boundary point `q` of `{‖P x‖² ≤ c}`, a tangent vector
`u` of the boundary with `U = dj dι u ∈ K` is an eigenvector of the Weingarten map with eigenvalue
`1 / √c`. -/
theorem boundaryWeingarten_starProjectionSublevel_eq_smul_of_mem
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c})
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    letI := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
                {x : E | ⟪K.starProjection x, x⟫ ≤ c}) q u) : E) ∈ K →
      boundaryWeingarten q u = (√c)⁻¹ • u := by
  let := quadricSublevelChartedSpace K.starProjection hc.ne' hn
  have := isManifold_quadricSublevel K.starProjection hc.ne' hn
  let := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
  have := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
  intro hu
  apply injective_mfderiv_boundary_starProjectionSublevel K hc hn q
  rw [Function.comp_apply, Function.comp_apply, map_smul, map_smul,
    mfderiv_boundaryWeingarten_starProjectionSublevel K hc hn q u]
  rw [K.starProjection_eq_self_iff.2 hu]
  -- The scalar multiplications of `E` and of its tangent space `TangentSpace 𝓘(ℝ, E) q` agree.
  rfl

/-- **Principal directions along `Kᗮ`.** At a boundary point `q` of `{‖P x‖² ≤ c}`, a tangent
vector `u` of the boundary with `U = dj dι u ∈ Kᗮ` is an eigenvector of the Weingarten map with
eigenvalue `0`. -/
theorem boundaryWeingarten_starProjectionSublevel_eq_zero_of_mem_orthogonal
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c})
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    letI := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
                {x : E | ⟪K.starProjection x, x⟫ ≤ c}) q u) : E) ∈ Kᗮ →
      boundaryWeingarten q u = 0 := by
  let := quadricSublevelChartedSpace K.starProjection hc.ne' hn
  have := isManifold_quadricSublevel K.starProjection hc.ne' hn
  let := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
  have := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
  intro hu
  apply injective_mfderiv_boundary_starProjectionSublevel K hc hn q
  rw [Function.comp_apply, Function.comp_apply, map_zero, map_zero,
    mfderiv_boundaryWeingarten_starProjectionSublevel K hc hn q u]
  rw [(K.starProjection_apply_eq_zero_iff).2 hu, smul_zero]
  -- The zero of `E` is the zero of its tangent space `TangentSpace 𝓘(ℝ, E) q`.
  rfl

end Sublevel

/-! ### The solid cylinder -/

section SolidCylinder

/-- The plane `e₂ᗮ = {x₂ = 0}` of `ℝ³`. Its projected-norm sublevel `{‖P x‖² ≤ 1}` is the solid
cylinder `{x₀² + x₁² ≤ 1}` (`TauCeti.mem_solidCylinder_iff`). -/
abbrev cylinderPlane : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))ᗮ

/-- The projection onto `e₂ᗮ` forgets the last coordinate: `P x = x - x₂ e₂`. -/
theorem cylinderPlane_starProjection_apply (x : EuclideanSpace ℝ (Fin 3)) :
    cylinderPlane.starProjection x = x - x 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
  simp

/-- The squared length of the projection onto `e₂ᗮ` is `x₀² + x₁²`. -/
private theorem norm_cylinderPlane_starProjection_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖cylinderPlane.starProjection x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [cylinderPlane_starProjection_apply, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

/-- The solid cylinder `{x₀² + x₁² ≤ 1} ⊆ ℝ³`, as the sublevel `{‖P x‖² ≤ 1}` for the projection
`P` onto `e₂ᗮ`, written as the quadric sublevel `{⟪P x, x⟫ ≤ 1}`. -/
abbrev solidCylinder : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) | ⟪cylinderPlane.starProjection x, x⟫ ≤ 1}

/-- A point of `ℝ³` lies in the solid cylinder iff `x₀² + x₁² ≤ 1`. -/
theorem mem_solidCylinder_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ solidCylinder ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [Set.mem_ofPred_eq, ← Submodule.norm_sq_starProjection_eq_inner,
    norm_cylinderPlane_starProjection_sq]

/-- The half-space atlas of the solid cylinder, `TauCeti.quadricSublevelChartedSpace`. -/
abbrev solidCylinderChartedSpace : ChartedSpace (EuclideanHalfSpace (2 + 1)) solidCylinder :=
  quadricSublevelChartedSpace cylinderPlane.starProjection one_ne_zero finrank_euclideanSpace_fin

/-- The solid cylinder is a smooth manifold with boundary. -/
theorem isManifold_solidCylinder :
    letI := solidCylinderChartedSpace
    IsManifold (𝓡∂ (2 + 1)) ∞ solidCylinder :=
  isManifold_quadricSublevel cylinderPlane.starProjection one_ne_zero finrank_euclideanSpace_fin

/-- The flat metric of `ℝ³` restricted to the solid cylinder,
`TauCeti.quadricSublevelRiemannianBundle`. -/
abbrev solidCylinderRiemannianBundle :
    letI := solidCylinderChartedSpace
    RiemannianBundle (fun x : solidCylinder ↦ TangentSpace (𝓡∂ (2 + 1)) x) :=
  quadricSublevelRiemannianBundle cylinderPlane.starProjection one_ne_zero
    finrank_euclideanSpace_fin

/-- The metric `TauCeti.solidCylinderRiemannianBundle` of the solid cylinder is smooth. -/
theorem isContMDiffRiemannianBundle_solidCylinder :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    IsContMDiffRiemannianBundle (𝓡∂ (2 + 1)) ∞ (EuclideanSpace ℝ (Fin (2 + 1)))
      (fun x : solidCylinder ↦ TangentSpace (𝓡∂ (2 + 1)) x) :=
  isContMDiffRiemannianBundle_quadricSublevel cylinderPlane.starProjection one_ne_zero
    finrank_euclideanSpace_fin

/-- A boundary point `x` of the solid cylinder lies on the unit cylinder: `x₀² + x₁² = 1`. -/
theorem sq_add_sq_of_mem_boundary_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder) :
    (q.val.val : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (q.val.val : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
      1 := by
  have hc := norm_starProjection_eq_sqrt_of_mem_boundary_starProjectionSublevel cylinderPlane
    one_pos finrank_euclideanSpace_fin q
  rw [Real.sqrt_one] at hc
  rw [← norm_cylinderPlane_starProjection_sq, hc, one_pow]

/-- The circle direction `(-x₁, x₀, 0)` and the axis `e₂` are linearly independent at a point of
the unit cylinder. -/
private theorem linearIndependent_circle_axis (p : EuclideanSpace ℝ (Fin 3))
    (hp : p 0 ^ 2 + p 1 ^ 2 = 1) :
    LinearIndependent ℝ ![!₂[-p 1, p 0, 0], EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  -- Read off the three coordinates of `s • (-p₁, p₀, 0) + t • e₂ = 0`.
  have h0 : s = 0 ∨ p 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hst
  have h1 : s = 0 ∨ p 0 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hst
  have h2 : t = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hst
  refine ⟨?_, h2⟩
  rcases h0 with hs | h0
  · exact hs
  rcases h1 with hs | h1
  · exact hs
  simp [h0, h1] at hp

/-- The circle direction `(-x₁, x₀, 0)` lies in the plane `e₂ᗮ`. -/
private theorem circle_mem_cylinderPlane (p : EuclideanSpace ℝ (Fin 3)) :
    !₂[-p 1, p 0, 0] ∈ cylinderPlane := by
  rw [← Submodule.starProjection_eq_self_iff, cylinderPlane_starProjection_apply]
  simp

/-- The axis `e₂` is orthogonal to the plane `e₂ᗮ`. -/
private theorem axis_mem_orthogonal_cylinderPlane :
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ cylinderPlaneᗮ := by
  rw [← Submodule.starProjection_apply_eq_zero_iff, cylinderPlane_starProjection_apply]
  simp

/-- **The principal curvatures of the solid cylinder** `{x₀² + x₁² ≤ 1} ⊆ ℝ³` are `1` and `0` at
every boundary point. -/
theorem boundaryPrincipalCurvatures_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_solidCylinder
    boundaryPrincipalCurvatures q = ![1, 0] := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_solidCylinder
  set p : EuclideanSpace ℝ (Fin 3) := q.val.val
  -- The circle direction `(-x₁, x₀, 0)` and the axis `e₂`, read in `ℝ³`, lie in the tangent space
  -- of the boundary.
  have key := exists_mfderiv_boundary_quadricSublevel_eq_iff
    cylinderPlane.starProjection_isSymmetric one_ne_zero finrank_euclideanSpace_fin q
  obtain ⟨uθ, huθ⟩ := (key !₂[-p 1, p 0, 0]).2 (by
      rw [cylinderPlane_starProjection_apply]
      simp [Fin.sum_univ_three, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      ring)
  obtain ⟨uz, huz⟩ := (key (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).2 (by
      rw [cylinderPlane_starProjection_apply]
      simp)
  have hSθ : boundaryWeingarten q uθ = (1 : ℝ) • uθ := by
    have h := boundaryWeingarten_starProjectionSublevel_eq_smul_of_mem cylinderPlane one_pos
      finrank_euclideanSpace_fin q uθ (huθ ▸ circle_mem_cylinderPlane p)
    rwa [Real.sqrt_one, inv_one] at h
  have hSz : boundaryWeingarten q uz = (0 : ℝ) • uz := by
    rw [zero_smul]
    exact boundaryWeingarten_starProjectionSublevel_eq_zero_of_mem_orthogonal cylinderPlane
      one_pos finrank_euclideanSpace_fin q uz (huz ▸ axis_mem_orthogonal_cylinderPlane)
  -- `uθ` and `uz` are independent, since their images under the injective `dj dι` are.
  have hli : LinearIndependent ℝ ![uθ, uz] := by
    let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : solidCylinder → EuclideanSpace ℝ (Fin 3)) q).toLinearMap ∘ₗ
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1))
        (Subtype.val : (𝓡∂ (2 + 1)).boundary solidCylinder → solidCylinder) q).toLinearMap
    refine LinearIndependent.of_comp L ?_
    have hcomp : L ∘ ![uθ, uz] =
        ![!₂[-p 1, p 0, 0], EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
      ext1 i
      fin_cases i
      · exact huθ
      · exact huz
    rw [hcomp]
    exact linearIndependent_circle_axis p (sq_add_sq_of_mem_boundary_solidCylinder q)
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by
    rw [Fintype.card_fin]
    exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  refine boundaryPrincipalCurvatures_eq_of_eigenbasis q b ?_ fun i ↦ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · simpa [b] using hSθ
    · simpa [b] using hSz

/-- **The mean curvature of the solid cylinder** is `1/2` at every boundary point, the average of
its principal curvatures `1` and `0`. -/
theorem boundaryMeanCurvature_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_solidCylinder
    boundaryMeanCurvature q = 1 / 2 := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_solidCylinder
  rw [boundaryMeanCurvature_eq_sum_div, boundaryPrincipalCurvatures_solidCylinder q]
  norm_num [Fin.sum_univ_two]

/-- **The solid cylinder is convex**: its principal curvatures `1` and `0` are nonnegative. -/
theorem isConvexAt_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_solidCylinder
    IsConvexAt q := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_solidCylinder
  rw [isConvexAt_iff_forall_boundaryPrincipalCurvatures_nonneg,
    boundaryPrincipalCurvatures_solidCylinder q]
  intro i
  fin_cases i <;> simp

/-- **The solid cylinder is nowhere strictly convex**: its principal curvature along the axis is
`0`. -/
theorem not_isStrictlyConvexAt_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_solidCylinder
    ¬ IsStrictlyConvexAt q := by
  let := solidCylinderChartedSpace
  have := isManifold_solidCylinder
  let := solidCylinderRiemannianBundle
  have := isContMDiffRiemannianBundle_solidCylinder
  rw [isStrictlyConvexAt_iff_forall_boundaryPrincipalCurvatures_pos,
    boundaryPrincipalCurvatures_solidCylinder q]
  intro h
  simpa using h 1

end SolidCylinder

end TauCeti
