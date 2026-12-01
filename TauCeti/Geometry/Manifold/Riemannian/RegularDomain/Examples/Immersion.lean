/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Immersion
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Ball
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Exterior
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.ProjectionSublevel

/-!
# Balls, exteriors and cylinders: the boundary as an immersed hypersurface

For a regular domain `D` of a flat inner product space `E` with the pulled-back metric, the
inclusion `j ∘ ι : ∂D → E` of its boundary has second fundamental form `B = II • dj(ν_in)`
(`TauCeti.immersionSecondFundamentalFormAt_scalarRegularSublevel`), for the Levi-Civita
connection of `E`. For the examples of `RegularDomain/Examples`, writing `x` for a boundary point,
`h` for the induced metric of `∂D` and `U = dj dι u`, `W = dj dι w`:

* the ball `{‖x‖² ≤ c}`: `B(u, w) = -(h(u, w) / c) x`
  (`TauCeti.immersionSecondFundamentalFormAt_normSqSublevel`). For the unit sphere `B = -h · x`
  and `ν_in = -x`, so `⟪B(u, w), dj(ν_in)⟫ = h(u, w) = II(u, w)`
  (`TauCeti.immersionSecondFundamentalFormAt_normSqSublevel_one`,
  `TauCeti.inner_immersionSecondFundamentalFormAt_normSqSublevel_one`);
* the exterior `{‖x‖² ≥ c}`: the same `B(u, w) = -(h(u, w) / c) x`
  (`TauCeti.immersionSecondFundamentalFormAt_normSqGe`), since `B` does not depend on the side,
  while for `c = 1` the inward normal is `ν_in = +x` and
  `⟪B(u, w), dj(ν_in)⟫ = -h(u, w) = II(u, w)`
  (`TauCeti.inner_immersionSecondFundamentalFormAt_normSqGe_one`): the sign of `II` follows the
  side;
* the projected-norm sublevel `{‖P x‖² ≤ c}`: `B(u, w) = -(⟪P U, W⟫ / c) P x`
  (`TauCeti.immersionSecondFundamentalFormAt_starProjectionSublevel`); for the solid cylinder
  `{x₀² + x₁² ≤ 1}` of `ℝ³` this is `B(u, w) = -⟪P U, W⟫ P x`
  (`TauCeti.immersionSecondFundamentalFormAt_solidCylinder`), which vanishes when `U` is in the
  axis direction `Kᗮ`
  (`TauCeti.immersionSecondFundamentalFormAt_starProjectionSublevel_eq_zero_of_mem_orthogonal`).

These are the Checks of RiemannianManifoldsWithConvexBoundary §3.6 for `B`.

The sets are written `{x : E | ‖x‖ ^ (2 : ℕ) ≤ c}`: with an unannotated exponent, a numeral whose
type is still pending inside a binder type blocks the instance search for the tangent bundle.
-/

public section

open Bundle CovariantDerivative Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {c : ℝ}

omit [FiniteDimensional ℝ E] in
/-- `(a⁻¹ b) • -(a⁻¹ • x) = -((a²)⁻¹ b) • x`, stated in `E` for use on tangent vectors. -/
private theorem inv_mul_smul_neg_inv_smul {a b : ℝ} (x : E) :
    (a⁻¹ * b) • -(a⁻¹ • x) = -((a * a)⁻¹ * b) • x := by
  rw [smul_neg, smul_smul, ← neg_smul, mul_inv]
  congr 2
  ring

omit [FiniteDimensional ℝ E] in
/-- `(-a⁻¹ b) • (a⁻¹ • x) = -((a²)⁻¹ b) • x`, stated in `E` for use on tangent vectors. -/
private theorem neg_inv_mul_smul_inv_smul {a b : ℝ} (x : E) :
    (-a⁻¹ * b) • (a⁻¹ • x) = -((a * a)⁻¹ * b) • x := by
  rw [smul_smul, mul_inv]
  congr 1
  ring

omit [FiniteDimensional ℝ E] in
/-- `⟪-(b • x), s • x⟫ = -s b` for a unit vector `x`, stated in `E` for use on tangent vectors. -/
private theorem inner_neg_smul_smul_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) (b s : ℝ) :
    ⟪-b • x, s • x⟫ = -(s * b) := by
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
  ring

section Sphere

variable (hc : 0 < c) (hn : finrank ℝ E = n + 1)

/-! ### The ball -/

/-- **The second fundamental form of the sphere of radius `√c` in `E`.** For the closed ball
`D = {‖x‖² ≤ c}` with the pulled-back metric, the inclusion `j ∘ ι : ∂D → E` has second
fundamental form `B_q(u, w) = -(h_q(u, w) / c) x` at a boundary point `x = q`, where `h` is the
induced metric of `∂D`. -/
theorem immersionSecondFundamentalFormAt_normSqSublevel
    (q : letI := normSqSublevelChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqSublevelChartedSpace hc hn
    haveI := isManifold_normSqSublevel hc hn ENat.LEInfty.out
    letI := normSqSublevelRiemannianBundle hc hn
    haveI := isContMDiffRiemannianBundle_normSqSublevel hc hn
    haveI := isManifold_boundary (n := n) (k := 2) {x : E | ‖x‖ ^ (2 : ℕ) ≤ c}
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | ‖x‖ ^ (2 : ℕ) ≤ c} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ c} →
            {x : E | ‖x‖ ^ (2 : ℕ) ≤ c})) q u w =
      -(c⁻¹ * boundaryInducedForm q u w) • ((q : {x : E | ‖x‖ ^ (2 : ℕ) ≤ c}) : E) := by
  let := normSqSublevelChartedSpace hc hn
  have := isManifold_normSqSublevel hc hn ENat.LEInfty.out
  let := normSqSublevelRiemannianBundle hc hn
  have := isContMDiffRiemannianBundle_normSqSublevel hc hn
  rw [immersionSecondFundamentalFormAt_scalarRegularSublevel (contDiff_norm_sq ℝ).contMDiff
      (isRegularValue_norm_sq hc.ne') hn q u w,
    ← mfderiv_inwardUnitNormal_scalarRegularSublevel (contDiff_norm_sq ℝ).contMDiff
      (isRegularValue_norm_sq hc.ne') hn q,
    mfderiv_inwardUnitNormal_normSqSublevel hc hn q,
    boundarySecondFundamentalForm_normSqSublevel_eq_inv_sqrt_smul_boundaryInducedForm hc hn q,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  have h := inv_mul_smul_neg_inv_smul (a := √c) (b := boundaryInducedForm q u w)
    ((q : {x : E | ‖x‖ ^ (2 : ℕ) ≤ c}) : E)
  rw [Real.mul_self_sqrt hc.le] at h
  exact h

/-- **The second fundamental form of the unit sphere in `E`:** `B_q(u, w) = -h_q(u, w) x` at a
point `x = q` of the boundary of the closed unit ball. -/
theorem immersionSecondFundamentalFormAt_normSqSublevel_one
    (q : letI := normSqSublevelChartedSpace (E := E) one_pos hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqSublevelChartedSpace (E := E) one_pos hn
    haveI := isManifold_normSqSublevel (E := E) one_pos hn ENat.LEInfty.out
    letI := normSqSublevelRiemannianBundle (E := E) one_pos hn
    haveI := isContMDiffRiemannianBundle_normSqSublevel (E := E) one_pos hn
    haveI := isManifold_boundary (n := n) (k := 2) {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1}
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1} →
            {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1})) q u w =
      -boundaryInducedForm q u w • ((q : {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1}) : E) := by
  rw [immersionSecondFundamentalFormAt_normSqSublevel one_pos hn q u w, inv_one, one_mul]

/-- **`⟪B, ν_in⟫ = h = II` on the unit sphere.** At a point `x = q` of the boundary of the closed
unit ball, the second fundamental form of the inclusion of the unit sphere into `E`, paired with
the inward unit normal `dj(ν_in) = -x`, is the induced metric `h`, which is the second fundamental
form `II` of the boundary. -/
theorem inner_immersionSecondFundamentalFormAt_normSqSublevel_one
    (q : letI := normSqSublevelChartedSpace (E := E) one_pos hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqSublevelChartedSpace (E := E) one_pos hn
    haveI := isManifold_normSqSublevel (E := E) one_pos hn ENat.LEInfty.out
    letI := normSqSublevelRiemannianBundle (E := E) one_pos hn
    haveI := isContMDiffRiemannianBundle_normSqSublevel (E := E) one_pos hn
    haveI := isManifold_boundary (n := n) (k := 2) {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1}
    ⟪immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1} →
            {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1})) q u w,
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1} → E) q
          (inwardUnitNormal q)⟫ = boundaryInducedForm q u w ∧
      boundaryInducedForm q u w = boundarySecondFundamentalForm q u w := by
  let := normSqSublevelChartedSpace (E := E) one_pos hn
  have := isManifold_normSqSublevel (E := E) one_pos hn ENat.LEInfty.out
  let := normSqSublevelRiemannianBundle (E := E) one_pos hn
  have := isContMDiffRiemannianBundle_normSqSublevel (E := E) one_pos hn
  refine ⟨?_, by rw [boundarySecondFundamentalForm_normSqSublevel_one_eq_boundaryInducedForm]⟩
  rw [immersionSecondFundamentalFormAt_normSqSublevel_one hn q u w,
    mfderiv_inwardUnitNormal_normSqSublevel_one hn q]
  have h := inner_neg_smul_smul_of_norm_eq_one
    (x := ((q : {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1}) : E))
    (by rw [norm_eq_sqrt_of_mem_boundary_normSqSublevel one_pos hn q, Real.sqrt_one])
    (boundaryInducedForm q u w) (-1)
  rw [neg_one_smul, neg_one_mul, neg_neg] at h
  exact h

/-! ### The exterior of a ball -/

/-- **The second fundamental form of the boundary sphere of the closed exterior.** For the closed
exterior `D = {‖x‖² ≥ c}` with the pulled-back metric, the inclusion `j ∘ ι : ∂D → E` has second
fundamental form `B_q(u, w) = -(h_q(u, w) / c) x` at a boundary point `x = q`: the same as for the
ball (`TauCeti.immersionSecondFundamentalFormAt_normSqSublevel`), since `B` does not depend on the
side. -/
theorem immersionSecondFundamentalFormAt_normSqGe
    (q : letI := normSqGeChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqGeChartedSpace hc hn
    haveI := isManifold_normSqGe hc hn
    letI := normSqGeRiemannianBundle hc hn
    haveI := isContMDiffRiemannianBundle_normSqGe hc hn
    haveI := isManifold_boundary (n := n) (k := 2) {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c}
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c} →
            {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c})) q u w =
      -(c⁻¹ * boundaryInducedForm q u w) • ((q : {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c}) : E) := by
  let := normSqGeChartedSpace hc hn
  have := isManifold_normSqGe hc hn
  let := normSqGeRiemannianBundle hc hn
  have := isContMDiffRiemannianBundle_normSqGe hc hn
  rw [immersionSecondFundamentalFormAt_scalarRegularSublevel
      (contMDiff_neg_norm_sq_model_space (E := E) (k := ∞))
      (isRegularValue_neg_norm_sq (E := E) (neg_ne_zero.2 hc.ne')) hn q u w,
    ← mfderiv_inwardUnitNormal_scalarRegularSublevel
      (contMDiff_neg_norm_sq_model_space (E := E) (k := ∞))
      (isRegularValue_neg_norm_sq (E := E) (neg_ne_zero.2 hc.ne')) hn q,
    mfderiv_inwardUnitNormal_normSqGe hc hn q, boundarySecondFundamentalForm_normSqGe hc hn q,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  have h := neg_inv_mul_smul_inv_smul (a := √c) (b := boundaryInducedForm q u w)
    ((q : {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c}) : E)
  rw [Real.mul_self_sqrt hc.le] at h
  exact h

/-- **`⟪B, ν_in⟫ = -h = II` on the boundary of the exterior of the unit ball.** At a point `x = q`
of the unit sphere, the second fundamental form of its inclusion into `E`, paired with the inward
unit normal `dj(ν_in) = x` of the exterior, is `-h`, which is the second fundamental form `II` of
the boundary of the exterior: the sign of `II` follows the side, while `B` does not. -/
theorem inner_immersionSecondFundamentalFormAt_normSqGe_one
    (q : letI := normSqGeChartedSpace (E := E) one_pos hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x‖ ^ (2 : ℕ) ≤ -1})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqGeChartedSpace (E := E) one_pos hn
    haveI := isManifold_normSqGe (E := E) one_pos hn
    letI := normSqGeRiemannianBundle (E := E) one_pos hn
    haveI := isContMDiffRiemannianBundle_normSqGe (E := E) one_pos hn
    haveI := isManifold_boundary (n := n) (k := 2) {x : E | -‖x‖ ^ (2 : ℕ) ≤ -1}
    ⟪immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | -‖x‖ ^ (2 : ℕ) ≤ -1} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | -‖x‖ ^ (2 : ℕ) ≤ -1} →
            {x : E | -‖x‖ ^ (2 : ℕ) ≤ -1})) q u w,
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | -‖x‖ ^ (2 : ℕ) ≤ -1} → E) q
          (inwardUnitNormal q)⟫ = -boundaryInducedForm q u w ∧
      -boundaryInducedForm q u w = boundarySecondFundamentalForm q u w := by
  let := normSqGeChartedSpace (E := E) one_pos hn
  have := isManifold_normSqGe (E := E) one_pos hn
  let := normSqGeRiemannianBundle (E := E) one_pos hn
  have := isContMDiffRiemannianBundle_normSqGe (E := E) one_pos hn
  refine ⟨?_, by
    rw [boundarySecondFundamentalForm_normSqGe one_pos hn q, Real.sqrt_one, inv_one,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, neg_one_mul]⟩
  rw [immersionSecondFundamentalFormAt_normSqGe one_pos hn q u w,
    mfderiv_inwardUnitNormal_normSqGe one_pos hn q, Real.sqrt_one, inv_one]
  exact (inner_neg_smul_smul_of_norm_eq_one
    (x := ((q : {x : E | -‖x‖ ^ (2 : ℕ) ≤ -1}) : E))
    (by rw [norm_eq_sqrt_of_mem_boundary_normSqGe one_pos hn q, Real.sqrt_one])
    (1 * boundaryInducedForm q u w) 1).trans (by ring)

end Sphere

/-! ### Projected-norm sublevels and the solid cylinder -/

variable (K : Submodule ℝ E) (hc : 0 < c) (hn : finrank ℝ E = n + 1)

/-- **The second fundamental form of the boundary of `{‖P x‖² ≤ c}` in `E`.** For the projection
`P` onto a subspace `K` and the regular domain `D = {‖P x‖² ≤ c}` with the pulled-back metric, the
inclusion `j ∘ ι : ∂D → E` has second fundamental form `B_q(u, w) = -(⟪P U, W⟫ / c) P x` at a
boundary point `x = q`, where `U = dj dι u` and `W = dj dι w`. -/
theorem immersionSecondFundamentalFormAt_starProjectionSublevel
    (q : letI := starProjectionSublevelChartedSpace K hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := starProjectionSublevelChartedSpace K hc hn
    haveI := isManifold_scalarRegularSublevel (K.isRegularValue_norm_sq_starProjection hc.ne') hn
      ENat.LEInfty.out K.contMDiff_norm_sq_starProjection
    letI := starProjectionSublevelRiemannianBundle K hc hn
    haveI := isContMDiffRiemannianBundle_starProjectionSublevel K hc hn
    haveI := isManifold_boundary (n := n) (k := 2)
      {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
            {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c})) q u w =
      -(c⁻¹ * ⟪K.starProjection (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
                {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q u) : E),
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
                {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q w) : E)⟫) •
        K.starProjection ((q : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) : E) := by
  let := starProjectionSublevelChartedSpace K hc hn
  have := isManifold_scalarRegularSublevel (K.isRegularValue_norm_sq_starProjection hc.ne') hn
    ENat.LEInfty.out K.contMDiff_norm_sq_starProjection
  let := starProjectionSublevelRiemannianBundle K hc hn
  have := isContMDiffRiemannianBundle_starProjectionSublevel K hc hn
  rw [immersionSecondFundamentalFormAt_scalarRegularSublevel K.contMDiff_norm_sq_starProjection
      (K.isRegularValue_norm_sq_starProjection hc.ne') hn q u w,
    ← mfderiv_inwardUnitNormal_scalarRegularSublevel K.contMDiff_norm_sq_starProjection
      (K.isRegularValue_norm_sq_starProjection hc.ne') hn q,
    mfderiv_inwardUnitNormal_starProjectionSublevel K hc hn q,
    boundarySecondFundamentalForm_starProjectionSublevel_apply K hc hn q u w, div_eq_inv_mul]
  have h := inv_mul_smul_neg_inv_smul (a := √c) (E := E) (b := ⟪K.starProjection
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
            {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q u) : E),
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
        (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
            {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q w) : E)⟫)
    (K.starProjection ((q : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) : E))
  rw [Real.mul_self_sqrt hc.le] at h
  exact h

/-- **`B` vanishes along `Kᗮ`.** At a boundary point `q` of `{‖P x‖² ≤ c}`, if `U = dj dι u` lies
in `Kᗮ`, then `B_q(u, w) = 0` for every `w`. -/
theorem immersionSecondFundamentalFormAt_starProjectionSublevel_eq_zero_of_mem_orthogonal
    (q : letI := starProjectionSublevelChartedSpace K hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := starProjectionSublevelChartedSpace K hc hn
    haveI := isManifold_scalarRegularSublevel (K.isRegularValue_norm_sq_starProjection hc.ne') hn
      ENat.LEInfty.out K.contMDiff_norm_sq_starProjection
    letI := starProjectionSublevelRiemannianBundle K hc hn
    haveI := isContMDiffRiemannianBundle_starProjectionSublevel K hc hn
    haveI := isManifold_boundary (n := n) (k := 2)
      {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
                {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c}) q u) : E) ∈ Kᗮ →
      immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c} →
            {x : E | ‖K.starProjection x‖ ^ (2 : ℕ) ≤ c})) q u w = 0 := by
  intro hu
  rw [immersionSecondFundamentalFormAt_starProjectionSublevel K hc hn q u w,
    K.starProjection_apply_eq_zero_iff.2 hu]
  have h (x y : E) : -(c⁻¹ * ⟪(0 : E), x⟫) • y = 0 := by simp
  exact h _ _

/-- **The second fundamental form of the unit cylinder in `ℝ³`.** For the solid cylinder
`{x₀² + x₁² ≤ 1}` with the flat metric, the inclusion `j ∘ ι` of its boundary into `ℝ³` has second
fundamental form `B_q(u, w) = -⟪P U, W⟫ P x` at a boundary point `x = q`, where `P` forgets the last
coordinate, `U = dj dι u` and `W = dj dι w`. -/
theorem immersionSecondFundamentalFormAt_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_solidCylinder
    haveI := isManifold_boundary (n := 2) (k := 2) solidCylinder
    immersionSecondFundamentalFormAt
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
        ((Subtype.val : solidCylinder → EuclideanSpace ℝ (Fin 3)) ∘
          (Subtype.val : (𝓡∂ (2 + 1)).boundary solidCylinder → solidCylinder)) q u w =
      -⟪cylinderPlane.starProjection (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (Subtype.val : solidCylinder → EuclideanSpace ℝ (Fin 3)) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1))
              (Subtype.val : (𝓡∂ (2 + 1)).boundary solidCylinder → solidCylinder) q u) :
              EuclideanSpace ℝ (Fin 3)),
          (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (Subtype.val : solidCylinder → EuclideanSpace ℝ (Fin 3)) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1))
              (Subtype.val : (𝓡∂ (2 + 1)).boundary solidCylinder → solidCylinder) q w) :
              EuclideanSpace ℝ (Fin 3))⟫ •
        cylinderPlane.starProjection ((q : solidCylinder) : EuclideanSpace ℝ (Fin 3)) := by
  rw [immersionSecondFundamentalFormAt_starProjectionSublevel cylinderPlane one_pos
    finrank_euclideanSpace_fin q u w, inv_one, one_mul]

end TauCeti
