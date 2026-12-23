/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.NormalCoordinates
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Ball
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Exterior
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.RegularValue

/-!
# Boundary normal coordinates of a ball, its exterior and a half-space

Let `F` be a finite-dimensional real inner product space with its flat metric. This file computes
the boundary normal coordinates `E (q, r) = exp_q (r ν q)`
(`TauCeti.Manifold.riemannianExpAlong`), for the inward unit normal `ν`, and the metric `h_r` in
these coordinates (`TauCeti.Manifold.normalCoordinateForm`) in terms of the induced metric `h` of
the boundary, for three regular domains.

* The closed ball of radius `√c`: `E (q, r) = (1 - r / √c) q` and `h_r = (1 - r / √c)² h`
  (`TauCeti.normalCoordinateForm_normSqSublevel`). So `-½ ∂_r h_r = h / √c` at `r = 0`, which is
  the second fundamental form of the sphere
  (`TauCeti.boundarySecondFundamentalForm_normSqSublevel_eq_inv_sqrt_smul_boundaryInducedForm`).
* The closed exterior of that ball: `E (q, r) = (1 + r / √c) q` and `h_r = (1 + r / √c)² h`
  (`TauCeti.normalCoordinateForm_normSqGe`), so `-½ ∂_r h_r = -h / √c`, which is
  `TauCeti.boundarySecondFundamentalForm_normSqGe`. The sphere is the same; the sign comes from the
  choice of the side.
* The half-space `{⟪e, x⟫ ≤ a}` for a unit vector `e`: `E (q, r) = q - r e` and `h_r = h`
  (`TauCeti.normalCoordinateForm_halfSpace`), so `II = 0`
  (`TauCeti.boundarySecondFundamentalForm_halfSpace`).
-/

public section

noncomputable section

open Bundle Manifold Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

section General

variable {f : F → ℝ} {a : ℝ} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f)
  (hreg : IsRegularValue 𝓘(ℝ, F) 𝓘(ℝ) f a) (hn : finrank ℝ F = n + 1)

/-- If the parallel map `q ↦ E (q, r)` of the boundary of a regular domain in a flat space is
`q ↦ k q + b`, then `h_r = k² h`. -/
private theorem normalCoordinateForm_boundary_of_eq_smul_add {r k : ℝ} {b : F}
    (hE : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      ∀ q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a}, riemannianExpAlong 𝓘(ℝ, F)
        (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : F))
        (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) f (q : {x | f x ≤ a}))) (q, r) =
        k • ((q : {x | f x ≤ a}) : F) + b)
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    normalCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
      (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : F))
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) f (q : {x | f x ≤ a}))) (q, r) u w =
      k ^ 2 * boundaryInducedForm q u w := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  have hι := ((contMDiff_subtypeVal_subtypeVal_boundary_scalarRegularSublevel hf hreg hn)
    |>.mdifferentiableAt (by simp) (x := q)).hasMFDerivAt
  rw [← normalCoordinateForm_boundary_zero hf hreg hn, normalCoordinateForm_zero,
    normalCoordinateForm_apply]
  have hd := ((hι.const_smul k).add (hasMFDerivAt_const b q)).mfderiv
  have key (φ : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → F)
      (hφ : φ = k • (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : F)) +
        fun _ ↦ b) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
      NormedSpace.fromTangentSpace (φ q)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F) φ q v) =
        k • NormedSpace.fromTangentSpace ((q : {x | f x ≤ a}) : F)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
            (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : F)) q v) := by
    subst hφ
    exact (DFunLike.congr_fun hd v).trans (add_zero _)
  have hφ := key _ (funext hE)
  rw [inner_tangentSpace_vectorSpace, inner_tangentSpace_vectorSpace, hφ u, hφ w,
    real_inner_smul_left, real_inner_smul_right]
  ring

end General

section Sphere

variable {c : ℝ} (hc : 0 < c) (hn : finrank ℝ F = n + 1)

/-- The boundary normal coordinates of the closed ball of radius `√c` are
`E (q, r) = (1 - r / √c) q`. -/
theorem riemannianExpAlong_normSqSublevel
    (q : letI := normSqSublevelChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}) (r : ℝ) :
    letI := normSqSublevelChartedSpace hc hn
    riemannianExpAlong 𝓘(ℝ, F)
      (fun q : (𝓡∂ (n + 1)).boundary {x : F | ‖x‖ ^ (2 : ℕ) ≤ c} ↦
        ((q : {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}) : F))
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ‖x‖ ^ (2 : ℕ))
        (q : {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}))) (q, r) =
      (1 - r / √c) • ((q : {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}) : F) := by
  have hq := norm_eq_sqrt_of_mem_boundary_normSqSublevel hc hn q
  have hν : NormedSpace.fromTangentSpace ((q : {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}) : F)
      (NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ‖x‖ ^ (2 : ℕ))
        (q : {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}))) =
      (√c)⁻¹ • ((q : {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}) : F) := by
    rw [NormedSpace.normalize, map_smul, norm_mgradient_norm_sq_model_space,
      fromTangentSpace_mgradient_norm_sq_model_space, hq, smul_smul]
    congr 1
    field_simp
  rw [riemannianExpAlong_def, riemannianExp_model_space, map_smul, map_neg, hν]
  module

/-- **The metric in normal coordinates of the closed ball** of radius `√c`:
`h_r = (1 - r / √c)² h`, where `h` is the induced metric of the boundary sphere. -/
theorem normalCoordinateForm_normSqSublevel
    (q : letI := normSqSublevelChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}) (r : ℝ)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqSublevelChartedSpace hc hn
    haveI := isManifold_normSqSublevel hc hn ENat.LEInfty.out
    letI := normSqSublevelRiemannianBundle hc hn
    normalCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
      (fun q : (𝓡∂ (n + 1)).boundary {x : F | ‖x‖ ^ (2 : ℕ) ≤ c} ↦
        ((q : {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}) : F))
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ‖x‖ ^ (2 : ℕ))
        (q : {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}))) (q, r) u w =
      (1 - r / √c) ^ 2 * boundaryInducedForm q u w :=
  normalCoordinateForm_boundary_of_eq_smul_add (b := 0) (contDiff_norm_sq ℝ).contMDiff
    (isRegularValue_norm_sq hc.ne') hn
    (fun q ↦ (riemannianExpAlong_normSqSublevel hc hn q r).trans (add_zero _).symm) q u w

/-- The boundary normal coordinates of the closed exterior of the ball of radius `√c` are
`E (q, r) = (1 + r / √c) q`. -/
theorem riemannianExpAlong_normSqGe
    (q : letI := normSqGeChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}) (r : ℝ) :
    letI := normSqGeChartedSpace hc hn
    riemannianExpAlong 𝓘(ℝ, F)
      (fun q : (𝓡∂ (n + 1)).boundary {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c} ↦
        ((q : {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}) : F))
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ -‖x‖ ^ (2 : ℕ))
        (q : {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}))) (q, r) =
      (1 + r / √c) • ((q : {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}) : F) := by
  have hq := norm_eq_sqrt_of_mem_boundary_normSqGe hc hn q
  have hν : NormedSpace.fromTangentSpace ((q : {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}) : F)
      (NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ -‖x‖ ^ (2 : ℕ))
        (q : {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}))) =
      -((√c)⁻¹ • ((q : {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}) : F)) := by
    rw [← Pi.neg_def, mgradient_neg, NormedSpace.normalize_neg, map_neg, NormedSpace.normalize,
      map_smul, norm_mgradient_norm_sq_model_space,
      fromTangentSpace_mgradient_norm_sq_model_space, hq, smul_smul]
    congr 2
    field_simp
  rw [riemannianExpAlong_def, riemannianExp_model_space, map_smul, map_neg, hν]
  module

/-- **The metric in normal coordinates of the closed exterior** of the ball of radius `√c`:
`h_r = (1 + r / √c)² h`, where `h` is the induced metric of the boundary sphere. -/
theorem normalCoordinateForm_normSqGe
    (q : letI := normSqGeChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}) (r : ℝ)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqGeChartedSpace hc hn
    haveI := isManifold_normSqGe hc hn
    letI := normSqGeRiemannianBundle hc hn
    normalCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
      (fun q : (𝓡∂ (n + 1)).boundary {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c} ↦
        ((q : {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}) : F))
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ -‖x‖ ^ (2 : ℕ))
        (q : {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}))) (q, r) u w =
      (1 + r / √c) ^ 2 * boundaryInducedForm q u w :=
  normalCoordinateForm_boundary_of_eq_smul_add (b := 0) contMDiff_neg_norm_sq_model_space
    (isRegularValue_neg_norm_sq (neg_ne_zero.2 hc.ne')) hn
    (fun q ↦ (riemannianExpAlong_normSqGe hc hn q r).trans (add_zero _).symm) q u w

end Sphere

section HalfSpace

omit [FiniteDimensional ℝ F] in
/-- The linear function `x ↦ ⟪e, x⟫` is smooth. -/
theorem contMDiff_inner_const_left (e : F) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ fun x : F ↦ ⟪e, x⟫_ℝ :=
  (innerSL ℝ e).contDiff.contMDiff

/-- The gradient of `x ↦ ⟪e, x⟫` for the flat metric is `e`. -/
theorem fromTangentSpace_mgradient_inner_const_left (e x : F) :
    NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, F) (fun x : F ↦ ⟪e, x⟫_ℝ) x) = e := by
  have h : HasGradientAt (fun x : F ↦ ⟪e, x⟫_ℝ) e x := (innerSL ℝ e).hasFDerivAt
  rw [mgradient_eq_gradient_of_eq rfl, h.gradient]
  exact NormedSpace.fromTangentSpace_apply _ _

omit [FiniteDimensional ℝ F] in
/-- For a unit vector `e`, every value is a regular value of `x ↦ ⟪e, x⟫`. -/
theorem isRegularValue_inner_const_left {e : F} (he : ‖e‖ = 1) (a : ℝ) :
    IsRegularValue 𝓘(ℝ, F) 𝓘(ℝ) (fun x : F ↦ ⟪e, x⟫_ℝ) a := by
  refine isRegularValue_iff.2 fun x _ ↦ ?_
  have h : HasFDerivAt (fun x : F ↦ ⟪e, x⟫_ℝ) (innerSL ℝ e) x := (innerSL ℝ e).hasFDerivAt
  rw [isRegularPoint_iff_surjective_fderiv, h.fderiv]
  refine LinearMap.surjective_of_ne_zero (f := (innerSL ℝ e).toLinearMap) fun h0 ↦
    norm_ne_zero_iff.1 (he ▸ one_ne_zero) (inner_self_eq_zero.1 (LinearMap.congr_fun h0 e))

variable {e : F} (he : ‖e‖ = 1) (a : ℝ) (hn : finrank ℝ F = n + 1)

/-- The half-space atlas of the half-space `{⟪e, x⟫ ≤ a}`, for a unit vector `e`:
`TauCeti.scalarRegularSublevelChartedSpace` for `x ↦ ⟪e, x⟫` at `a`. -/
abbrev halfSpaceChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) {x : F | ⟪e, x⟫_ℝ ≤ a} :=
  scalarRegularSublevelChartedSpace ((contMDiff_inner_const_left e).of_le ENat.LEInfty.out)
    (isRegularValue_inner_const_left he a) hn

include he in
/-- The boundary normal coordinates of the half-space `{⟪e, x⟫ ≤ a}`, for a unit vector `e`, are
`E (q, r) = q - r e`. -/
theorem riemannianExpAlong_halfSpace {ι : Type*} (g : ι → F) (q : ι) (r : ℝ) :
    riemannianExpAlong 𝓘(ℝ, F) g
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ⟪e, x⟫_ℝ) (g q))) (q, r) =
      g q - r • e := by
  have hν : NormedSpace.fromTangentSpace (g q)
      (NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ⟪e, x⟫_ℝ) (g q))) = e := by
    rw [NormedSpace.normalize, map_smul, norm_tangentSpace_vectorSpace,
      fromTangentSpace_mgradient_inner_const_left, he, inv_one, one_smul]
  rw [riemannianExpAlong_def, riemannianExp_model_space, map_smul, map_neg, hν]
  module

/-- **The metric in normal coordinates of a half-space** `{⟪e, x⟫ ≤ a}`, for a unit vector `e`, is
the induced metric of the boundary hyperplane: `h_r = h` for every `r`. -/
theorem normalCoordinateForm_halfSpace
    (q : letI := halfSpaceChartedSpace he a hn
      (𝓡∂ (n + 1)).boundary {x : F | ⟪e, x⟫_ℝ ≤ a}) (r : ℝ)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    let hf := contMDiff_inner_const_left e
    let hreg := isRegularValue_inner_const_left he a
    letI := halfSpaceChartedSpace he a hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x : F | ⟪e, x⟫_ℝ ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    normalCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
      (fun q : (𝓡∂ (n + 1)).boundary {x : F | ⟪e, x⟫_ℝ ≤ a} ↦
        ((q : {x : F | ⟪e, x⟫_ℝ ≤ a}) : F))
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ⟪e, x⟫_ℝ)
        (q : {x : F | ⟪e, x⟫_ℝ ≤ a}))) (q, r) u w = boundaryInducedForm q u w := by
  let := halfSpaceChartedSpace he a hn
  have h := normalCoordinateForm_boundary_of_eq_smul_add (r := r) (k := 1) (b := -(r • e))
    (contMDiff_inner_const_left e)
    (isRegularValue_inner_const_left he a) hn
    (fun q ↦ (riemannianExpAlong_halfSpace he
      (fun q : (𝓡∂ (n + 1)).boundary {x : F | ⟪e, x⟫_ℝ ≤ a} ↦
        ((q : {x : F | ⟪e, x⟫_ℝ ≤ a}) : F)) q r).trans (by module)) q u w
  exact h.trans (by ring)

/-- The boundary hyperplane of a half-space `{⟪e, x⟫ ≤ a}`, for a unit vector `e`, has `II = 0`,
since the metric in boundary normal coordinates does not depend on `r`. -/
theorem boundarySecondFundamentalForm_halfSpace
    (q : letI := halfSpaceChartedSpace he a hn
      (𝓡∂ (n + 1)).boundary {x : F | ⟪e, x⟫_ℝ ≤ a}) :
    let hf := contMDiff_inner_const_left e
    let hreg := isRegularValue_inner_const_left he a
    letI := halfSpaceChartedSpace he a hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x : F | ⟪e, x⟫_ℝ ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
    boundarySecondFundamentalForm q = 0 := by
  intro hf hreg
  ext u w
  rw [boundarySecondFundamentalForm_eq_neg_half_deriv hf hreg hn q u w,
    funext fun r ↦ normalCoordinateForm_halfSpace he a hn q r u w, deriv_const, mul_zero]
  rfl

end HalfSpace

end TauCeti

end
