/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.NormalCoordinates
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Ball
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Exterior
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.HalfSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Boundary normal coordinates of a ball, its exterior and a half-space

Let `F` be a finite-dimensional real inner product space with its flat metric. This file computes
the boundary normal coordinates `E (q, r) = exp_q (r ν q)`
(`TauCeti.Manifold.riemannianExpAlong`), for the inward unit normal `ν`, and the metric `h_r` in
these coordinates (`TauCeti.Manifold.fermiCoordinateForm`) in terms of the induced metric `h` of
the boundary, for three regular domains.

* The closed ball of radius `√c`: `E (q, r) = (1 - r / √c) q` and `h_r = (1 - r / √c)² h`
  (`TauCeti.fermiCoordinateForm_normSqSublevel`). So `-½ ∂_r h_r = h / √c` at `r = 0`, which is
  the second fundamental form of the sphere
  (`TauCeti.boundarySecondFundamentalForm_normSqSublevel_eq_inv_sqrt_smul_boundaryInducedForm`).
* The closed exterior of that ball: `E (q, r) = (1 + r / √c) q` and `h_r = (1 + r / √c)² h`
  (`TauCeti.fermiCoordinateForm_normSqGe`), so `-½ ∂_r h_r = -h / √c`, which is
  `TauCeti.boundarySecondFundamentalForm_normSqGe`. The sphere is the same; the sign comes from the
  choice of the side.
* The half-space `{⟪e, x⟫ ≤ a}` for `e ≠ 0`: `E (q, r) = q - r e / |e|` and `h_r = h`
  (`TauCeti.fermiCoordinateForm_halfSpace`), so `II = 0`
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
private theorem fermiCoordinateForm_boundary_of_eq_smul_add {r k : ℝ} {b : F}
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
    fermiCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
      (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : F))
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) f (q : {x | f x ≤ a}))) (q, r) u w =
      k ^ 2 * boundaryInducedForm q u w := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  have hι := ((contMDiff_subtypeVal_subtypeVal_boundary_scalarRegularSublevel hf hreg hn)
    |>.mdifferentiableAt (by simp) (x := q))
  rw [← fermiCoordinateForm_boundary_zero hf hreg hn, fermiCoordinateForm_zero,
    fermiCoordinateForm_apply]
  have key (φ : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → F)
      (hφ : φ = fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦
        k • ((q : {x | f x ≤ a}) : F) + b) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) φ q v =
        k • mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : F)) q v := by
    subst hφ
    have hkι : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
        (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ k • ((q : {x | f x ≤ a}) : F)) q :=
      hι.const_smul k
    rw [mvfderiv_fun_add hkι mdifferentiableAt_const, mvfderiv_const_smul hι,
      mvfderiv_const, add_zero, smul_apply]
  have hφ := key _ (funext hE)
  simp only [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply] at hφ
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

/-- **The metric in Fermi coordinates of the closed ball** of radius `√c`:
`h_r = (1 - r / √c)² h`, where `h` is the induced metric of the boundary sphere. -/
theorem fermiCoordinateForm_normSqSublevel
    (q : letI := normSqSublevelChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}) (r : ℝ)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqSublevelChartedSpace hc hn
    haveI := isManifold_normSqSublevel hc hn ENat.LEInfty.out
    letI := normSqSublevelRiemannianBundle hc hn
    fermiCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
      (fun q : (𝓡∂ (n + 1)).boundary {x : F | ‖x‖ ^ (2 : ℕ) ≤ c} ↦
        ((q : {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}) : F))
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ‖x‖ ^ (2 : ℕ))
        (q : {x : F | ‖x‖ ^ (2 : ℕ) ≤ c}))) (q, r) u w =
      (1 - r / √c) ^ 2 * boundaryInducedForm q u w :=
  fermiCoordinateForm_boundary_of_eq_smul_add (b := 0) (contDiff_norm_sq ℝ).contMDiff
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

/-- **The metric in Fermi coordinates of the closed exterior** of the ball of radius `√c`:
`h_r = (1 + r / √c)² h`, where `h` is the induced metric of the boundary sphere. -/
theorem fermiCoordinateForm_normSqGe
    (q : letI := normSqGeChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}) (r : ℝ)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqGeChartedSpace hc hn
    haveI := isManifold_normSqGe hc hn
    letI := normSqGeRiemannianBundle hc hn
    fermiCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
      (fun q : (𝓡∂ (n + 1)).boundary {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c} ↦
        ((q : {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}) : F))
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ -‖x‖ ^ (2 : ℕ))
        (q : {x : F | -‖x‖ ^ (2 : ℕ) ≤ -c}))) (q, r) u w =
      (1 + r / √c) ^ 2 * boundaryInducedForm q u w :=
  fermiCoordinateForm_boundary_of_eq_smul_add (b := 0) contMDiff_neg_norm_sq_model_space
    (isRegularValue_neg_norm_sq (neg_ne_zero.2 hc.ne')) hn
    (fun q ↦ (riemannianExpAlong_normSqGe hc hn q r).trans (add_zero _).symm) q u w

end Sphere

section HalfSpace

variable (e : F)

/-- The boundary normal coordinates of the half-space `{⟪e, x⟫ ≤ a}` are
`E (q, r) = q - r e / |e|`. -/
theorem riemannianExpAlong_halfSpace {ι : Type*} (g : ι → F) (q : ι) (r : ℝ) :
    riemannianExpAlong 𝓘(ℝ, F) g
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ⟪e, x⟫_ℝ) (g q))) (q, r) =
      g q - r • NormedSpace.normalize e := by
  have hν : NormedSpace.fromTangentSpace (g q)
      (NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ⟪e, x⟫_ℝ) (g q))) =
      NormedSpace.normalize e := by
    rw [NormedSpace.normalize, map_smul, norm_tangentSpace_vectorSpace,
      fromTangentSpace_mgradient_inner_const_left_model_space, NormedSpace.normalize]
  rw [riemannianExpAlong_def, riemannianExp_model_space, map_smul, map_neg, hν]
  module

variable {e} (he : e ≠ 0) (a : ℝ) (hn : finrank ℝ F = n + 1)

/-- **The metric in Fermi coordinates of a half-space** `{⟪e, x⟫ ≤ a}`, for `e ≠ 0`, is
the induced metric of the boundary hyperplane: `h_r = h` for every `r`. -/
theorem fermiCoordinateForm_halfSpace
    (q : letI := halfSpaceChartedSpace he a hn
      (𝓡∂ (n + 1)).boundary {x : F | ⟪e, x⟫_ℝ ≤ a}) (r : ℝ)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := halfSpaceChartedSpace he a hn
    haveI := isManifold_halfSpace he a hn
    letI := halfSpaceRiemannianBundle he a hn
    fermiCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, F)
      (fun q : (𝓡∂ (n + 1)).boundary {x : F | ⟪e, x⟫_ℝ ≤ a} ↦
        ((q : {x : F | ⟪e, x⟫_ℝ ≤ a}) : F))
      (fun q ↦ -NormedSpace.normalize (mgradient 𝓘(ℝ, F) (fun x : F ↦ ⟪e, x⟫_ℝ)
        (q : {x : F | ⟪e, x⟫_ℝ ≤ a}))) (q, r) u w = boundaryInducedForm q u w := by
  let := halfSpaceChartedSpace he a hn
  have h := fermiCoordinateForm_boundary_of_eq_smul_add (r := r) (k := 1)
    (b := -(r • NormedSpace.normalize e))
    (contMDiff_inner_const_left e)
    (isRegularValue_inner_const_left he a) hn
    (fun q ↦ (riemannianExpAlong_halfSpace e
      (fun q : (𝓡∂ (n + 1)).boundary {x : F | ⟪e, x⟫_ℝ ≤ a} ↦
        ((q : {x : F | ⟪e, x⟫_ℝ ≤ a}) : F)) q r).trans (by module)) q u w
  rw [h, one_pow, one_mul]

/-- The boundary hyperplane of a half-space `{⟪e, x⟫ ≤ a}`, for `e ≠ 0`, has `II = 0`,
since the metric in boundary normal coordinates does not depend on `r`. -/
theorem boundarySecondFundamentalForm_halfSpace
    (q : letI := halfSpaceChartedSpace he a hn
      (𝓡∂ (n + 1)).boundary {x : F | ⟪e, x⟫_ℝ ≤ a}) :
    letI := halfSpaceChartedSpace he a hn
    haveI := isManifold_halfSpace he a hn
    letI := halfSpaceRiemannianBundle he a hn
    haveI := isContMDiffRiemannianBundle_halfSpace he a hn
    boundarySecondFundamentalForm q = 0 := by
  ext u w
  rw [boundarySecondFundamentalForm_eq_neg_half_deriv (contMDiff_inner_const_left e)
      (isRegularValue_inner_const_left he a) hn q u w,
    funext fun r ↦ fermiCoordinateForm_halfSpace he a hn q r u w, deriv_const, mul_zero]
  simp

end HalfSpace

end TauCeti

end
