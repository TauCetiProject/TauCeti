/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic

/-!
# Second-order contact of ambient geodesics with the boundary

Let `M` be a Riemannian manifold with boundary modelled on the half-space `𝓡∂ (n + 1)`, let
`j : M → N` be a local Riemannian isometry into a Riemannian manifold `N`, for instance the
inclusion of a regular domain, and let `ρ : N → ℝ` be a function for which `ρ ∘ j` is a boundary
defining function of `M` near `q ∈ ∂M`. A geodesic `γ` of `N` with `γ 0 = j q` may leave `M`, and
`ρ ∘ γ` measures how:

* `(ρ ∘ γ)'(0) = |grad ρ| ⟪dj ν_in, γ'(0)⟫`
  (`TauCeti.IsBoundaryDefiningFunctionOn.hasDerivWithinAt_comp_geodesic_of_comp`);
* if `γ'(0) = dj dι u` is tangent to the boundary, `(ρ ∘ γ)''(0) = -|grad ρ| II_q(u, u)`
  (`TauCeti.IsBoundaryDefiningFunctionOn.hasDerivWithinAt_derivWithin_comp_geodesic_of_comp`), and
  `ρ (γ t) = -½ |grad ρ| II_q(u, u) t² + O(t³)`
  (`TauCeti.IsBoundaryDefiningFunctionOn.isBigO_comp_geodesic_of_comp`).

Hence the boundary is strictly convex at `q` exactly when `(ρ ∘ γ)''(0) < 0` for every geodesic `γ`
of `N` through `j q` with nonzero velocity tangent to the boundary
(`TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_forall_geodesic`). For the first and
second derivatives `H_G ρ (β)` and `H_G² ρ (β)` of `ρ` along the geodesic whose initial velocity is
the metric dual of a covector `β ≠ 0` at `j q`, this is the condition
`H_G ρ (β) = 0 → H_G² ρ (β) < 0`
(`TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_forall_covector`). At a strictly
convex point the geodesics of `N` tangent to the boundary leave `{ρ ≥ 0}` immediately, in both time
directions (`TauCeti.IsBoundaryDefiningFunctionOn.eventually_comp_geodesic_neg`,
`TauCeti.eventually_lt_geodesic_of_isStrictlyConvexAt_scalarRegularSublevel`).

The geodesics of `M` itself are the subject of
`TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Geodesic`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemmas 3.1.12 and 3.1.13.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016).
-/

public section

open Bundle Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti

namespace IsBoundaryDefiningFunctionOn

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {j : M → N} {ρ : N → ℝ} {U : Set M} {q : (𝓡∂ (n + 1)).boundary M} {γ : ℝ → N} {s : Set ℝ}

section Derivatives

variable [IsManifold J 2 N] [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- **First-order contact.** Let `ρ ∘ j` be a boundary defining function of `M` near `q ∈ ∂M`, for a
local Riemannian isometry `j : M → N`. Along a geodesic `γ` of `N` with initial data `(j q, v)`,
`(ρ ∘ γ)'(0) = |grad ρ| ⟪dj ν_in, v⟫`. -/
theorem hasDerivWithinAt_comp_geodesic_of_comp
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : MDifferentiableAt J 𝓘(ℝ) ρ (j q)) {v : TangentSpace J (j q)}
    (h : Manifold.IsGeodesicCurveOnFrom J γ s (j q) v) :
    HasDerivWithinAt (ρ ∘ γ) (‖Manifold.mgradient J ρ (j q)‖ *
      ⟪mfderiv (𝓡∂ (n + 1)) J j q (inwardUnitNormal q), v⟫_ℝ) s 0 := by
  refine (h.hasDerivWithinAt_comp hρ).congr_deriv ?_
  rw [hρU.mfderiv_inwardUnitNormal_of_comp hj hqU hρ, real_inner_smul_left,
    Manifold.inner_mgradient, mul_inv_cancel_left₀ (hρU.norm_mgradient_pos_of_comp hj hqU hρ).ne']

variable {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q}

/-- The Hessian of `ρ` on the tangent vector `dj dι u` of the boundary is `-|grad ρ| II_q(u, u)`. -/
private theorem hessian_eq_neg_mul (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) :
    Manifold.hessian J ρ (j q)
        (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))
        (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) =
      -(‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u) := by
  rw [hρU.boundarySecondFundamentalForm_apply_of_comp hj hqU hρ, mul_div_cancel₀ _
    (hρU.norm_mgradient_pos_of_comp hj hqU (hρ.mdifferentiableAt (by norm_num))).ne', neg_neg]

omit [IsManifold (𝓡∂ (n + 1)) 2 M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [FiniteDimensional ℝ F] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- The differential of `ρ` vanishes on the tangent vector `dj dι u` of the boundary. -/
private theorem mvfderiv_eq_zero (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : MDifferentiableAt J 𝓘(ℝ) ρ (j q)) :
    mvfderiv J ρ (j q) (mfderiv (𝓡∂ (n + 1)) J j q
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) = 0 :=
  LinearMap.mem_ker.1 ((hρU.range_mfderiv_comp_eq_ker_mvfderiv hqU (hj.mdifferentiableAt q)
    (hj.isInvertible_mfderiv q).surjective hρ).le ⟨u, rfl⟩)

/-- **Second-order contact.** Let `ρ ∘ j` be a boundary defining function of `M` near `q ∈ ∂M`, for
a local Riemannian isometry `j : M → N`. Along a geodesic `γ` of `N` which starts at `j q` with the
velocity `dj dι u` tangent to the boundary, `(ρ ∘ γ)''(0) = -|grad ρ| II_q(u, u)`. -/
theorem hasDerivWithinAt_derivWithin_comp_geodesic_of_comp
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    (h : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    HasDerivWithinAt (derivWithin (ρ ∘ γ) s)
      (-(‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u)) s 0 :=
  (h.hasDerivWithinAt_derivWithin_comp hρ).congr_deriv (hρU.hessian_eq_neg_mul hj hqU hρ)

/-- **Tangent geodesics leave.** Let `ρ ∘ j` be a boundary defining function of `M` near `q ∈ ∂M`,
for a local Riemannian isometry `j : M → N`. If the boundary is strictly convex at `q`, a geodesic
`γ` of `N` on a neighbourhood of `0`, which starts at `j q` with a nonzero velocity `dj dι u`
tangent to the boundary, satisfies `ρ (γ t) < 0` for all `t ≠ 0` near `0`. -/
theorem eventually_comp_geodesic_neg (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) (hq : IsStrictlyConvexAt q) (hu : u ≠ 0) (hs : s ∈ 𝓝 0)
    (h : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    ∀ᶠ t in 𝓝[≠] 0, ρ (γ t) < 0 := by
  have hρ1 : MDifferentiableAt J 𝓘(ℝ) ρ (j q) := hρ.mdifferentiableAt two_ne_zero
  have hz : ρ (j q) = 0 := hρU.eq_zero _ hqU q.property
  simpa only [hz] using h.eventually_nhdsNE_lt_of_hessian_neg hs hρ
    (hρU.mvfderiv_eq_zero hj hqU hρ1)
    ((hρU.hessian_eq_neg_mul hj hqU hρ).trans_lt (neg_lt_zero.2
      (mul_pos (hρU.norm_mgradient_pos_of_comp hj hqU hρ1) (isStrictlyConvexAt_iff.1 hq u hu))))

end Derivatives

section Smooth

variable [IsManifold J ∞ N] [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Second-order expansion at a tangency.** Let `ρ ∘ j` be a boundary defining function of `M`
near `q ∈ ∂M`, for a local Riemannian isometry `j : M → N` and a function `ρ` which is `C³` at
`j q`. Along a geodesic `γ` of `N` which starts at `j q` with the velocity `dj dι u` tangent to the
boundary, `ρ (γ t) = -½ |grad ρ| II_q(u, u) t² + O(t³)` as `t → 0`. -/
theorem isBigO_comp_geodesic_of_comp (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 3 ρ (j q)) (hs : s ∈ 𝓝 0)
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q}
    (h : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    (fun t ↦ ρ (γ t) - -(1 / 2) * ‖Manifold.mgradient J ρ (j q)‖ *
        boundarySecondFundamentalForm q u u * t ^ 2) =O[𝓝 0] fun t ↦ t ^ 3 := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hz : ρ (j q) = 0 := hρU.eq_zero _ hqU q.property
  refine (h.isBigO_comp_sub_taylor_two hs hρ).congr_left fun t ↦ ?_
  rw [hz, hρU.mvfderiv_eq_zero hj hqU (hρ.mdifferentiableAt (by norm_num)),
    hρU.hessian_eq_neg_mul hj hqU (hρ.of_le (by norm_num))]
  ring

variable [J.Boundaryless] [T2Space N]

/-- **Strict convexity through the geodesics of the ambient manifold.** Let `ρ ∘ j` be a boundary
defining function of `M` near `q ∈ ∂M`, for a local Riemannian isometry `j : M → N`. The boundary is
strictly convex at `q` iff `(ρ ∘ γ)''(0) < 0` for every geodesic `γ` of `N`, on a neighbourhood of
`0`, which starts at `j q` with a nonzero velocity `dj dι u` tangent to the boundary. -/
theorem isStrictlyConvexAt_iff_forall_geodesic (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) :
    IsStrictlyConvexAt q ↔ ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q, u ≠ 0 →
      ∀ (γ : ℝ → N), ∀ s ∈ 𝓝 (0 : ℝ), Manifold.IsGeodesicCurveOnFrom J γ s (j q)
        (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) →
        deriv (deriv (ρ ∘ γ)) 0 < 0 := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hpos := hρU.norm_mgradient_pos_of_comp hj hqU (hρ.mdifferentiableAt (by norm_num))
  rw [isStrictlyConvexAt_iff]
  refine forall₂_congr fun u _ ↦ ⟨fun hII γ s hs h ↦ ?_, fun H ↦ ?_⟩
  · rw [(h.hasDerivAt_deriv_comp hs hρ).deriv, hρU.hessian_eq_neg_mul hj hqU hρ]
    exact neg_lt_zero.2 (mul_pos hpos hII)
  · have h := Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := J) (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))
    have hs := Manifold.isOpen_geodesicInterval.mem_nhds h.zero_mem
    have hd := H _ _ hs h
    rw [(h.hasDerivAt_deriv_comp hs hρ).deriv, hρU.hessian_eq_neg_mul hj hqU hρ, neg_lt_zero] at hd
    exact (mul_pos_iff_of_pos_left hpos).1 hd

/-- **Strict convexity through covectors.** Let `ρ ∘ j` be a boundary defining function of `M` near
`q ∈ ∂M`, for a local Riemannian isometry `j : M → N`. For a covector `β` of `N` at `j q`, let
`H_G ρ (β)` and `H_G² ρ (β)` be the first and second derivatives at `0` of `ρ` along the geodesic of
`N` whose initial velocity is the metric dual of `β`. The boundary is strictly convex at `q` iff
`H_G ρ (β) = 0` implies `H_G² ρ (β) < 0` for every nonzero `β`. -/
theorem isStrictlyConvexAt_iff_forall_covector (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) (hqU : (q : M) ∈ U)
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) :
    IsStrictlyConvexAt q ↔ ∀ β : TangentSpace J (j q) →L[ℝ] ℝ, β ≠ 0 →
      deriv (ρ ∘ Manifold.maximalGeodesic J N (j q) (Riemannian.Tensor.rieszDual (j q) β)) 0 = 0 →
      deriv (deriv
        (ρ ∘ Manifold.maximalGeodesic J N (j q) (Riemannian.Tensor.rieszDual (j q) β))) 0 < 0 := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hρ1 : MDifferentiableAt J 𝓘(ℝ) ρ (j q) := hρ.mdifferentiableAt (by norm_num)
  have hpos := hρU.norm_mgradient_pos_of_comp hj hqU hρ1
  have hrange := hρU.range_mfderiv_comp_eq_ker_mvfderiv hqU (hj.mdifferentiableAt q)
    (hj.isInvertible_mfderiv q).surjective hρ1
  have h (v : TangentSpace J (j q)) :=
    Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := J) (j q) v
  have hs (v : TangentSpace J (j q)) :=
    Manifold.isOpen_geodesicInterval.mem_nhds (h v).zero_mem
  simp only [((h _).hasDerivAt_comp (hs _) hρ1).deriv,
    ((h _).hasDerivAt_deriv_comp (hs _) hρ).deriv]
  rw [isStrictlyConvexAt_iff]
  constructor
  · intro hII β hβ hβ0
    obtain ⟨u, hu⟩ := hrange.ge (LinearMap.mem_ker.2 hβ0)
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hβ (ContinuousLinearMap.ext fun w ↦ by
        rw [← Riemannian.Tensor.inner_rieszDual, ← hu]
        simp)
    rw [← hu]
    exact (hρU.hessian_eq_neg_mul hj hqU hρ).trans_lt (neg_lt_zero.2 (mul_pos hpos (hII u hu0)))
  · intro H u hu
    have hv := H ((Riemannian.Tensor.rieszDual (I := J) (j q)).symm
      (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)))
    rw [LinearIsometryEquiv.apply_symm_apply, hρU.hessian_eq_neg_mul hj hqU hρ, neg_lt_zero] at hv
    refine (mul_pos_iff_of_pos_left hpos).1 (hv (fun h0 ↦ hu ?_)
      (hρU.mvfderiv_eq_zero hj hqU hρ1))
    rw [LinearIsometryEquiv.symm_apply_eq] at h0
    have hv0 := h0.trans (ext_inner_right ℝ (y := (0 : TangentSpace J (j q))) fun w ↦ by
      rw [Riemannian.Tensor.inner_rieszDual, inner_zero_left, zero_apply])
    exact hj.injective_mfderiv_comp_mfderiv_subtypeVal q (by simpa using hv0)

end Smooth

end IsBoundaryDefiningFunctionOn

section Sublevel

variable {n : ℕ} {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]
  {f : N → ℝ} {a : ℝ}

/-- **Tangent geodesics leave a strictly convex regular sublevel.** Let `D = {f ≤ a}` be a regular
sublevel with the pulled-back metric, strictly convex at the boundary point `q`. A geodesic `γ` of
`N` on a neighbourhood of `0`, which starts at `q` with a nonzero velocity tangent to the boundary,
is outside `D` for all `t ≠ 0` near `0`. -/
theorem eventually_lt_geodesic_of_isStrictlyConvexAt_scalarRegularSublevel
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)
    {q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a}}
    (hq : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
      letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
      haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
      IsStrictlyConvexAt q)
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} (hu : u ≠ 0) {γ : ℝ → N} {s : Set ℝ}
    (hs : s ∈ 𝓝 0)
    (h : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      Manifold.IsGeodesicCurveOnFrom I γ s ((q : {x | f x ≤ a}) : N)
        (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) q
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → {x | f x ≤ a}) q u))) :
    ∀ᶠ t in 𝓝[≠] 0, a < f (γ t) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  exact (IsBoundaryDefiningFunctionOn.eventually_comp_geodesic_neg (ρ := fun y ↦ a - f y)
    (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn)
    (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn) (mem_univ _)
    (contMDiffAt_const.sub ((hf.of_le (by simp)) _)) hq hu hs h).mono fun _ ↦ sub_neg.1

end Sublevel

end TauCeti
