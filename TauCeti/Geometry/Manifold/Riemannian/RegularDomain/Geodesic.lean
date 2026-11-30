/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Geodesic contact with the boundary of a regular domain

Let `j : M → N` be a local Riemannian isometry from a Riemannian manifold with boundary `M` into
a Riemannian manifold `N`, and let `ρ : N → ℝ` be such that `ρ ∘ j` is a boundary defining
function of `M` near `q ∈ ∂M`. Along an ambient geodesic `γ` of `N` with `γ(0) = j q` and
tangent velocity `γ'(0) = dj(dι u)` (`u ∈ T_q∂M`):

* `(ρ ∘ γ)(0) = 0`, `(ρ ∘ γ)'(0) = 0`, and `(ρ ∘ γ)''(0) = -|grad^N ρ(j q)| II_q(u, u)`
  (`IsBoundaryDefiningFunctionOn.comp_isGeodesicCurveOnFrom_zero_eq_zero`,
  `IsBoundaryDefiningFunctionOn.derivWithin_comp_isGeodesicCurveOnFrom_eq_zero_of_comp`,
  `IsBoundaryDefiningFunctionOn.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOnFrom_of_comp`,
  `IsBoundaryDefiningFunctionOn.deriv_deriv_comp_isGeodesicCurveOnFrom`), with
  second-order Taylor expansions `= o(t²)` and `= O(t³)`
  (`TauCeti.IsBoundaryDefiningFunctionOn.isLittleO_comp_isGeodesicCurveOnFrom`,
  `TauCeti.IsBoundaryDefiningFunctionOn.isBigO_comp_isGeodesicCurveOnFrom`).
* **Tangent ambient geodesics leave:** if `∂M` is strictly convex at `q` and `u ≠ 0`, then
  `ρ(γ(t)) < 0` (so `γ(t) ∉ j '' U`) for `t ≠ 0` near `0`
  (`TauCeti.IsBoundaryDefiningFunctionOn.eventually_comp_neg_of_isStrictlyConvexAt`).
* **Ambient geodesic characterization of strict convexity:** for a boundaryless `N` with smooth
  metric, `∂M` is strictly convex at `q` iff `(ρ ∘ γ)''(0) < 0` for the maximal geodesic `γ` in
  every nonzero direction `dj(dι u)`
  (`TauCeti.IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_deriv_deriv_maximalGeodesic_neg`).

Specializations to regular sublevels `{x | f x ≤ a}` are given at the end.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemmas 3.1.12 and 3.1.13.
-/

public section

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

/-! ### Ambient geodesics and regular domains -/

section Ambient

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {j : M → N} {ρ : N → ℝ} {U : Set M}

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] in
/-- **First-order contact of an ambient curve with the boundary of an isometrically immersed
domain.** If `j : M → N` is a local Riemannian isometry and `ρ ∘ j` is a boundary defining function
near `q ∈ ∂M`, then any differentiable curve `γ : ℝ → N` with `γ t₀ = j q` satisfies
`(ρ ∘ γ)'(t₀) = |grad^N ρ(j q)| ⟨dj(ν_in(q)), γ'(t₀)⟩`. -/
theorem IsBoundaryDefiningFunctionOn.derivWithin_comp_curve_of_comp
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : MDifferentiableAt J 𝓘(ℝ) ρ (j q))
    {γ : ℝ → N} {s : Set ℝ} {t₀ : ℝ} (hs : UniqueDiffWithinAt ℝ s t₀)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J γ s t₀) (hq : γ t₀ = j q) :
    derivWithin (ρ ∘ γ) s t₀ =
      ‖Manifold.mgradient J ρ (j q)‖ *
        ⟪mfderiv (𝓡∂ (n + 1)) J j q (inwardUnitNormal q),
          hq ▸ Manifold.curveVelocityWithin J γ s t₀⟫_ℝ := by
  have hcomp := Manifold.hasDerivWithinAt_comp_curve (hq ▸ hρ)
    (Manifold.hasMFDerivWithinAt_curveVelocityWithin hγ)
  rw [hcomp.derivWithin hs, mvfderiv_eq_cast_apply hq, ← Manifold.inner_mgradient]
  nth_rw 1 [← hj.mfderiv_mgradient_comp hρ]
  rw [hρU.mgradient_eq_norm_smul_inwardUnitNormal hqU, map_smul,
    hj.norm_mvfderiv_comp_eq_norm_mgradient hρ, real_inner_smul_left]

private theorem Manifold.IsGeodesicCurveOnFrom.contDiffAt_comp_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    {ρ : N → ℝ} {p : N} {v : TangentSpace J p} {γ : ℝ → N} {s : Set ℝ} {k : ℕ}
    (hρ : ContMDiffAt J 𝓘(ℝ) k ρ p)
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s p v)
    (hγs : ContMDiffOn 𝓘(ℝ, ℝ) J k γ s) (hs : s ∈ 𝓝 (0 : ℝ)) :
    ContDiffAt ℝ k (ρ ∘ γ) 0 := by
  rw [← contMDiffAt_iff_contDiffAt]
  exact (hγ.base_eq ▸ hρ).comp 0 (hγs.contMDiffAt hs)

omit [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- **Zero-order contact of an ambient geodesic with a boundary defining function.** If `ρ ∘ j` is
a boundary defining function near `q ∈ ∂M` and `γ` is a geodesic of `N` starting at `j q`, then
`(ρ ∘ γ) 0 = 0`. -/
theorem IsBoundaryDefiningFunctionOn.comp_isGeodesicCurveOnFrom_zero_eq_zero
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) {v : TangentSpace J (j q)} {γ : ℝ → N} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q) v) :
    (ρ ∘ γ) 0 = 0 := by
  rw [Function.comp_apply, hγ.base_eq]
  exact hρU.eq_zero (q : M) hqU q.property

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- **First-order vanishing of an ambient geodesic tangent to the boundary.** If `j : M → N` is a
local Riemannian isometry, `ρ ∘ j` is a boundary defining function near `q ∈ ∂M`, and `γ` is a
geodesic of `N` on `s` starting at `j q` with velocity `dj(dι u)` for `u ∈ T_q∂M`, then
`derivWithin (ρ ∘ γ) s 0 = 0`. -/
theorem IsBoundaryDefiningFunctionOn.derivWithin_comp_isGeodesicCurveOnFrom_eq_zero_of_comp
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : MDifferentiableAt J 𝓘(ℝ) ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → N} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    derivWithin (ρ ∘ γ) s 0 = 0 := by
  rw [hρU.derivWithin_comp_curve_of_comp hj hqU hρ
      (hγ.isGeodesicCurveOn.uniqueDiffOn 0 hγ.zero_mem)
      (hγ.isGeodesicCurveOn.mdifferentiableOn 0 hγ.zero_mem) hγ.base_eq,
    hγ.curveVelocityWithin_eq, tangentSpace_cast_cast, hj.inner_mfderiv,
    inwardUnitNormal_def, inner_neg_left, inner_outwardUnitNormal_mfderiv_subtypeVal,
    neg_zero, mul_zero]

/-- **Second-order contact of an ambient geodesic tangent to the boundary.** If `j : M → N` is a
local Riemannian isometry, `ρ ∘ j` is a boundary defining function near `q ∈ ∂M`, and `γ` is a
geodesic of `N` on `s` starting at `j q` with velocity `dj(dι u)` for `u ∈ T_q∂M`, then
`HasDerivWithinAt (derivWithin (ρ ∘ γ) s) (-|grad^N ρ(j q)| II_q(u, u)) s 0`. -/
theorem IsBoundaryDefiningFunctionOn.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOnFrom_of_comp
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → N} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    HasDerivWithinAt (derivWithin (ρ ∘ γ) s)
      (-‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u) s 0 := by
  have hd :=
    hγ.isGeodesicCurveOn.hasDerivWithinAt_derivWithin_comp hγ.zero_mem (hγ.base_eq ▸ hρ)
  rw [hγ.curveVelocityWithin_eq, Manifold.hessian_cast_apply hγ.base_eq,
    hρU.hessian_mfderiv_subtypeVal_of_comp hj hqU hρ u u] at hd
  exact hd

/-- **Unrestricted second-order derivative contact of an ambient geodesic tangent to the boundary.**
When `s ∈ 𝓝 0`, `HasDerivAt (deriv (ρ ∘ γ)) (-|grad^N ρ(j q)| II_q(u, u)) 0`. -/
theorem IsBoundaryDefiningFunctionOn.hasDerivAt_deriv_comp_isGeodesicCurveOnFrom
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → N} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    HasDerivAt (deriv (ρ ∘ γ))
      (-‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u) 0 :=
  ((hρU.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOnFrom_of_comp hj hqU hρ hγ).hasDerivAt
    hs).congr_of_eventuallyEq ((eventually_mem_nhds_iff.mpr hs).mono fun _ ht ↦
      (derivWithin_of_mem_nhds ht).symm)

/-- **Second-order derivative formula for an ambient geodesic tangent to the boundary.** When the
parameter set contains a neighbourhood of `0`, `(ρ ∘ γ)''(0) = -|grad^N ρ(j q)| II_q(u, u)`. -/
theorem IsBoundaryDefiningFunctionOn.deriv_deriv_comp_isGeodesicCurveOnFrom
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → N} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    deriv (deriv (ρ ∘ γ)) 0 =
      -‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u :=
  (hρU.hasDerivAt_deriv_comp_isGeodesicCurveOnFrom hj hqU hρ hs hγ).deriv

/-- Quadratic Taylor polynomial of `ρ ∘ γ` at `0` along a tangent ambient geodesic. -/
private theorem IsBoundaryDefiningFunctionOn.taylorWithinEval_two_comp_isGeodesicCurveOnFrom
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → N} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) (t : ℝ) :
    taylorWithinEval (ρ ∘ γ) 2 univ 0 t =
      -‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u / 2 * t ^ 2 := by
  have h0 := hρU.comp_isGeodesicCurveOnFrom_zero_eq_zero hqU hγ
  have hd0 := hρU.derivWithin_comp_isGeodesicCurveOnFrom_eq_zero_of_comp hj hqU
    (hρ.mdifferentiableAt two_ne_zero) hγ
  rw [taylorWithinEval_univ_two, h0, ← derivWithin_of_mem_nhds hs, hd0,
    hρU.deriv_deriv_comp_isGeodesicCurveOnFrom hj hqU hρ hs hγ]
  ring

/-- **Second-order Taylor expansion (`o(t²)` form).** If `ρ` is `C²` at `j q`, an ambient geodesic
tangent to the boundary at `0` satisfies `ρ(γ(t)) = -½ |grad^N ρ(j q)| II_q(u, u) t² + o(t²)`. -/
theorem IsBoundaryDefiningFunctionOn.isLittleO_comp_isGeodesicCurveOnFrom
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → N} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    (fun t : ℝ ↦
        ρ (γ t) - (-‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u / 2 *
          t ^ 2)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
  have hcomp : ContDiffAt ℝ 2 (ρ ∘ γ) 0 :=
    hγ.contDiffAt_comp_zero hρ hγ.isGeodesicCurveOn.contMDiffOn hs
  simpa only [Function.comp_apply, sub_zero,
      hρU.taylorWithinEval_two_comp_isGeodesicCurveOnFrom hj hqU hρ hs hγ] using
    isLittleO_sub_taylorWithinEval_of_contDiffAt hcomp

/-- **Tangent ambient geodesics leave a strictly convex boundary.** If `∂M` is strictly convex
at `q` and `u ≠ 0` in `T_q∂M`, then an ambient geodesic `γ` with `γ(0) = j q` and `γ'(0) = dj(dι u)`
satisfies `ρ(γ(t)) < 0` for all sufficiently small nonzero `t`. -/
theorem IsBoundaryDefiningFunctionOn.eventually_comp_neg_of_isStrictlyConvexAt
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hq : IsStrictlyConvexAt q) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} (hu : u ≠ 0) {γ : ℝ → N} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ρ (γ t) < 0 := by
  have h0 : ρ (γ 0) = 0 := hρU.comp_isGeodesicCurveOnFrom_zero_eq_zero hqU hγ
  have hg'0 : deriv (ρ ∘ γ) 0 = 0 := by
    rw [← derivWithin_of_mem_nhds hs,
      hρU.derivWithin_comp_isGeodesicCurveOnFrom_eq_zero_of_comp hj hqU
        (hρ.mdifferentiableAt two_ne_zero) hγ]
  have hcomp : ContDiffAt ℝ 2 (ρ ∘ γ) 0 :=
    hγ.contDiffAt_comp_zero hρ hγ.isGeodesicCurveOn.contMDiffOn hs
  have hgrad_pos := hρU.norm_mgradient_pos_of_comp hj hqU (hρ.mdifferentiableAt two_ne_zero)
  have hd''_neg : deriv (deriv (ρ ∘ γ)) 0 < 0 := by
    rw [hρU.deriv_deriv_comp_isGeodesicCurveOnFrom hj hqU hρ hs hγ]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hgrad_pos) ((isStrictlyConvexAt_iff.1 hq) u hu)
  have hev := eventually_gt_of_deriv_deriv_neg hd''_neg hg'0 hcomp.continuousAt
  filter_upwards [hev] with t ht
  simpa only [Function.comp_apply, h0] using ht

/-- Corollary of `eventually_comp_neg_of_isStrictlyConvexAt`: under the same hypotheses,
`γ t ∉ j '' U` for all sufficiently small nonzero `t`. -/
theorem IsBoundaryDefiningFunctionOn.eventually_notMem_image_of_isStrictlyConvexAt
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hq : IsStrictlyConvexAt q) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} (hu : u ≠ 0) {γ : ℝ → N} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), γ t ∉ j '' U := by
  filter_upwards [hρU.eventually_comp_neg_of_isStrictlyConvexAt hj hqU hq hρ hu hs hγ]
    with t ht ⟨m, hmU, hm⟩
  exact (hρU.nonneg hmU).not_gt (by simpa [hm] using ht)

end Ambient

section AmbientC3

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 3 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y)]
  {j : M → N} {ρ : N → ℝ} {U : Set M}

/-- **Second-order Taylor expansion (`O(t³)` form).** When `N` is `C³` with a `C²` metric and `ρ`
is `C³` at `j q`, an ambient geodesic tangent to the boundary at `0` satisfies
`ρ(γ(t)) = -½ |grad^N ρ(j q)| II_q(u, u) t² + O(t³)`. -/
theorem IsBoundaryDefiningFunctionOn.isBigO_comp_isGeodesicCurveOnFrom
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : ContMDiffAt J 𝓘(ℝ) 3 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → N} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    (fun t : ℝ ↦
        ρ (γ t) - (-‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u / 2 *
          t ^ 2)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
  have : IsManifold J 2 N := IsManifold.of_le (n := 3) (by norm_num)
  have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := 2) (by norm_num)
  have hcomp : ContDiffAt ℝ 3 (ρ ∘ γ) 0 :=
    hγ.contDiffAt_comp_zero hρ
      (by exact_mod_cast hγ.isGeodesicCurveOn.contMDiffOn_of_le (m := 3) (k := 2) 1 le_rfl le_rfl)
      hs
  have hρ2 : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q) := hρ.of_le (by norm_num)
  simpa only [Function.comp_apply, sub_zero,
      hρU.taylorWithinEval_two_comp_isGeodesicCurveOnFrom hj hqU hρ2 hs hγ] using
    isBigO_sub_taylorWithinEval_of_contDiffAt (n := 2) hcomp

end AmbientC3

section AmbientSmooth

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] [T2Space N]
  {j : M → N} {ρ : N → ℝ} {U : Set M}

/-- **Characterization of strict convexity via ambient geodesics.** For a boundaryless smooth
Riemannian manifold `N`, `∂M` is strictly convex at `q` iff `(ρ ∘ γ)''(0) < 0` for the maximal
geodesic `γ` starting at `j q` in every nonzero direction `dj(dι u)`. -/
theorem IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_deriv_deriv_maximalGeodesic_neg
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q)) :
    IsStrictlyConvexAt q ↔
      ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q, u ≠ 0 →
        deriv (deriv (ρ ∘ Manifold.maximalGeodesic J N (j q)
          (mfderiv (𝓡∂ (n + 1)) J j q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)))) 0 < 0 := by
  have : IsManifold J 2 N := IsManifold.of_le ENat.LEInfty.out
  have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad_pos := hρU.norm_mgradient_pos_of_comp hj hqU (hρ.mdifferentiableAt two_ne_zero)
  have hdd : ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q,
      deriv (deriv (ρ ∘ Manifold.maximalGeodesic J N (j q)
        (mfderiv (𝓡∂ (n + 1)) J j q
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)))) 0 =
        -‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u := fun u ↦
    hρU.deriv_deriv_comp_isGeodesicCurveOnFrom hj hqU hρ
      (Manifold.isOpen_geodesicInterval.mem_nhds Manifold.zero_mem_geodesicInterval)
      (Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := J) (M := N) (j q) _)
  simp only [isStrictlyConvexAt_iff, hdd, mul_neg_iff, neg_lt_zero, hgrad_pos.not_gt, false_and,
    false_or, neg_pos, and_iff_right hgrad_pos]

end AmbientSmooth

/-! ### Specializations to regular sublevels -/

section RegularSublevel

variable {n : ℕ} {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)] [T2Space N]
  {f : N → ℝ} {a : ℝ}

/-- Along an ambient geodesic tangent to the boundary `f⁻¹(a)` of a regular sublevel
`D = {x | f x ≤ a}` at `q`, `(f ∘ γ)''(0) = |grad^N f(q)| II_q(u, u)`. -/
theorem deriv_deriv_comp_maximalGeodesic_scalarRegularSublevel
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : IsRegularValue I 𝓘(ℝ) f a)
    (hn : Module.finrank ℝ E = n + 1)
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a})
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
    deriv (deriv (f ∘ Manifold.maximalGeodesic I N ((q : {x | f x ≤ a}) : N)
      (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → {x | f x ≤ a}) q u)))) 0 =
      ‖Manifold.mgradient I f ((q : {x | f x ≤ a}) : N)‖ *
        boundarySecondFundamentalForm q u u := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  have hfx : ContMDiffAt I 𝓘(ℝ) 2 f ((q : {x | f x ≤ a}) : N) := (hf.of_le (by simp)) _
  let v : TangentSpace I ((q : {x | f x ≤ a}) : N) :=
    mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) q
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → {x | f x ≤ a}) q u)
  have hdd :=
    IsBoundaryDefiningFunctionOn.deriv_deriv_comp_isGeodesicCurveOnFrom
      (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn)
      (ρ := fun y ↦ a - f y)
      (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn) (mem_univ _)
      (contMDiffAt_const.sub hfx)
      (Manifold.isOpen_geodesicInterval.mem_nhds Manifold.zero_mem_geodesicInterval)
      (Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := N)
        ((q : {x | f x ≤ a}) : N) v)
  simp only [Function.comp_def, deriv_const_sub', deriv.fun_neg, Manifold.mgradient_const_sub,
    norm_neg, neg_mul] at hdd
  exact neg_inj.mp hdd

/-- **Strict convexity of a regular sublevel `{x | f x ≤ a}` via ambient geodesics:** `∂D` is
strictly convex at `q ∈ f⁻¹(a)` iff `(f ∘ γ)''(0) > 0` for the maximal geodesic `γ` starting at
`q` in every nonzero direction `dι u ∈ T_q(f⁻¹(a))`. -/
theorem isStrictlyConvexAt_scalarRegularSublevel_iff
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : IsRegularValue I 𝓘(ℝ) f a)
    (hn : Module.finrank ℝ E = n + 1)
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
    IsStrictlyConvexAt q ↔
      ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q, u ≠ 0 →
        0 < deriv (deriv (f ∘ Manifold.maximalGeodesic I N ((q : {x | f x ≤ a}) : N)
          (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → {x | f x ≤ a}) q u)))) 0 := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  have hfx : ContMDiffAt I 𝓘(ℝ) 2 f ((q : {x | f x ≤ a}) : N) := (hf.of_le (by simp)) _
  have hiff :=
    IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_deriv_deriv_maximalGeodesic_neg
      (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn)
      (ρ := fun y ↦ a - f y)
      (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn) (mem_univ _)
      (contMDiffAt_const.sub hfx)
  simpa only [Function.comp_def, deriv_const_sub', deriv.fun_neg, neg_lt_zero] using hiff

/-- **Tangent ambient geodesics leave a strictly convex regular sublevel.** If `∂{f ≤ a}` is
strictly convex at `q ∈ f⁻¹(a)` and `0 ≠ u ∈ T_q(f⁻¹(a))`, then for all sufficiently small nonzero
`t`, the ambient maximal geodesic leaves `{f ≤ a}`, i.e. `a < f (γ t)`. -/
theorem eventually_comp_gt_of_isStrictlyConvexAt_scalarRegularSublevel
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hreg : IsRegularValue I 𝓘(ℝ) f a)
    (hn : Module.finrank ℝ E = n + 1)
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a})
    (hq : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
      letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
      haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
      IsStrictlyConvexAt q)
    {u : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q}
    (hu : u ≠ 0) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      a < f (Manifold.maximalGeodesic I N ((q : {x | f x ≤ a}) : N)
        (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) q
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → {x | f x ≤ a}) q u)) t) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  filter_upwards [IsBoundaryDefiningFunctionOn.eventually_comp_neg_of_isStrictlyConvexAt
    (ρ := fun y ↦ a - f y) (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn)
    (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn) (mem_univ _) hq
    (contMDiffAt_const.sub ((hf.of_le (by simp)) _)) hu
    (Manifold.isOpen_geodesicInterval.mem_nhds Manifold.zero_mem_geodesicInterval)
    (Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := N) _ _)] with t ht
  exact sub_neg.mp ht

end RegularSublevel

end TauCeti

end
