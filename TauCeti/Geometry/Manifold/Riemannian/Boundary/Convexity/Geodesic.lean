/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry

/-!
# Second-order contact of geodesics with the boundary

Let `M` be a Riemannian manifold with boundary modelled on the half-space `𝓡∂ (n + 1)` and let
`q ∈ ∂M`. Along a curve `γ` of `(M, g)` through `q = γ(t₀)` and a boundary defining function `ρ`
near `q` (more generally, along a curve in `N` through `j q` for a local Riemannian isometry
`j : M → N` when `ρ ∘ j` is a boundary defining function):

* `(ρ ∘ γ)'(t₀) = |grad^N ρ(j q)| ⟨dj(ν_in(q)), γ'(t₀)⟩`
  (`TauCeti.IsBoundaryDefiningFunctionOn.derivWithin_comp_curve_eq_of_comp`, intrinsic form
  `TauCeti.IsBoundaryDefiningFunctionOn.derivWithin_comp_curve_eq`), which vanishes when
  `γ'(t₀)` is tangent to `∂M`;
* if `γ` is a geodesic of `(M, g)`, then `(ρ ∘ γ)''(t₀) = Hess ρ(γ'(t₀), γ'(t₀))`
  (`TauCeti.IsBoundaryDefiningFunctionOn.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn`);
  if `γ'(t₀) = dj(dι u)` (`u ∈ T_q∂M`), then `(ρ ∘ γ)''(t₀) = -|grad^N ρ(j q)| II_q(u, u)`:
  (`hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn_of_tangent_of_comp`,
  intrinsic form
  `hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn_of_tangent`,
  and at `t₀ = 0`
  `TauCeti.IsBoundaryDefiningFunctionOn.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOnFrom`).

Applied to the normal coordinate `x⁰ ≥ 0` of a half-space chart around `q`, this yields the
intrinsic boundary theorems for every `(M, g)` of class `C²` with a `C¹` metric, without any
Hausdorff or countability hypotheses:

* **Tangent geodesics leave:** if `∂M` is strictly convex at `q` and `0 ≠ v ∈ T_q∂M`, no geodesic
  of `(M, g)` on `[0, ε)` starts at `q` with velocity `v`
  (`TauCeti.not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt`);
* **No interior tangency:** if `∂M` is strictly convex, every nonconstant geodesic `γ : [a, b] → M`
  has `γ(t) ∈ int M` for all `t ∈ (a, b)`
  (`TauCeti.IsStrictlyConvexBoundary.mem_interior_of_isGeodesicCurveOn_Icc`).

Further ambient geodesic contact theorems (`IsGeodesicCurveOnFrom` Taylor expansions, leaving
the regular domain, `maximalGeodesic` characterizations, and regular sublevels) are in
`TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Geodesic`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemmas 3.1.12 and 3.1.13.
-/

public section

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

/-! ### Boundary defining functions along curves and geodesics -/

namespace IsBoundaryDefiningFunctionOn

section FirstOrder

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- **First-order contact of an ambient curve with the boundary of an isometrically immersed
domain.** If `j : M → N` is a local Riemannian isometry and `ρ ∘ j` is a boundary defining function
near `q ∈ ∂M`, then any differentiable curve `γ : ℝ → N` with `γ t₀ = j q` satisfies
`(ρ ∘ γ)'(t₀) = |grad^N ρ(j q)| ⟨dj(ν_in(q)), γ'(t₀)⟩`. -/
theorem derivWithin_comp_curve_eq_of_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {j : M → N} {ρ : N → ℝ} {U : Set M}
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
  rw [hcomp.derivWithin hs]
  nth_rw 1 [← tangentSpace_cast_cast (I := J) hq.symm (Manifold.curveVelocityWithin J γ s t₀)]
  rw [mvfderiv_cast_apply hq, ← Manifold.inner_mgradient]
  nth_rw 1 [← hj.mfderiv_mgradient_comp hρ]
  rw [hρU.mgradient_eq_norm_smul_inwardUnitNormal hqU, map_smul,
    hj.norm_mvfderiv_comp_eq_norm_mgradient hρ, real_inner_smul_left]

/-- **First-order contact of a curve with the boundary.** Along a curve `γ` differentiable within
`s` at `t₀` and passing through `q = γ t₀ ∈ U ∩ ∂M`,
`(ρ ∘ γ)'(t₀) = |dρ_q| ⟨ν_in(q), γ'(t₀)⟩`. -/
theorem derivWithin_comp_curve_eq {ρ : M → ℝ} {U : Set M}
    (hρ : IsBoundaryDefiningFunctionOn n ρ U)
    {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U) {γ : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t₀)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ s t₀) (hq : γ t₀ = q) :
    derivWithin (ρ ∘ γ) s t₀ =
      ‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ *
        ⟪inwardUnitNormal q, hq ▸ Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀⟫_ℝ := by
  simpa only [id_eq, Manifold.norm_mgradient_eq_norm_mvfderiv, mfderiv_id,
    ContinuousLinearMap.id_apply] using
    hρ.derivWithin_comp_curve_eq_of_comp (j := id) (IsLocalRiemannianIsometry.id (𝓡∂ (n + 1)) M)
      hqU (hρ.mdifferentiableAt hqU) hs hγ hq

/-- All-time / open-domain version of `derivWithin_comp_curve_eq`. -/
theorem deriv_comp_curve_eq {ρ : M → ℝ} {U : Set M} (hρ : IsBoundaryDefiningFunctionOn n ρ U)
    {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U) {γ : ℝ → M} {t₀ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ t₀) (hq : γ t₀ = q) :
    deriv (ρ ∘ γ) t₀ =
      ‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ *
        ⟪inwardUnitNormal q, hq ▸ Manifold.curveVelocity (𝓡∂ (n + 1)) γ t₀⟫_ℝ := by
  simpa only [derivWithin_univ, Manifold.curveVelocityWithin_univ] using
    hρ.derivWithin_comp_curve_eq hqU uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt hq

/-- **First-order vanishing of an ambient curve tangent to the boundary.** If `j : M → N` is a
local Riemannian isometry, `ρ ∘ j` is a boundary defining function near `q ∈ ∂M`, and `γ` is a
curve of `N` differentiable within `s` at `t₀` with `γ t₀ = j q` and within-set velocity
`dj(dι u)` for `u ∈ T_q∂M`, then `derivWithin (ρ ∘ γ) s t₀ = 0`. -/
theorem derivWithin_comp_curve_eq_zero_of_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {j : M → N} {ρ : N → ℝ} {U : Set M}
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : MDifferentiableAt J 𝓘(ℝ) ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → N} {s : Set ℝ} {t₀ : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t₀)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J γ s t₀) (hq : γ t₀ = j q)
    (hv : Manifold.curveVelocityWithin J γ s t₀ =
      hq ▸ mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) :
    derivWithin (ρ ∘ γ) s t₀ = 0 := by
  rw [hρU.derivWithin_comp_curve_eq_of_comp hj hqU hρ hs hγ hq,
    hv, tangentSpace_cast_cast, hj.inner_mfderiv,
    inwardUnitNormal_def, inner_neg_left, inner_outwardUnitNormal_mfderiv_subtypeVal,
    neg_zero, mul_zero]

/-- If a curve `γ` passes through `q = γ t₀ ∈ U ∩ ∂M` with within-set velocity tangent to `∂M`,
then `(ρ ∘ γ)'(t₀) = 0`. -/
theorem derivWithin_comp_curve_eq_zero {ρ : M → ℝ} {U : Set M}
    (hρ : IsBoundaryDefiningFunctionOn n ρ U)
    {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U) {γ : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t₀)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ s t₀) (hq : γ t₀ = q)
    (hv : (hq ▸ Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀) ∈ boundaryTangentSpace q) :
    derivWithin (ρ ∘ γ) s t₀ = 0 := by
  rw [hρ.derivWithin_comp_curve_eq hqU hs hγ hq,
    inner_inwardUnitNormal_of_mem_boundaryTangentSpace hv, mul_zero]

end FirstOrder

section SecondOrder

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- Along a geodesic of `(M, g)` through a point of `U`, the first within-derivative of `ρ ∘ γ`
has within-derivative `Hess ρ(γ', γ')`. -/
theorem hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn {ρ : M → ℝ} {U : Set M}
    (hρ : IsBoundaryDefiningFunctionOn n ρ U) {γ : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s) (ht₀ : t₀ ∈ s) (hqU : γ t₀ ∈ U) :
    HasDerivWithinAt (derivWithin (ρ ∘ γ) s)
      (Manifold.hessian (𝓡∂ (n + 1)) ρ (γ t₀)
        (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀)
        (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀)) s t₀ :=
  hγ.hasDerivWithinAt_derivWithin_comp ht₀
    (((hρ.contMDiffOn _ hqU).contMDiffAt (hρ.isOpen.mem_nhds hqU)).of_le (by simp))

/-- **Second-order contact of an ambient geodesic tangent to the boundary.** If `j : M → N` is a
local Riemannian isometry, `ρ ∘ j` is a boundary defining function near `q ∈ ∂M`, and `γ` is a
geodesic of `N` on `s` passing through `γ t₀ = j q` with velocity `dj(dι u)` (`u ∈ T_q∂M`), then
`(ρ ∘ γ)''(t₀) = -|grad^N ρ(j q)| II_q(u, u)`. -/
theorem hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn_of_tangent_of_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    {j : M → N} {ρ : N → ℝ} {U : Set M}
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → N} {s : Set ℝ} {t₀ : ℝ}
    (hγ : Manifold.IsGeodesicCurveOn J γ s) (ht₀ : t₀ ∈ s) (hq : γ t₀ = j q)
    (hv : Manifold.curveVelocityWithin J γ s t₀ =
      hq ▸ mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) :
    HasDerivWithinAt (derivWithin (ρ ∘ γ) s)
      (-‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u) s t₀ := by
  have hd := hγ.hasDerivWithinAt_derivWithin_comp ht₀ (hq ▸ hρ)
  rw [hv, Manifold.hessian_cast_apply hq, ← hj.hessian_comp hρ,
    hρU.hessian_mfderiv_subtypeVal hqU u u,
    hj.norm_mvfderiv_comp_eq_norm_mgradient (hρ.mdifferentiableAt two_ne_zero)] at hd
  exact hd

/-- Along a geodesic of `(M, g)` through `q = γ t₀ ∈ U ∩ ∂M` with velocity `dι u ∈ T_q∂M`,
`(ρ ∘ γ)''(t₀) = -|dρ_q| II_q(u, u)`. -/
theorem hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn_of_tangent {ρ : M → ℝ} {U : Set M}
    (hρ : IsBoundaryDefiningFunctionOn n ρ U) {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U)
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s) (ht₀ : t₀ ∈ s) (hq : γ t₀ = q)
    (hv : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀ =
      hq ▸ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u) :
    HasDerivWithinAt (derivWithin (ρ ∘ γ) s)
      (-‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ * boundarySecondFundamentalForm q u u) s t₀ := by
  simpa only [id_eq, Manifold.norm_mgradient_eq_norm_mvfderiv] using
    hρ.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn_of_tangent_of_comp (j := id)
      (IsLocalRiemannianIsometry.id (𝓡∂ (n + 1)) M) hqU
      (((hρ.contMDiffOn _ hqU).contMDiffAt (hρ.isOpen.mem_nhds hqU)).of_le (by simp))
      hγ ht₀ hq (by simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using hv)

/-- Along a geodesic of `(M, g)` starting at `q ∈ U ∩ ∂M` with initial velocity `dι u ∈ T_q∂M`,
`(ρ ∘ γ)''(0) = -|dρ_q| II_q(u, u)`. -/
theorem hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOnFrom {ρ : M → ℝ} {U : Set M}
    (hρ : IsBoundaryDefiningFunctionOn n ρ U) {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U)
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → M} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s q
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) :
    HasDerivWithinAt (derivWithin (ρ ∘ γ) s)
      (-‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ * boundarySecondFundamentalForm q u u) s 0 :=
  hρ.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn_of_tangent hqU hγ.isGeodesicCurveOn
    hγ.zero_mem hγ.base_eq hγ.curveVelocityWithin_eq

/-- Second-derivative form of
`IsBoundaryDefiningFunctionOn.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOnFrom`. -/
theorem derivWithin_derivWithin_comp_isGeodesicCurveOnFrom {ρ : M → ℝ} {U : Set M}
    (hρ : IsBoundaryDefiningFunctionOn n ρ U) {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U)
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → M} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s q
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) :
    derivWithin (derivWithin (ρ ∘ γ) s) s 0 =
      -‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ * boundarySecondFundamentalForm q u u :=
  (hρ.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOnFrom hqU hγ).derivWithin
    (hγ.isGeodesicCurveOn.uniqueDiffOn 0 hγ.zero_mem)

end SecondOrder

end IsBoundaryDefiningFunctionOn

/-! ### Tangent geodesics leave and no interior tangency in `M` -/

section Intrinsic

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- The derivative of the normal coordinate of the preferred half-space chart at `q ∈ ∂M`
vanishes on every vector tangent to `∂M`. -/
private theorem mvfderiv_chartAt_normal_eq_zero {q : (𝓡∂ (n + 1)).boundary M}
    (v : boundaryTangentSpace q) :
    mvfderiv (𝓡∂ (n + 1))
      (fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) (q : M)
      (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) = 0 := by
  have hqU : (q : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (q : M)).source :=
    mem_chart_source _ _
  have hneg := mvfderiv_neg_chartAt_normal_apply hqU (v : TangentSpace (𝓡∂ (n + 1)) (q : M))
  have hmem := (mem_boundaryTangentSpace_iff_tangentCoordChange
    (by rwa [extChartAt_source]) _).mp v.property
  rw [hmem, neg_zero] at hneg
  have hm := congrArg (fun L ↦ L (v : TangentSpace (𝓡∂ (n + 1)) (q : M)))
    (mvfderiv_neg (I := 𝓡∂ (n + 1))
      (g := fun z ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) z).val 0) (x := (q : M)))
  simpa only [neg_apply, neg_eq_zero] using hm.symm.trans hneg

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- First-order vanishing of the normal chart coordinate along a curve tangent to `∂M`. -/
private theorem derivWithin_normal_chartAt_eq_zero {q : (𝓡∂ (n + 1)).boundary M}
    {v : boundaryTangentSpace q} {γ : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t₀)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ s t₀) (hγ0 : γ t₀ = q)
    (hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀ =
      hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M)))
    (hcd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ)
      (fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) (γ t₀)) :
    derivWithin ((fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) ∘ γ) s t₀ =
      0 := by
  have hcomp := Manifold.hasDerivWithinAt_comp_curve hcd
    (Manifold.hasMFDerivWithinAt_curveVelocityWithin hγ)
  rw [hcomp.derivWithin hs, hv0, mvfderiv_cast_apply hγ0, mvfderiv_chartAt_normal_eq_zero]

/-- Negativity of the Hessian of the normal chart coordinate at a strictly convex boundary point in
a nonzero tangent direction. -/
private theorem hessian_normal_chartAt_lt_zero {q : (𝓡∂ (n + 1)).boundary M}
    (hq : IsStrictlyConvexAt q) {v : boundaryTangentSpace q} (hv : v ≠ 0) {γ : ℝ → M} {s : Set ℝ}
    {t₀ : ℝ} (hγ0 : γ t₀ = q)
    (hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀ =
      hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M))) :
    Manifold.hessian (𝓡∂ (n + 1))
      (fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) (γ t₀)
      (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀)
      (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀) < 0 := by
  let f : M → ℝ := fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0
  let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q := (boundaryTangentEquiv q).symm v
  have hu : u ≠ 0 := (boundaryTangentEquiv q).symm.map_ne_zero_iff.mpr hv
  have huv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u =
      (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
    rw [← coe_boundaryTangentEquiv_apply]
    exact congrArg Subtype.val ((boundaryTangentEquiv q).apply_symm_apply v)
  have hqU : (q : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (q : M)).source :=
    mem_chart_source _ _
  have hhess_neg : Manifold.hessian (𝓡∂ (n + 1)) f q
      (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) =
      -Manifold.hessian (𝓡∂ (n + 1))
        (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u) := by
    have hsub := Manifold.hessian_const_sub (I := 𝓡∂ (n + 1)) 0
      (contMDiffAt_neg_chartAt_normal hqU) (v : TangentSpace (𝓡∂ (n + 1)) (q : M))
      (v : TangentSpace (𝓡∂ (n + 1)) (q : M))
    rw [huv]
    simpa only [f, zero_sub, neg_neg] using hsub
  rw [hv0, Manifold.hessian_cast_apply hγ0, hhess_neg, neg_lt_zero]
  have hII := boundarySecondFundamentalForm_apply q u u
  have hII_pos : 0 < boundarySecondFundamentalForm q u u := (isStrictlyConvexAt_iff.1 hq) u hu
  have hgrad_pos : 0 < ‖Manifold.mgradient (𝓡∂ (n + 1))
      (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) q‖ :=
    norm_pos_iff.mpr (mgradient_neg_chartAt_normal_ne_zero q.property hqU)
  rw [hII] at hII_pos
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hgrad_pos)).mp hII_pos

omit [IsManifold (𝓡∂ (n + 1)) 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- A curve with empty parameter set has zero velocity, contradicting nonzero boundary speed. -/
private theorem false_of_curveVelocityWithin_empty {q : (𝓡∂ (n + 1)).boundary M}
    {v : boundaryTangentSpace q} (hv : v ≠ 0) {γ : ℝ → M} {t₀ : ℝ} (hγ0 : γ t₀ = q)
    (hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ ∅ t₀ =
      hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M))) : False := by
  rw [Manifold.curveVelocityWithin_empty] at hv0
  exact hv (Subtype.ext ((tangentSpace_cast_eq_zero_iff hγ0 _).mp hv0.symm))

/-- Normal-coordinate contradiction when a geodesic on `[t₀, t₀ + ε)` with `ε > 0` already maps
into the chart domain around `q`. -/
private theorem false_of_isGeodesicCurveOn_Ico_of_mapsTo_chart {q : (𝓡∂ (n + 1)).boundary M}
    (hq : IsStrictlyConvexAt q) {v : boundaryTangentSpace q} (hv : v ≠ 0) {t₀ ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → M} (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε)))
    (hmaps : MapsTo γ (Ico t₀ (t₀ + ε)) (chartAt (EuclideanHalfSpace (n + 1)) (q : M)).source)
    (hγ0 : γ t₀ = q)
    (hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε)) t₀ =
      hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M))) :
    False := by
  have ht₀ : t₀ ∈ Ico t₀ (t₀ + ε) := left_mem_Ico.mpr (lt_add_of_pos_right t₀ hε)
  let f : M → ℝ := fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0
  have hf_at : ∀ y ∈ (chartAt (EuclideanHalfSpace (n + 1)) (q : M)).source,
      ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 f y := fun y hy ↦
    contMDiffAt_normal (IsManifold.chart_mem_maximalAtlas (q : M)) hy
  have hf0 : f (γ t₀) = 0 := by
    rw [hγ0]
    exact (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ _)).1
      q.property
  have hgdiff : ∀ᶠ t in 𝓝[≥] t₀, DifferentiableWithinAt ℝ (f ∘ γ) (Ico t₀ (t₀ + ε)) t := by
    filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right t₀ hε)] with t ht
    exact ((hf_at (γ t) (hmaps ht)).mdifferentiableAt two_ne_zero
      |>.comp_mdifferentiableWithinAt t (hγ.mdifferentiableOn t ht)).differentiableWithinAt
  have hg'0 : derivWithin (f ∘ γ) (Ico t₀ (t₀ + ε)) t₀ = 0 :=
    derivWithin_normal_chartAt_eq_zero
      (uniqueDiffOn_Ico (a := t₀) (t₀ + ε) t₀ ht₀) (hγ.mdifferentiableOn t₀ ht₀) hγ0 hv0
      ((hf_at (γ t₀) (hmaps ht₀)).mdifferentiableAt two_ne_zero)
  have hg'' : HasDerivWithinAt (derivWithin (f ∘ γ) (Ico t₀ (t₀ + ε)))
      (Manifold.hessian (𝓡∂ (n + 1)) f (γ t₀)
        (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε)) t₀)
        (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε)) t₀))
      (Ico t₀ (t₀ + ε)) t₀ :=
    hγ.hasDerivWithinAt_derivWithin_comp ht₀ (hf_at (γ t₀) (hmaps ht₀))
  obtain ⟨t, ht⟩ :=
    (eventually_nhdsGT_gt_of_derivWithin_derivWithin_neg
      (Ico_mem_nhdsGE (lt_add_of_pos_right t₀ hε)) hgdiff hg'0 hg''
      (hessian_normal_chartAt_lt_zero hq hv hγ0 hv0)).exists
  have hnonneg : 0 ≤ f (γ t) := (chartAt (EuclideanHalfSpace (n + 1)) (q : M) (γ t)).property
  exact hnonneg.not_gt (hf0 ▸ ht)

/-- Core normal-coordinate obstruction: no geodesic of `(M, g)` on `[t₀, t₀ + ε)` passes through
a strictly convex boundary point `q` at `t₀` with nonzero tangent velocity `v`. Holds without
`T2Space` or `SecondCountableTopology`. -/
theorem false_of_isGeodesicCurveOn_Ico_of_isStrictlyConvexAt {q : (𝓡∂ (n + 1)).boundary M}
    (hq : IsStrictlyConvexAt q) {v : boundaryTangentSpace q} (hv : v ≠ 0) {t₀ ε : ℝ}
    {γ : ℝ → M} (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε)))
    (hγ0 : γ t₀ = q)
    (hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε)) t₀ =
      hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M))) :
    False := by
  rcases le_or_gt ε 0 with hε | hε
  · have hemp : Ico t₀ (t₀ + ε) = ∅ := Ico_eq_empty_of_le (by linarith)
    exact false_of_curveVelocityWithin_empty hv hγ0 (hemp ▸ hv0)
  · let U := (chartAt (EuclideanHalfSpace (n + 1)) (q : M)).source
    have hUopen : IsOpen U := (chartAt (EuclideanHalfSpace (n + 1)) (q : M)).open_source
    have hqU : (q : M) ∈ U := mem_chart_source _ _
    have ht₀ : t₀ ∈ Ico t₀ (t₀ + ε) := left_mem_Ico.mpr (lt_add_of_pos_right t₀ hε)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hγ.continuousOn t₀ ht₀).preimage_mem_nhdsWithin (hUopen.mem_nhds (hγ0.symm ▸ hqU)))
    let ε' : ℝ := min ε r
    have hε'pos : 0 < ε' := lt_min hε hr
    have hIco_sub : Ico t₀ (t₀ + ε') ⊆ Ico t₀ (t₀ + ε) :=
      Ico_subset_Ico_right (add_le_add_right (min_le_left ε r) t₀)
    have hγ' : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε')) :=
      hγ.mono (uniqueDiffOn_Ico (a := t₀) (t₀ + ε')) hIco_sub
    have ht₀' : t₀ ∈ Ico t₀ (t₀ + ε') := left_mem_Ico.mpr (lt_add_of_pos_right t₀ hε'pos)
    have hmaps : MapsTo γ (Ico t₀ (t₀ + ε')) U := fun t ht ↦ hball ⟨Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_lt_iff_lt_add'.mpr ht.2).trans_le (min_le_right ε r), hIco_sub ht⟩
    have hv0' : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε')) t₀ =
        hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
      rw [Manifold.curveVelocityWithin_subset hIco_sub
        (uniqueDiffOn_Ico (a := t₀) (t₀ + ε') t₀ ht₀') (hγ.mdifferentiableOn t₀ ht₀)]
      exact hv0
    exact false_of_isGeodesicCurveOn_Ico_of_mapsTo_chart hq hv hε'pos hγ' hmaps hγ0 hv0'

/-- **Tangent geodesics leave a strictly convex boundary.** If `∂M` is strictly convex at `q`, no
geodesic of `(M, g)` on `[0, ε)` starts at `q` with a nonzero velocity tangent to `∂M`. Holds
without Hausdorff or countability hypotheses. -/
theorem not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt {q : (𝓡∂ (n + 1)).boundary M}
    (hq : IsStrictlyConvexAt q) {v : boundaryTangentSpace q} (hv : v ≠ 0) {ε : ℝ} :
    ¬ ∃ γ : ℝ → M,
      Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ (Ico 0 ε) q
        (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
  rintro ⟨γ, hγ⟩
  exact false_of_isGeodesicCurveOn_Ico_of_isStrictlyConvexAt hq hv
    (by simpa only [zero_add] using hγ.isGeodesicCurveOn) hγ.base_eq
    (by simpa only [zero_add] using hγ.curveVelocityWithin_eq)

/-- Backward-in-time version of `not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt`: no
geodesic of `(M, g)` on `(-ε, 0]` ends at `q` with a nonzero velocity tangent to `∂M`. -/
theorem not_exists_isGeodesicCurveOn_Ioc_of_isStrictlyConvexAt {q : (𝓡∂ (n + 1)).boundary M}
    (hq : IsStrictlyConvexAt q) {v : boundaryTangentSpace q} (hv : v ≠ 0) {ε : ℝ} :
    ¬ ∃ γ : ℝ → M, Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Ioc (-ε) 0) ∧
      ∃ h0 : γ 0 = q,
        Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ioc (-ε) 0) 0 =
          h0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
  rintro ⟨γ, hγ, h0, hv0⟩
  rcases le_or_gt ε 0 with hε | hε
  · have hemp : Ioc (-ε) 0 = ∅ := Ioc_eq_empty_of_le (by linarith)
    exact false_of_curveVelocityWithin_empty hv h0 (hemp ▸ hv0)
  · have hfrom : Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ (Ioc (-ε) 0) q
        (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) :=
      ⟨hγ, right_mem_Ioc.mpr (neg_lt_zero.mpr hε),
        by rw [hv0, totalSpace_mk'_cast_tangentSpace h0]⟩
    have hmaps : MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t) (Ico 0 ε) (Ioc (-ε) 0) := fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hrev := hfrom.comp_mul_left (-1) (uniqueDiffOn_Ico (a := 0) ε) hmaps
      (left_mem_Ico.mpr hε)
    rw [neg_one_smul] at hrev
    exact not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt hq (neg_ne_zero.mpr hv) ⟨_, hrev⟩

/-- At an interior time where a geodesic meets a strictly convex boundary, its velocity must vanish
(otherwise its forward piece would leave `M`). -/
private theorem curveVelocity_eq_zero_of_mem_boundary_of_isStrictlyConvexAt
    {γ : ℝ → M} {s : Set ℝ} (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s)
    {t : ℝ} (ht : t ∈ interior s) (htb : γ t ∈ (𝓡∂ (n + 1)).boundary M)
    (hq : IsStrictlyConvexAt ⟨γ t, htb⟩) :
    Manifold.curveVelocity (𝓡∂ (n + 1)) γ t = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  have hIoo_sub : Ioo (t - ε) (t + ε) ⊆ s := fun r hr ↦
    hball (Metric.mem_ball.mpr (abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩))
  have hγ_Ioo : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Ioo (t - ε) (t + ε)) :=
    hγ.mono (uniqueDiffOn_Ioo _ _) hIoo_sub
  have ht_Ioo : t ∈ Ioo (t - ε) (t + ε) := ⟨sub_lt_self t hε, lt_add_of_pos_right t hε⟩
  have hfrom := hγ_Ioo.isGeodesicCurveOnFrom_comp_add_const ht_Ioo
  have hIco_sub : Ico 0 ε ⊆ Ioo (t - ε - t) (t + ε - t) := fun r hr ↦ by
    refine ⟨?_, ?_⟩ <;> linarith [hr.1, hr.2]
  have hfrom_Ico := hfrom.mono (uniqueDiffOn_Ico (a := 0) ε) hIco_sub (left_mem_Ico.mpr hε)
  by_contra hvne
  let q : (𝓡∂ (n + 1)).boundary M := ⟨γ t, htb⟩
  have hvmem : Manifold.curveVelocity (𝓡∂ (n + 1)) γ t ∈ boundaryTangentSpace q :=
    curveVelocity_mem_boundaryTangentSpace γ htb
  let v : boundaryTangentSpace q := ⟨Manifold.curveVelocity (𝓡∂ (n + 1)) γ t, hvmem⟩
  have hv_ne : v ≠ 0 := fun h ↦ hvne (congrArg Subtype.val h)
  exact not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt hq hv_ne ⟨_, hfrom_Ico⟩

/-- **No interior tangency (nonzero-speed form).** If `∂M` is strictly convex, a geodesic on a
preconnected parameter set `s` with nonzero velocity at some point of `s` lies in `int M` at every
point of `interior s`. Holds without Hausdorff or countability hypotheses. -/
theorem IsStrictlyConvexBoundary.mem_interior_of_curveVelocityWithin_ne_zero
    (hconv : IsStrictlyConvexBoundary n M) {γ : ℝ → M} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s) (hs : IsPreconnected s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (hv : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀ ≠ 0)
    (ht : t ∈ interior s) :
    γ t ∈ (𝓡∂ (n + 1)).interior M := by
  rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint (γ t) with hi | hb
  · exact hi
  · exfalso
    have hvel0 : Manifold.curveVelocity (𝓡∂ (n + 1)) γ t = 0 :=
      curveVelocity_eq_zero_of_mem_boundary_of_isStrictlyConvexAt hγ ht hb
        (isStrictlyConvexBoundary_iff.1 hconv ⟨γ t, hb⟩)
    have hvelw0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t = 0 := by
      rw [Manifold.curveVelocityWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)]
      exact hvel0
    have hnorm : ‖Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀‖ = 0 := by
      rw [hγ.norm_curveVelocityWithin_eq hs ht₀ (interior_subset ht), hvelw0, norm_zero]
    exact hv (norm_eq_zero.mp hnorm)

/-- **No interior tangency (preconnected form).** If `∂M` is strictly convex, a nonconstant
geodesic of `(M, g)` on a preconnected parameter set `s` lies in `int M` at every time in
`interior s`. Holds without Hausdorff or countability hypotheses. -/
theorem IsStrictlyConvexBoundary.mem_interior_of_isGeodesicCurveOn
    (hconv : IsStrictlyConvexBoundary n M) {γ : ℝ → M} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s) (hs : IsPreconnected s)
    (hnc : ∃ r₁ ∈ s, ∃ r₂ ∈ s, γ r₁ ≠ γ r₂) {t : ℝ} (ht : t ∈ interior s) :
    γ t ∈ (𝓡∂ (n + 1)).interior M := by
  rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint (γ t) with hi | hb
  · exact hi
  · exfalso
    have hvel0 : ∀ r ∈ s, Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s r = 0 := by
      intro r hr
      by_contra hne
      have hint := hconv.mem_interior_of_curveVelocityWithin_ne_zero hγ hs hr hne ht
      exact (𝓡∂ (n + 1)).disjoint_interior_boundary.notMem_of_mem_left hint hb
    have hmf0 : ∀ r ∈ interior s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ r = 0 := fun r hr ↦ by
      have hvw := hvel0 r (interior_subset hr)
      rw [Manifold.curveVelocityWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hr),
        Manifold.curveVelocity_apply] at hvw
      exact ContinuousLinearMap.ext_ring hvw
    have hconst_int : ∀ r ∈ interior s, γ r = γ t := fun r hr ↦
      (hγ.mdifferentiableOn.mono interior_subset).apply_eq_of_mfderiv_eq_zero
        isOpen_interior hs.convex.interior.isPreconnected hmf0 hr ht
    obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := hnc
    exact hne
      ((hs.convex.eq_of_forall_mem_interior_eq (H := EuclideanHalfSpace (n + 1))
          hγ.continuousOn ht hconst_int hr₁).trans
        (hs.convex.eq_of_forall_mem_interior_eq (H := EuclideanHalfSpace (n + 1))
          hγ.continuousOn ht hconst_int hr₂).symm)

/-- **No interior tangency.** If `∂M` is strictly convex, a nonconstant geodesic of `(M, g)` on
`[a, b]` lies in the interior of `M` at every time strictly between `a` and `b`. Holds without
Hausdorff or countability hypotheses. -/
theorem IsStrictlyConvexBoundary.mem_interior_of_isGeodesicCurveOn_Icc
    (hconv : IsStrictlyConvexBoundary n M) {γ : ℝ → M} {a b : ℝ}
    (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Icc a b))
    (hnc : ∃ s ∈ Icc a b, γ s ≠ γ a) {t : ℝ} (ht : t ∈ Ioo a b) :
    γ t ∈ (𝓡∂ (n + 1)).interior M := by
  obtain ⟨r, hr, hne⟩ := hnc
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.le.trans ht.2.le)
  exact hconv.mem_interior_of_isGeodesicCurveOn hγ isPreconnected_Icc ⟨r, hr, a, ha, hne⟩
    (interior_Icc (a := a) (b := b) ▸ ht)

/-- **No interior tangency for geodesics with nonzero initial velocity.** If `∂M` is strictly
convex, a geodesic of `(M, g)` on a preconnected parameter set `s` starting at `p` with nonzero
initial velocity lies in `int M` at every time in `interior s`. -/
theorem IsStrictlyConvexBoundary.mem_interior_of_isGeodesicCurveOnFrom
    (hconv : IsStrictlyConvexBoundary n M) {γ : ℝ → M} {s : Set ℝ}
    {p : M} {v : TangentSpace (𝓡∂ (n + 1)) p}
    (hγ : Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s p v)
    (hs : IsPreconnected s) (hv : v ≠ 0) {t : ℝ} (ht : t ∈ interior s) :
    γ t ∈ (𝓡∂ (n + 1)).interior M := by
  have hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s 0 ≠ 0 := fun h0 ↦
    hv ((tangentSpace_cast_eq_zero_iff hγ.base_eq v).mp (hγ.curveVelocityWithin_eq.symm.trans h0))
  exact hconv.mem_interior_of_curveVelocityWithin_ne_zero hγ.isGeodesicCurveOn hs hγ.zero_mem
    hv0 ht

end Intrinsic

end TauCeti

end
