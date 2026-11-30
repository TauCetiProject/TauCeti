/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Geodesic contact with the boundary of a regular domain

Let `j : M → N` be a local Riemannian isometry from a Riemannian manifold with boundary `M` into
a Riemannian manifold `N`, and let `ρ : N → ℝ` be such that `ρ ∘ j` is a boundary defining
function of `M` near `q ∈ ∂M`. Along an ambient geodesic `γ` of `N` with `γ(0) = j q` and
tangent velocity `γ'(0) = dj(dι u)` (`u ∈ T_q∂M`):

* `(ρ ∘ γ)(0) = 0`, `(ρ ∘ γ)'(0) = 0`, and `(ρ ∘ γ)''(0) = -|grad^N ρ(j q)| II_q(u, u)`
  (`TauCeti.IsBoundaryDefiningFunctionOn.second_order_contact_isGeodesicCurveOnFrom`,
  `TauCeti.IsBoundaryDefiningFunctionOn.deriv_deriv_comp_isGeodesicCurveOnFrom`), with
  second-order Taylor expansions `= o(t²)` and `= O(t³)`
  (`TauCeti.IsBoundaryDefiningFunctionOn.isLittleO_comp_isGeodesicCurveOnFrom`,
  `TauCeti.IsBoundaryDefiningFunctionOn.isBigO_comp_isGeodesicCurveOnFrom`).
* **Tangent ambient geodesics leave:** if `∂M` is strictly convex at `q` and `u ≠ 0`, then
  `ρ(γ(t)) < 0` (so `γ(t) ∉ j '' U`) for `0 < |t| < δ`
  (`TauCeti.IsBoundaryDefiningFunctionOn.eventually_ne_zero_neg_of_isStrictlyConvexAt`).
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

/-! ### Taylor helper -/

/-- Evaluates the degree-`2` Taylor polynomial at `0` on `u` when `0 ∈ u` and `u` has unique
derivatives, given the values `h 0 = 0`, `deriv h 0 = 0`, and `deriv (deriv h) 0 = d''`. -/
private theorem taylorWithinEval_two_zero {h : ℝ → ℝ} {u : Set ℝ} {d'' : ℝ}
    (huniq : UniqueDiffOn ℝ u) (h0_mem : (0 : ℝ) ∈ u) (hcd : ContDiffAt ℝ 2 h 0)
    (hh0 : h 0 = 0) (hh'0 : deriv h 0 = 0) (hh''0 : deriv (deriv h) 0 = d'') (t : ℝ) :
    taylorWithinEval h 2 u 0 t = d'' / 2 * t ^ 2 := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hi0 : iteratedDerivWithin 0 h u 0 = h 0 := by simp [iteratedDerivWithin_zero]
  have hi1 : iteratedDerivWithin 1 h u 0 = deriv h 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hcd.of_le (by norm_num)) h0_mem,
      iteratedDeriv_one]
  have hi2 : iteratedDerivWithin 2 h u 0 = deriv (deriv h) 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq hcd h0_mem, iteratedDeriv_succ,
      iteratedDeriv_one]
  rw [hi0, hi1, hi2, hh0, hh'0, hh''0]
  norm_num [Nat.factorial]
  ring

/-- Computes `h 0 = 0`, `deriv h 0 = 0`, and `deriv (deriv h) 0 = d''` for `h t := f (-t)` when
`f` is `C³` on `v` (`0 ∈ metric ball r ⊆ v`) with `f 0 = 0`, `deriv f 0 = 0`, and
`HasDerivAt (deriv f) d'' 0`. -/
private theorem deriv_deriv_comp_neg_zero {f : ℝ → ℝ} {v : Set ℝ} {r d'' : ℝ}
    (hr : 0 < r) (hball : Metric.ball (0 : ℝ) r ⊆ v) (hcv : ContDiffOn ℝ 3 f v)
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 0) (hf'' : HasDerivAt (deriv f) d'' 0) :
    (fun t ↦ f (-t)) 0 = 0 ∧ deriv (fun t ↦ f (-t)) 0 = 0 ∧
      deriv (deriv (fun t ↦ f (-t))) 0 = d'' := by
  let h : ℝ → ℝ := fun t ↦ f (-t)
  have hcomp : ContDiffAt ℝ 3 f 0 :=
    hcv.contDiffAt (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hball)
  have hh0 : h 0 = 0 := by simpa [h] using hf0
  have hh'0 : deriv h 0 = 0 := by
    have hd : HasDerivAt h (deriv f (-0) * (-1)) 0 :=
      (show HasDerivAt f (deriv f (-0)) (-0) by
        simpa using (hcomp.differentiableAt (by simp)).hasDerivAt).comp 0 (hasDerivAt_neg 0)
    simp [hd.deriv, hf'0]
  have hh_deriv_ev : deriv h =ᶠ[𝓝 (0 : ℝ)] fun t ↦ -deriv f (-t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    have hneg_mem : -t ∈ v := hball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    have hdiff : DifferentiableAt ℝ f (-t) :=
      (hcv.differentiableOn (by norm_num) (-t) hneg_mem).differentiableAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
          (by simpa [Metric.mem_ball, Real.dist_eq] using ht)) hball)
    exact (hdiff.hasDerivAt.comp t (hasDerivAt_neg t)).deriv.trans (by ring)
  have h1 : HasDerivAt (fun t : ℝ ↦ deriv f (-t)) (d'' * (-1)) 0 :=
    (show HasDerivAt (deriv f) d'' (-0) by simpa using hf'').comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ ↦ -deriv f (-t)) d'' 0 := by convert h1.neg using 1; ring
  exact ⟨hh0, hh'0, (h2.congr_of_eventuallyEq hh_deriv_ev).deriv⟩

/-- Combines symmetric `Icc 0 δ` cubic Taylor remainder bounds for `f` and `t ↦ f (-t)` into a
two-sided `=O[𝓝 0] (fun t ↦ t ^ 3)` estimate. -/
private theorem isBigO_cubic_of_taylor_Icc {f : ℝ → ℝ} {c C₁ C₂ δ : ℝ} (hδ : 0 < δ)
    (htay_pos : ∀ t : ℝ, taylorWithinEval f 2 (Icc 0 δ) 0 t = c * t ^ 2)
    (htay_neg : ∀ t : ℝ, taylorWithinEval (fun s ↦ f (-s)) 2 (Icc 0 δ) 0 t = c * t ^ 2)
    (hC₁ : ∀ t ∈ Icc 0 δ, ‖f t - taylorWithinEval f 2 (Icc 0 δ) 0 t‖ ≤ C₁ * (t - 0) ^ (2 + 1))
    (hC₂ : ∀ t ∈ Icc 0 δ,
      ‖f (-t) - taylorWithinEval (fun s ↦ f (-s)) 2 (Icc 0 δ) 0 t‖ ≤ C₂ * (t - 0) ^ (2 + 1)) :
    (fun t : ℝ ↦ f t - c * t ^ 2) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ 3 := by
  refine Asymptotics.IsBigO.of_bound (max C₁ C₂) ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
  simp only [Real.norm_eq_abs, abs_pow]
  rcases le_or_gt 0 t with ht0 | ht0
  · have hbd := hC₁ t ⟨ht0, ht.2.le⟩
    rw [htay_pos, show (t - 0 : ℝ) ^ (2 + 1) = t ^ 3 by ring] at hbd
    have hmul : C₁ * t ^ 3 ≤ max C₁ C₂ * |t| ^ 3 := by
      rw [abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht0 3)
    exact hbd.trans hmul
  · have hbd := hC₂ (-t) ⟨neg_nonneg.mpr ht0.le, by linarith [ht.1]⟩
    rw [htay_neg, show (-t - 0 : ℝ) ^ (2 + 1) = (-t) ^ 3 by ring] at hbd
    have hmul : C₂ * (-t) ^ 3 ≤ max C₁ C₂ * |t| ^ 3 := by
      rw [abs_of_neg ht0]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (neg_nonneg.mpr ht0.le) 3)
    have hbd' : ‖f t - c * t ^ 2‖ ≤ C₂ * (-t) ^ 3 := by simpa only [neg_neg, neg_sq] using hbd
    exact hbd'.trans hmul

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
  rw [hcomp.derivWithin hs, ← Manifold.inner_mgradient]
  have hinner : ⟪Manifold.mgradient J ρ (γ t₀), Manifold.curveVelocityWithin J γ s t₀⟫_ℝ =
      ⟪Manifold.mgradient J ρ (j q), hq ▸ Manifold.curveVelocityWithin J γ s t₀⟫_ℝ := by
    have H : ∀ {x y : N} (hxy : x = y) (w : TangentSpace J x),
        ⟪Manifold.mgradient J ρ x, w⟫_ℝ = ⟪Manifold.mgradient J ρ y, hxy ▸ w⟫_ℝ := by
      intro x y hxy w
      subst hxy
      rfl
    exact H hq _
  have hnu := hρU.mfderiv_inwardUnitNormal_of_comp hj hqU hρ
  have hpos : ‖Manifold.mgradient J ρ (j q)‖ ≠ 0 := by
    have h0 := (hρU.norm_mvfderiv_pos hqU q.property).ne'
    rwa [hj.norm_mvfderiv_comp_eq_norm_mgradient hρ] at h0
  have hgrad : Manifold.mgradient J ρ (j q) =
      ‖Manifold.mgradient J ρ (j q)‖ • mfderiv (𝓡∂ (n + 1)) J j q (inwardUnitNormal q) := by
    rw [hnu, smul_inv_smul₀ hpos]
  rw [hinner]
  nth_rw 1 [hgrad]
  rw [real_inner_smul_left]

/-- **Second-order contact of an ambient geodesic with a tangent velocity.** If `j : M → N` is a
local Riemannian isometry, `ρ ∘ j` is a boundary defining function near `q ∈ ∂M`, and `γ` is a
geodesic of `N` on `s` passing through `j q` at `0 ∈ s` with initial velocity `dj(dι u)` for
`u ∈ T_q∂M`, then:
1. `(ρ ∘ γ) 0 = 0`;
2. `(ρ ∘ γ)'(0) = 0`;
3. `HasDerivWithinAt (derivWithin (ρ ∘ γ) s) (-|grad^N ρ(j q)| II_q(u, u)) s 0`. -/
theorem IsBoundaryDefiningFunctionOn.second_order_contact_isGeodesicCurveOnFrom
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → N} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    (ρ ∘ γ) 0 = 0 ∧
      derivWithin (ρ ∘ γ) s 0 = 0 ∧
      HasDerivWithinAt (derivWithin (ρ ∘ γ) s)
        (-‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u) s 0 := by
  have hγ0 : γ 0 = j q := hγ.base_eq
  have hmd : MDifferentiableAt J 𝓘(ℝ) ρ (j q) := hρ.mdifferentiableAt two_ne_zero
  have hvel : Manifold.curveVelocityWithin J γ s 0 =
      hγ0 ▸ mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u) := by
    apply eq_of_heq
    refine hγ.velocity_heq.trans ?_
    generalize j q = p at hγ0 ⊢
    cases hγ0
    exact HEq.rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa [hγ0] using hρU.eq_zero (q : M) hqU q.property
  · rw [hρU.derivWithin_comp_curve_of_comp hj hqU hmd
        (hγ.isGeodesicCurveOn.uniqueDiffOn 0 hγ.zero_mem)
        (hγ.isGeodesicCurveOn.mdifferentiableOn 0 hγ.zero_mem) hγ0,
      hvel]
    have H : ∀ {x y : N} (hxy : x = y) (hxy' : y = x) (w : TangentSpace J y),
        hxy ▸ (hxy' ▸ w) = w := by
      intro x y hxy hxy' w; subst hxy; rfl
    rw [H hγ0 _ _, hj.inner_mfderiv, inwardUnitNormal_def, inner_neg_left,
      inner_outwardUnitNormal_mfderiv_subtypeVal, neg_zero]
    exact mul_zero _
  · have hd := hγ.isGeodesicCurveOn.hasDerivWithinAt_derivWithin_comp hγ.zero_mem (hγ0 ▸ hρ)
    have hHess_eq : Manifold.hessian J ρ (γ 0) (Manifold.curveVelocityWithin J γ s 0)
          (Manifold.curveVelocityWithin J γ s 0) =
        Manifold.hessian J ρ (j q)
          (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))
          (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) := by
      rw [hvel]
      have H : ∀ {x y : N} (hxy : x = y) (w : TangentSpace J y),
          Manifold.hessian J ρ x (hxy ▸ w) (hxy ▸ w) = Manifold.hessian J ρ y w w := by
        intro x y hxy w; subst hxy; rfl
      exact H hγ0 _
    have hnorm : ‖Manifold.mgradient J ρ (j q)‖ ≠ 0 := by
      have h0 := (hρU.norm_mvfderiv_pos hqU q.property).ne'
      rwa [hj.norm_mvfderiv_comp_eq_norm_mgradient hmd] at h0
    have hII := hρU.boundarySecondFundamentalForm_apply_of_comp hj hqU hρ u u
    rw [hHess_eq] at hd
    rwa [show Manifold.hessian J ρ (j q)
        (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))
        (mfderiv (𝓡∂ (n + 1)) J j q (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) =
        -‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u by
      rw [hII]; field_simp] at hd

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
      (-‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u) 0 := by
  have hd := (hρU.second_order_contact_isGeodesicCurveOnFrom hj hqU hρ hγ).2.2.hasDerivAt hs
  have heq : derivWithin (ρ ∘ γ) s =ᶠ[𝓝 0] deriv (ρ ∘ γ) := by
    filter_upwards [eventually_mem_nhds_iff.mpr hs] with t ht
    exact derivWithin_of_mem_nhds ht
  exact hd.congr_of_eventuallyEq heq.symm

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

/-- **Second-order Taylor expansion (`o(t²)` form).** Under `C²` regularity of `ρ` and `γ`, an
ambient geodesic tangent to the boundary at `0` satisfies
`ρ(γ(t)) = -½ |grad^N ρ(j q)| II_q(u, u) t² + o(t²)`. -/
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
  have hcomp : ContDiffAt ℝ 2 (ρ ∘ γ) 0 := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (hγ.base_eq ▸ hρ).comp 0 (hγ.isGeodesicCurveOn.contMDiffOn.contMDiffAt hs)
  obtain ⟨v, hv, hcv⟩ := hcomp.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hv
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδ_def : δ = r / 2 := rfl
  have hIcc_sub : Icc (-δ) δ ⊆ v := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, hr, hδ_def], by linarith [ht.2, hr, hδ_def]⟩
  have hlo := taylor_isLittleO (x₀ := (0 : ℝ)) (convex_Icc (-δ) δ)
    ⟨by linarith, by linarith⟩ (hcv.mono hIcc_sub)
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ)] at hlo
  have hcontact := hρU.second_order_contact_isGeodesicCurveOnFrom hj hqU hρ hγ
  have heq : derivWithin (ρ ∘ γ) s =ᶠ[𝓝 0] deriv (ρ ∘ γ) := by
    filter_upwards [eventually_mem_nhds_iff.mpr hs] with t ht
    exact derivWithin_of_mem_nhds ht
  have htay : ∀ t : ℝ, taylorWithinEval (ρ ∘ γ) 2 (Icc (-δ) δ) 0 t =
      -‖Manifold.mgradient J ρ (j q)‖ * boundarySecondFundamentalForm q u u / 2 * t ^ 2 :=
    taylorWithinEval_two_zero (uniqueDiffOn_Icc (by linarith)) ⟨by linarith, by linarith⟩ hcomp
      hcontact.1 (heq.eq_of_nhds ▸ hcontact.2.1)
      (hρU.deriv_deriv_comp_isGeodesicCurveOnFrom hj hqU hρ hs hγ)
  simpa only [Function.comp_apply, sub_zero, htay] using hlo

/-- **Tangent ambient geodesics leave a strictly convex boundary.** If `∂M` is strictly convex
at `q` and `u ≠ 0` in `T_q∂M`, then an ambient geodesic `γ` with `γ(0) = j q` and `γ'(0) = dj(dι u)`
satisfies `ρ(γ(t)) < 0` for all nonzero `t` in some symmetric interval `(-δ, δ)`. -/
theorem IsBoundaryDefiningFunctionOn.eventually_ne_zero_neg_of_isStrictlyConvexAt
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hq : IsStrictlyConvexAt q) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} (hu : u ≠ 0) {γ : ℝ → N} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, t ≠ 0 → ρ (γ t) < 0 := by
  have hcontact := hρU.second_order_contact_isGeodesicCurveOnFrom hj hqU hρ hγ
  have heq : derivWithin (ρ ∘ γ) s =ᶠ[𝓝 0] deriv (ρ ∘ γ) := by
    filter_upwards [eventually_mem_nhds_iff.mpr hs] with t ht
    exact derivWithin_of_mem_nhds ht
  have hg'0 : deriv (ρ ∘ γ) 0 = 0 := heq.eq_of_nhds ▸ hcontact.2.1
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 (ρ ∘ γ) 0 :=
    (hγ.base_eq ▸ hρ).comp 0 (hγ.isGeodesicCurveOn.contMDiffOn.contMDiffAt hs)
  have hgrad_pos : 0 < ‖Manifold.mgradient J ρ (j q)‖ := by
    have h0 := hρU.norm_mvfderiv_pos hqU q.property
    rwa [hj.norm_mvfderiv_comp_eq_norm_mgradient (hρ.mdifferentiableAt two_ne_zero)] at h0
  have hd''_neg : deriv (deriv (ρ ∘ γ)) 0 < 0 := by
    rw [hρU.deriv_deriv_comp_isGeodesicCurveOnFrom hj hqU hρ hs hγ]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hgrad_pos) ((isStrictlyConvexAt_iff.1 hq) u hu)
  have hev := eventually_gt_of_deriv_deriv_neg hd''_neg hg'0
    (hcomp.continuousAt)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ, hδ, fun t ht hne ↦ ?_⟩
  have h0 : (ρ ∘ γ) 0 = 0 := hcontact.1
  rw [← h0]
  exact hball ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht, hne⟩

/-- Corollary of `eventually_ne_zero_neg_of_isStrictlyConvexAt`: under the same hypotheses,
`γ t ∉ j '' U` for all nonzero `t ∈ (-δ, δ)`. -/
theorem IsBoundaryDefiningFunctionOn.eventually_ne_zero_notMem_image_of_isStrictlyConvexAt
    (hρU : IsBoundaryDefiningFunctionOn n (ρ ∘ j) U)
    (hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) J j) {q : (𝓡∂ (n + 1)).boundary M}
    (hqU : (q : M) ∈ U) (hq : IsStrictlyConvexAt q) (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q))
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} (hu : u ≠ 0) {γ : ℝ → N} {s : Set ℝ}
    (hs : s ∈ 𝓝 (0 : ℝ))
    (hγ : Manifold.IsGeodesicCurveOnFrom J γ s (j q)
      (mfderiv (𝓡∂ (n + 1)) J j q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u))) :
    ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, t ≠ 0 → γ t ∉ j '' U := by
  obtain ⟨δ, hδ, hneg⟩ :=
    hρU.eventually_ne_zero_neg_of_isStrictlyConvexAt hj hqU hq hρ hu hs hγ
  refine ⟨δ, hδ, fun t ht hne ⟨m, hmU, hm⟩ ↦ ?_⟩
  exact (hρU.nonneg hmU).not_gt (by simpa [hm] using hneg t ht hne)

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
  have hγ3 : ContMDiffOn 𝓘(ℝ, ℝ) J (1 + 2 : ℕ) γ s :=
    hγ.isGeodesicCurveOn.contMDiffOn_of_le (m := 3) (k := 2) 1 le_rfl le_rfl
  have hcomp : ContDiffAt ℝ 3 (ρ ∘ γ) 0 := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (hγ.base_eq ▸ hρ).comp 0
      ((by exact_mod_cast hγ3 : ContMDiffOn 𝓘(ℝ, ℝ) J 3 γ s).contMDiffAt hs)
  obtain ⟨v, hv, hcv⟩ := hcomp.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hv
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδ_def : δ = r / 2 := rfl
  have hIcc_pos : Icc 0 δ ⊆ v := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, hr], by linarith [ht.2, hr, hδ_def]⟩
  have hIcc_neg : Icc (-δ) 0 ⊆ v := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, hr, hδ_def], by linarith [ht.2, hr]⟩
  obtain ⟨C₁, hC₁⟩ := exists_taylor_mean_remainder_bound
    (show ContDiffOn ℝ (2 + 1 : ℕ) (ρ ∘ γ) (Icc 0 δ) from (hcv.mono hIcc_pos).of_le (by norm_num))
  obtain ⟨C₂, hC₂⟩ := exists_taylor_mean_remainder_bound
    (show ContDiffOn ℝ (2 + 1 : ℕ) (fun t ↦ (ρ ∘ γ) (-t)) (Icc 0 δ) from
      hcv.comp contDiff_neg.contDiffOn fun t ht ↦ hIcc_neg ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hρ2 : ContMDiffAt J 𝓘(ℝ) 2 ρ (j q) := hρ.of_le (by norm_num)
  have hcontact := hρU.second_order_contact_isGeodesicCurveOnFrom hj hqU hρ2 hγ
  have heq : derivWithin (ρ ∘ γ) s =ᶠ[𝓝 0] deriv (ρ ∘ γ) := by
    filter_upwards [eventually_mem_nhds_iff.mpr hs] with t ht
    exact derivWithin_of_mem_nhds ht
  have hg'0 : deriv (ρ ∘ γ) 0 = 0 := heq.eq_of_nhds ▸ hcontact.2.1
  have hg''_at := hρU.hasDerivAt_deriv_comp_isGeodesicCurveOnFrom hj hqU hρ2 hs hγ
  obtain ⟨hh0, hh'0, hh''0⟩ := deriv_deriv_comp_neg_zero hr hball hcv hcontact.1 hg'0 hg''_at
  have huniq : UniqueDiffOn ℝ (Icc 0 δ) := uniqueDiffOn_Icc hδ
  have h0_mem : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  exact isBigO_cubic_of_taylor_Icc hδ
    (taylorWithinEval_two_zero huniq h0_mem (hcomp.of_le (by norm_num)) hcontact.1 hg'0
      hg''_at.deriv)
    (taylorWithinEval_two_zero huniq h0_mem
      ((show ContDiffAt ℝ 3 (ρ ∘ γ) (-0) by simpa using hcomp).comp 0 contDiffAt_id.neg |>.of_le
        (by norm_num)) hh0 hh'0 hh''0) hC₁ hC₂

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
  have hgrad_pos : 0 < ‖Manifold.mgradient J ρ (j q)‖ := by
    have h0 := hρU.norm_mvfderiv_pos hqU q.property
    rwa [hj.norm_mvfderiv_comp_eq_norm_mgradient (hρ.mdifferentiableAt two_ne_zero)] at h0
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
  let v := mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) q
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → {x | f x ≤ a}) q u)
  let γ := Manifold.maximalGeodesic I N ((q : {x | f x ≤ a}) : N) v
  have hγ := (Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := N)
    ((q : {x | f x ≤ a}) : N) v).isGeodesicCurveOn
  have hs : Manifold.geodesicInterval I N ((q : {x | f x ≤ a}) : N) v ∈ 𝓝 (0 : ℝ) :=
    Manifold.isOpen_geodesicInterval.mem_nhds Manifold.zero_mem_geodesicInterval
  have hd := (hγ.hasDerivWithinAt_derivWithin_comp Manifold.zero_mem_geodesicInterval
    (by simpa [γ] using (hf.of_le (by simp)) ((q : {x | f x ≤ a}) : N))).hasDerivAt hs
  have heq : derivWithin (f ∘ γ) (Manifold.geodesicInterval I N ((q : {x | f x ≤ a}) : N) v) =ᶠ[𝓝 0]
      deriv (f ∘ γ) := by
    filter_upwards [eventually_mem_nhds_iff.mpr hs] with t ht
    exact derivWithin_of_mem_nhds ht
  have h0γ : γ 0 = ((q : {x | f x ≤ a}) : N) :=
    Manifold.maximalGeodesic_zero (I := I) (M := N) ((q : {x | f x ≤ a}) : N) v
  have hvel : Manifold.curveVelocityWithin I γ
      (Manifold.geodesicInterval I N ((q : {x | f x ≤ a}) : N) v) 0 = v := by
    dsimp only [γ]
    rw [Manifold.curveVelocityWithin_of_mem_nhds hs,
      Manifold.curveVelocity_maximalGeodesic_zero (I := I) (M := N) ((q : {x | f x ≤ a}) : N) v]
  have hdd_hess : deriv (deriv (f ∘ γ)) 0 = Manifold.hessian I f ((q : {x | f x ≤ a}) : N) v v := by
    rw [(hd.congr_of_eventuallyEq heq.symm).deriv, hvel]
    have H : ∀ {x y : N}, x = y → Manifold.hessian I f x v v = Manifold.hessian I f y v v := by
      intro x y hxy; subst hxy; rfl
    exact H h0γ
  have hnorm : ‖Manifold.mgradient I f ((q : {x | f x ≤ a}) : N)‖ ≠ 0 := by
    have h0 := (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn).norm_mvfderiv_pos
      (mem_univ _) q.property
    change 0 < ‖mvfderiv (𝓡∂ (n + 1)) ((fun y ↦ a - f y) ∘ (Subtype.val : {x | f x ≤ a} → N))
      (q : {x | f x ≤ a})‖ at h0
    have hmd_sub : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ a - f y) ((q : {x | f x ≤ a}) : N) :=
      mdifferentiableAt_const.sub (hf.mdifferentiableAt (by simp))
    rw [(isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg
      hn).norm_mvfderiv_comp_eq_norm_mgradient hmd_sub] at h0
    simpa [Manifold.mgradient_const_sub, norm_neg] using h0.ne'
  rw [hdd_hess, boundarySecondFundamentalForm_scalarRegularSublevel_apply hf hreg hn q u u]
  dsimp [v]
  field_simp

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
  have hpos : 0 < ‖Manifold.mgradient I f ((q : {x | f x ≤ a}) : N)‖ := by
    have hρU := isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn
    have h0 := hρU.norm_mvfderiv_pos (mem_univ _) q.property
    change 0 < ‖mvfderiv (𝓡∂ (n + 1)) ((fun y ↦ a - f y) ∘ (Subtype.val : {x | f x ≤ a} → N))
      (q : {x | f x ≤ a})‖ at h0
    have hj := isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn
    have hmd_sub : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ a - f y) ((q : {x | f x ≤ a}) : N) :=
      mdifferentiableAt_const.sub (hf.mdifferentiableAt (by simp))
    rw [hj.norm_mvfderiv_comp_eq_norm_mgradient hmd_sub] at h0
    simpa [Manifold.mgradient_const_sub, norm_neg] using h0
  simp only [isStrictlyConvexAt_iff,
    deriv_deriv_comp_maximalGeodesic_scalarRegularSublevel hf hreg hn q,
    mul_pos_iff_of_pos_left hpos]

/-- **Tangent ambient geodesics leave a strictly convex regular sublevel.** If `∂{f ≤ a}` is
strictly convex at `q ∈ f⁻¹(a)` and `0 ≠ u ∈ T_q(f⁻¹(a))`, then for all nonzero `t` in a
symmetric open interval `(-δ, δ)`, the ambient maximal geodesic leaves `{f ≤ a}`, i.e.
`a < f (γ t)`. -/
theorem eventually_ne_zero_gt_of_isStrictlyConvexAt_scalarRegularSublevel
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
    ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, t ≠ 0 →
      a < f (Manifold.maximalGeodesic I N ((q : {x | f x ≤ a}) : N)
        (mfderiv (𝓡∂ (n + 1)) I (Subtype.val : {x | f x ≤ a} → N) q
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → {x | f x ≤ a}) q u)) t) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
  obtain ⟨δ, hδ, hneg⟩ := IsBoundaryDefiningFunctionOn.eventually_ne_zero_neg_of_isStrictlyConvexAt
    (ρ := fun y ↦ a - f y) (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn)
    (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn) (mem_univ _) hq
    (contMDiffAt_const.sub ((hf.of_le (by simp)) _)) hu
    (Manifold.isOpen_geodesicInterval.mem_nhds Manifold.zero_mem_geodesicInterval)
    (Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := N) _ _)
  exact ⟨δ, hδ, fun t ht hne ↦ sub_neg.mp (hneg t ht hne)⟩

end RegularSublevel

end TauCeti

end
