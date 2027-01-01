/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Period
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Lift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Lie.Evolution.Variation
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.Velocity

/-!
# The first variation of parallel transport in the connection

Let `P → B` be a smooth principal `G`-bundle, whose structure group is modelled on a complete space,
let `γ` be a path of the base and `p₀` a point over `γ s`. The parallel transport of `p₀` along `γ`
for a connection form `A` is the horizontal lift
`L t = TauCeti.PrincipalBundle.horizontalLift A γ s p₀ t`. This file computes its derivative in the
connection. For a one-form `α` which is tensorial of type `Ad`, that is, a tangent vector to the
affine space of connections, the velocity at `r = 0` of the transport for `A + r α` is

`-(∫ u in s..t, α (L' u))♯ (L t)`,

the value at `L t` of the fundamental vector field of minus the period of `α` along the horizontal
lift, `TauCeti.PrincipalBundle.horizontalPeriod A α γ s t p₀`
(`TauCeti.PrincipalBundle.IsConnectionForm.hasMFDerivAt_horizontalLift_add_smul`). More generally,
the transport for a family `A r` of connection forms, whose values on the velocity of the horizontal
lift `L` for `A r₀` are jointly `C¹` in `r` and the time at `r₀` and the times between `s` and `t`,
has at `r₀` the velocity
`-(∫ u in s..t, ∂_r (A r) (L' u))♯ (L t)`
(`TauCeti.PrincipalBundle.IsConnectionForm.hasMFDerivAt_horizontalLift_param`).

The horizontal lift for `A r` is `L t · g_r t`, where `g_r` is the right evolution of the curve
`u ↦ -A r (L' u)` in the Lie algebra
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_op_smul_eq_op_rightEvolution_smul`). This
curve is zero at `r = r₀`, as `L` is horizontal for `A r₀`, so the velocity of `r ↦ g_r t` at `r₀`
is the integral of its derivative in `r`
(`TauCeti.hasMFDerivAt_rightEvolution_param_of_eq_zero`). For fixed `r` the curve is `C¹` for a `C²`
path, although `L'` is only known to be continuous: `L` is horizontal for `A r₀`, so the curve is
`u ↦ -α (L' u)` for `α = A r - A r₀`, which is tensorial
(`TauCeti.PrincipalBundle.IsAdTensorialForm.contDiff_apply_mfderiv_one`).

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.hasMFDerivAt_horizontalLift_param`: the first variation
  of parallel transport for a one-parameter family of connections.
* `TauCeti.PrincipalBundle.IsConnectionForm.hasMFDerivAt_horizontalLift_add_smul`: the derivative
  of parallel transport at the connection `A` in the direction `α`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §3 (horizontal lifts through the group equation).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {γ : ℝ → B} {s : ℝ} {p₀ : ManifoldTotalSpace G P}

omit [PrincipalBundle G P] in
/-- If `p₀` does not lie over `γ s`, then the horizontal lifts for all forms are constant, and so
both sides of the first variation formula vanish. -/
private theorem hasMFDerivAt_horizontalLift_param_of_proj_ne
    {A : ℝ → SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {r₀ : ℝ} {c : ℝ → EG}
    (hp₀ : proj G P p₀ ≠ γ s) {t : ℝ}
    (hc : ∀ u ∈ uIcc s t, HasDerivAt (fun r ↦ (A r).val (horizontalLift (A r₀) γ s p₀ u)
      ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (horizontalLift (A r₀) γ s p₀) u 1]) (c u) r₀) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod IG) (fun r ↦ horizontalLift (A r) γ s p₀ t) r₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight (rightFundamentalVectorField (I := IG) (G := G)
        (IB.prod IG) (-∫ u in s..t, c u : EG) (horizontalLift (A r₀) γ s p₀ t))) := by
  have hL (r : ℝ) : horizontalLift (A r) γ s p₀ = fun _ ↦ p₀ :=
    horizontalLift_of_proj_ne (A r) γ s p₀ hp₀
  have hc₀ (u : ℝ) (hu : u ∈ uIcc s t) : c u = 0 := by
    have h := hc u hu
    rw [hL r₀, mfderiv_const] at h
    refine h.unique ((hasDerivAt_const r₀ (0 : EG)).congr_of_eventuallyEq (.of_forall fun r ↦ ?_))
    exact ((A r).val p₀).map_coord_zero 0 rfl
  have hξ : (-∫ u in s..t, c u : EG) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) hc₀, intervalIntegral.integral_zero,
      neg_zero]
  let x := horizontalLift (A r₀) γ s p₀ t
  -- The fundamental field of `0` vanishes, read in the model space `EB × EG`.
  have hv : (show EB × EG from rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG)
      (-∫ u in s..t, c u : EG) x) = 0 :=
    (congrArg (fun ξ : EG ↦ (show EB × EG from
      rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) ξ x)) hξ).trans
        (congrFun (rightFundamentalVectorField_zero (I := IG) (I' := IB.prod IG) (G := G)) x)
  exact ((hasMFDerivAt_const x r₀).congr_of_eventuallyEq_abuse (.of_forall fun r ↦
    (congrFun (hL r) t).trans (congrFun (hL r₀) t).symm)).congr_mfderiv
      ((congrArg (fun w : EB × EG ↦ (1 : ℝ →L[ℝ] ℝ).smulRight w) hv).trans
        (ContinuousLinearMap.smulRight_zero _)).symm

namespace IsConnectionForm

variable [CompleteSpace EG]

/-- **The first variation of parallel transport.** Let `A r` be one-forms with `A r₀ = A₀` which are
connection forms for `r` near `r₀`, and let `L` be the horizontal lift for `A₀` of a `C²` path `γ`
through `p₀` at time `s`. Suppose that the values `A r (L' u)` are jointly `C¹` in `r` and `u` at
the points `(r₀, u)` for `u` between `s` and `t`, with derivative `c u` in `r` there. Then the
parallel transport of `p₀` along `γ` from time `s` to time `t` for `A r` has at `r = r₀` the
velocity `-(∫ u in s..t, c u)♯` at `L t`, for the fundamental vector field `ξ♯` of a Lie algebra
element `ξ`. If `p₀` does not lie over `γ s`, then the lifts are constant and both sides vanish.

For a tensorial one-form `α`, the values `α (L' u)` are `C¹` in `u` by
`TauCeti.PrincipalBundle.IsAdTensorialForm.contDiff_apply_mfderiv_one`. -/
theorem hasMFDerivAt_horizontalLift_param
    {A : ℝ → SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {A₀ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {r₀ t : ℝ} {c : ℝ → EG}
    (hA : ∀ᶠ r in 𝓝 r₀, IsConnectionForm (A r)) (hA₀ : A r₀ = A₀)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hAL : ∀ u ∈ uIcc s t, ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦
      (A p.1).val (horizontalLift A₀ γ s p₀ p.2)
        ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (horizontalLift A₀ γ s p₀) p.2 1]) (r₀, u))
    (hc : ∀ u ∈ uIcc s t, HasDerivAt (fun r ↦ (A r).val (horizontalLift A₀ γ s p₀ u)
      ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (horizontalLift A₀ γ s p₀) u 1]) (c u) r₀) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod IG) (fun r ↦ horizontalLift (A r) γ s p₀ t) r₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight (rightFundamentalVectorField (I := IG) (G := G)
        (IB.prod IG) (-∫ u in s..t, c u : EG) (horizontalLift A₀ γ s p₀ t))) := by
  subst hA₀
  by_cases hp₀ : proj G P p₀ = γ s
  case neg => exact hasMFDerivAt_horizontalLift_param_of_proj_ne hp₀ hc
  have : ContMDiffMul IG 2 G := ContMDiffMul.of_le (n := ∞) (by norm_num)
  have hA' := hA.self_of_nhds
  set σ := horizontalLift (A r₀) γ s p₀
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) 1 σ :=
    hA'.contMDiff_horizontalLift (n := 1) (hγ.of_le (by norm_num))
  -- The horizontal lift for `A r` is `σ · g_r` for the right evolution `g_r` of `a r`.
  let a : ℝ → ℝ → EG := fun r u ↦ -(A r).val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1]
  have hσ₀ (u : ℝ) : (A r₀).val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1] = 0 := by
    have h := apply_curveVelocity_horizontalLift_eq_zero (A r₀) γ s p₀ u
    rwa [Manifold.curveVelocity_apply, ← Matrix.vec_single_eq_const] at h
  have ha₀ (u : ℝ) : a r₀ u = 0 := neg_eq_zero.2 (hσ₀ u)
  -- As `σ` is horizontal for `A r₀`, the coefficient `a r` is given by the tensorial one-form
  -- `A r - A r₀`. So it is `C¹` for all times.
  have hproj := hA'.proj_horizontalLift hγ hp₀
  have ha {r : ℝ} (hr : IsConnectionForm (A r)) : ContDiff ℝ 1 (a r) := by
    have har : a r = fun u ↦
        -(A r - A r₀).val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1] := funext fun u ↦ by
      simp only [a, Submodule.coe_sub, Pi.sub_apply, sub_apply, hσ₀, sub_zero]
    rw [har]
    exact ((hr.isAdTensorialForm_sub hA').contDiff_apply_mfderiv_one (n := 1) le_rfl hσ
      ((hγ.congr hproj).of_le (by norm_num))).neg
  have hlift : ∀ᶠ r in 𝓝 r₀,
      horizontalLift (A r) γ s p₀ t = op (rightEvolution IG G (a r) s t) • σ t := by
    filter_upwards [hA] with r hAr
    have h := hAr.horizontalLift_op_smul_eq_op_rightEvolution_smul
      (hσ.mdifferentiable one_ne_zero) hproj (a := a r) (ha hAr) (fun _ ↦ rfl) s 1
    rw [op_one, one_smul, show σ s = p₀ from horizontalLift_self (A r₀) γ s p₀] at h
    simpa using congrFun h t
  -- `a r₀ = 0`, so `g_r t` is `1` at `r₀`, with velocity the integral of `∂_r a = -c`.
  have h₁ : rightEvolution IG G (a r₀) s t = 1 :=
    (congrArg (fun b : ℝ → EG ↦ rightEvolution IG G b s t) (funext ha₀ : a r₀ = 0)).trans
      (rightEvolution_zero s t)
  have hg := hasMFDerivAt_rightEvolution_param_of_eq_zero (I := IG) (G := G) (d := a)
    (fun u hu ↦ (hAL u hu).neg) (fun u _ ↦ ha₀ u) (fun u hu ↦ (hc u hu).fun_neg)
  rw [intervalIntegral.integral_neg] at hg
  exact (hg.op_smul_of_eq_one h₁ (mdifferentiableAt_orbit (IB := IB) (IG := IG) (n := ∞) (by simp)
    (σ t) 1)).congr_of_eventuallyEq_abuse hlift

/-- **The derivative of parallel transport in the connection.** Let `A` be a connection form, `α` a
one-form tensorial of type `Ad`, and `L` the horizontal lift for `A` of a `C²` path `γ` through
`p₀` at time `s`. The parallel transport of `p₀` along `γ` from time `s` to time `t` for the
connection form `A + r α` has at `r = 0` the velocity `-ξ♯` at `L t`, where `ξ♯` is the fundamental
vector field of the period `ξ = ∫ u in s..t, α (L' u)` of `α` along `L`
(`TauCeti.PrincipalBundle.horizontalPeriod`). -/
theorem hasMFDerivAt_horizontalLift_add_smul
    {A α : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (hα : IsAdTensorialForm α) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod IG) (fun r : ℝ ↦ horizontalLift (A + r • α) γ s p₀ t) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (rightFundamentalVectorField (I := IG) (G := G)
        (IB.prod IG) (-horizontalPeriod A α γ s t p₀) (horizontalLift A γ s p₀ t))) := by
  set σ := horizontalLift A γ s p₀
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) 1 σ :=
    hA.contMDiff_horizontalLift (n := 1) (hγ.of_le (by norm_num))
  have hπ : ContMDiff 𝓘(ℝ, ℝ) IB ((1 : ℕ∞) + 1) fun u ↦ proj G P (σ u) := by
    rcases proj_horizontalLift_or_eq_const A γ s p₀ with h | h
    · exact (hγ.congr h).of_le (by norm_num)
    · exact contMDiff_const.congr fun u ↦ congrArg (proj G P) (congrFun h u)
  have hval (r u : ℝ) : (A + r • α).val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1] =
      r • α.val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1] := by
    have h₀ : A.val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1] = 0 := by
      have h := apply_curveVelocity_horizontalLift_eq_zero A γ s p₀ u
      rwa [Manifold.curveVelocity_apply, ← Matrix.vec_single_eq_const] at h
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, add_apply,
      smul_apply, h₀, zero_add]
  have hperiod : horizontalPeriod A α γ s t p₀ =
      ∫ u in s..t, α.val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1] := by
    simp only [horizontalPeriod_def, pathIntegral_def, Manifold.curveVelocity_apply,
      ← Matrix.vec_single_eq_const]
    rfl
  rw [hperiod]
  refine hasMFDerivAt_horizontalLift_param (A := fun r : ℝ ↦ A + r • α)
    (.of_forall fun r ↦ hA.add_isAdTensorialForm (hα.smul r)) (by rw [zero_smul, add_zero]) hγ
    (fun u _ ↦ ?_) fun u _ ↦ ?_
  · have h : ContDiff ℝ 1 fun p : ℝ × ℝ ↦
        (A + p.1 • α).val (σ p.2) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ p.2 1] := by
      simp only [hval]
      exact contDiff_fst.smul
        ((hα.contDiff_apply_mfderiv_one (n := 1) le_rfl hσ hπ).comp contDiff_snd)
    exact h.contDiffAt
  · exact (((hasDerivAt_id' (0 : ℝ)).smul_const _).congr_deriv
      (one_smul ℝ _)).congr_of_eventuallyEq (.of_forall fun r ↦ hval r u)

end IsConnectionForm

end TauCeti.PrincipalBundle
