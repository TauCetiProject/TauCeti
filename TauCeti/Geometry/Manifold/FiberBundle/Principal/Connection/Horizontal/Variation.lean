/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Lift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.Evolution.Variation
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Velocity

/-!
# The first variation of parallel transport in the connection

Let `P → B` be a smooth principal `G`-bundle, whose structure group is modelled on a complete space,
let `γ` be a path of the base and `p₀` a point over `γ s`. The parallel transport of `p₀` along `γ`
for a connection form `A` is the horizontal lift
`L t = TauCeti.PrincipalBundle.horizontalLift A γ s p₀ t`. This file computes its derivative in the
connection. For a one-form `α` which is tensorial of type `Ad`, that is, a tangent vector to the
affine space of connections, the velocity at `r = 0` of the transport for `A + r α` is

`-(∫ u in s..t, α (L' u))♯ (L t)`,

the value at `L t` of the fundamental vector field of minus the integral of `α` along the horizontal
lift
(`TauCeti.PrincipalBundle.IsConnectionForm.hasMFDerivAt_horizontalLift_add_smul`). More generally,
the transport for a family `A r` of connection forms, whose values on the velocity of the horizontal
lift `L` for `A r₀` are jointly `C¹` in `r` and the time, has at `r₀` the velocity
`-(∫ u in s..t, ∂_r (A r) (L' u))♯ (L t)`
(`TauCeti.PrincipalBundle.IsConnectionForm.hasMFDerivAt_horizontalLift_param`).

The horizontal lift for `A r` is `L t · g_r t`, where `g_r` is the right evolution of the curve
`u ↦ -A r (L' u)` in the Lie algebra
(`TauCeti.PrincipalBundle.IsConnectionForm.horizontalLift_op_smul_eq_op_rightEvolution_smul`). This
curve is zero at `r = r₀`, as `L` is horizontal for `A r₀`, so the velocity of `r ↦ g_r t` at `r₀`
is the integral of its derivative in `r`
(`TauCeti.hasMFDerivAt_rightEvolution_param_of_eq_zero`). For the line `A + r α`
these curves are `u ↦ -r α (L' u)`, which are `C¹` for a `C²` path although `L'` is only known to be
continuous: `α` is tensorial, so near each time `α (L') = Ad g⁻¹ (α (σ'))` for a `C²` lift `σ` of
the path and a `C¹` curve `g` in `G` with `L = σ · g`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.hasMFDerivAt_horizontalLift_param`: the first variation
  of parallel transport for a one-parameter family of connections.
* `TauCeti.PrincipalBundle.IsConnectionForm.hasMFDerivAt_horizontalLift_add_smul`: the derivative
  of parallel transport at the connection `A` in the direction `α`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §3 (horizontal lifts through the group equation).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (the holonomy of flat connections).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite Set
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

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- If a curve in the structure group has at `r₀` the value `1` and the velocity `w`, then its orbit
through `x` has the velocity `rightFundamentalVectorField _ w x`. -/
private theorem hasMFDerivAt_op_smul_of_eq_one {g : ℝ → G} {r₀ : ℝ} (hg : g r₀ = 1) {w : EG}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) IG g r₀ ((1 : ℝ →L[ℝ] ℝ).smulRight w))
    (x : ManifoldTotalSpace G P) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod IG) (fun r ↦ op (g r) • x) r₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) w x)) := by
  have horbit (k : G) (hk : k = 1) :
      (show EB × EG from mfderiv IG (IB.prod IG) (fun k : G ↦ op k • x) k w) =
        rightFundamentalVectorField (I := IG) (G := G) (IB.prod IG) w x := by
    subst hk
    exact (rightFundamentalVectorField_apply _ _).symm
  refine ((mdifferentiableAt_orbit (IB := IB) (IG := IG) (n := ∞) (by simp) x
    (g r₀)).hasMFDerivAt.comp r₀ h).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  -- Both sides are values at `1 : ℝ` of maps into the tangent space at `x`, read in its
  -- model space `EB × EG`.
  exact (congrArg (fun w : EG ↦ (show EB × EG from mfderiv IG (IB.prod IG)
      (fun k : G ↦ op k • x) (g r₀) w)) (one_smul ℝ w)).trans
    ((horbit _ hg).trans (one_smul ℝ (_ : EB × EG)).symm)

/-- A tensorial one-form `α` is `C¹` along a `C¹` curve `L` of the total space which lies over a
`C²` path, although the velocity of `L` is only continuous. Near each time `L = σ · g`, for the lift
`σ` of the path through a local section and the fibre coordinate `g` of `L`, and
`α (L') = Ad g⁻¹ (α (σ'))`, where `σ` is `C²` and `g` is `C¹`. -/
private theorem contDiff_apply_mfderiv_one_of_isAdTensorialForm
    {α : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hα : IsAdTensorialForm α)
    {L : ℝ → ManifoldTotalSpace G P} (hL : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) 1 L)
    (hπ : ContMDiff 𝓘(ℝ, ℝ) IB 2 fun u ↦ proj G P (L u)) :
    ContDiff ℝ 1 fun u ↦ α.val (L u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) L u 1] := by
  refine contDiff_iff_contDiffAt.2 fun t₀ ↦ ?_
  have : LieGroup IG 1 G := LieGroup.of_le (n := ∞) (by simp)
  have : ContMDiffFiberBundle 1 G P IB IG := ContMDiffFiberBundle.of_le (n := ∞) (by simp)
  set b₀ : B := proj G P (L t₀)
  let σ : ℝ → ManifoldTotalSpace G P := fun u ↦ preferredSection G P b₀ (proj G P (L u))
  let g : ℝ → G := fun u ↦ ManifoldTotalSpace.fiberCoord G P b₀ (L u)
  have hb : proj G P (L t₀) ∈ (trivializationAt G P b₀).baseSet :=
    mem_baseSet_trivializationAt G P b₀
  have hmem : ∀ᶠ u in 𝓝 t₀, proj G P (L u) ∈ (trivializationAt G P b₀).baseSet :=
    hπ.continuous.continuousAt.eventually_mem
      ((trivializationAt G P b₀).open_baseSet.mem_nhds hb)
  have hσ : ContMDiffAt 𝓘(ℝ, ℝ) (IB.prod IG) ((1 : ℕ∞) + 1) σ t₀ :=
    ContMDiffAt.comp t₀ (contMDiffAt_preferredSection (IB := IB) (IG := IG) b₀)
      ((hπ.of_le (by norm_num)) t₀)
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) IG 1 g t₀ :=
    ContMDiffAt.comp t₀ (ManifoldTotalSpace.contMDiffAt_fiberCoord (IB := IB) (IF := IG) hb) (hL t₀)
  have hAd : ContDiffAt ℝ 1 (fun u ↦ (show EG →L[ℝ] EG from
      Lie.adjointContinuousLinearMap (I := IG) (g u)⁻¹)) t₀ :=
    (((Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G)).of_le
      (by simp)).contMDiffAt.comp t₀ hg.inv).contDiffAt
  refine (hAd.clm_apply (α.contDiffAt_apply_mfderiv_one hσ)).congr_of_eventuallyEq ?_
  filter_upwards [hmem.eventually_nhds] with u hu
  refine hα.apply_eq_adjointContinuousLinearMap_apply (g u)
    (op_fiberCoord_smul_preferredSection hu.self_of_nhds) _ _ (Fin.forall_fin_one.2 ?_)
  -- Both velocities project to the velocity of the path, as `σ` lies over it near `u`.
  have hσu : MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IG) σ u :=
    MDifferentiableAt.comp u (((contMDiffOn_preferredSection (n := 1) b₀).contMDiffAt
      ((trivializationAt G P b₀).open_baseSet.mem_nhds hu.self_of_nhds)).mdifferentiableAt
        one_ne_zero) (hπ.mdifferentiable two_ne_zero u)
  have hev : (proj G P ∘ σ) =ᶠ[𝓝 u] (proj G P ∘ L) :=
    hu.mono fun v hv ↦ proj_preferredSection hv
  have h₁ := mfderiv_comp_apply u (ManifoldTotalSpace.mdifferentiableAt_proj (IB := IB) (IF := IG)
    (L u)) (hL.mdifferentiable one_ne_zero u) (1 : ℝ)
  have h₂ := mfderiv_comp_apply u (ManifoldTotalSpace.mdifferentiableAt_proj (IB := IB) (IF := IG)
    (σ u)) hσu (1 : ℝ)
  exact h₁.symm.trans ((congrArg (fun D : ℝ →L[ℝ] EB ↦ D 1) hev.mfderiv_eq).symm.trans h₂)

omit [PrincipalBundle G P] in
/-- If `p₀` does not lie over `γ s`, then the horizontal lifts for all forms are constant, and so
both sides of the first variation formula vanish. -/
private theorem hasMFDerivAt_horizontalLift_param_of_proj_ne
    {A : ℝ → SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {r₀ : ℝ} {c : ℝ → EG}
    (hp₀ : proj G P p₀ ≠ γ s)
    (hc : ∀ u, HasDerivAt (fun r ↦ (A r).val (horizontalLift (A r₀) γ s p₀ u)
      ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (horizontalLift (A r₀) γ s p₀) u 1]) (c u) r₀) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod IG) (fun r ↦ horizontalLift (A r) γ s p₀ t) r₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight (rightFundamentalVectorField (I := IG) (G := G)
        (IB.prod IG) (-∫ u in s..t, c u : EG) (horizontalLift (A r₀) γ s p₀ t))) := by
  have hL (r : ℝ) : horizontalLift (A r) γ s p₀ = fun _ ↦ p₀ :=
    horizontalLift_of_proj_ne (A r) γ s p₀ hp₀
  have hc₀ (u : ℝ) : c u = 0 := by
    have h := hc u
    rw [hL r₀, mfderiv_const] at h
    refine h.unique ((hasDerivAt_const r₀ (0 : EG)).congr_of_eventuallyEq (.of_forall fun r ↦ ?_))
    exact ((A r).val p₀).map_coord_zero 0 rfl
  have hξ : (-∫ u in s..t, c u : EG) = 0 := by
    simp only [hc₀, intervalIntegral.integral_zero, neg_zero]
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

/-- **The first variation of parallel transport.** Let `A r` be connection forms with `A r₀ = A₀`,
and let `L` be the horizontal lift for `A₀` of a `C²` path `γ` through `p₀` at time `s`. If
the values `A r (L' u)` are jointly `C¹` in `r` and `u`, with derivative `c u` in `r` at `r₀`, then
the parallel transport of `p₀` along `γ` from time `s` to time `t` for `A r` has at `r = r₀` the
velocity `-(∫ u in s..t, c u)♯` at `L t`, for the fundamental vector field `ξ♯` of a Lie algebra
element `ξ`. If `p₀` does not lie over `γ s`, then the lifts are constant and both sides vanish. -/
theorem hasMFDerivAt_horizontalLift_param
    {A : ℝ → SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {A₀ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {r₀ : ℝ} {c : ℝ → EG}
    (hA : ∀ r, IsConnectionForm (A r)) (hA₀ : A r₀ = A₀) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ)
    (hAL : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ (A p.1).val (horizontalLift A₀ γ s p₀ p.2)
      ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (horizontalLift A₀ γ s p₀) p.2 1])
    (hc : ∀ u, HasDerivAt (fun r ↦ (A r).val (horizontalLift A₀ γ s p₀ u)
      ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (horizontalLift A₀ γ s p₀) u 1]) (c u) r₀) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod IG) (fun r ↦ horizontalLift (A r) γ s p₀ t) r₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight (rightFundamentalVectorField (I := IG) (G := G)
        (IB.prod IG) (-∫ u in s..t, c u : EG) (horizontalLift A₀ γ s p₀ t))) := by
  subst hA₀
  by_cases hp₀ : proj G P p₀ = γ s
  case neg => exact hasMFDerivAt_horizontalLift_param_of_proj_ne hp₀ hc t
  have : ContMDiffMul IG 2 G := ContMDiffMul.of_le (n := ∞) (by norm_num)
  set σ := horizontalLift (A r₀) γ s p₀
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) 1 σ :=
    (hA r₀).contMDiff_horizontalLift (n := 1) (hγ.of_le (by norm_num))
  -- The horizontal lift for `A r` is `σ · g_r` for the right evolution `g_r` of `a r`.
  let a : ℝ → ℝ → EG := fun r u ↦ -(A r).val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1]
  have ha : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ a p.1 p.2 := hAL.neg
  have ha₀ (u : ℝ) : a r₀ u = 0 := by
    have h := apply_curveVelocity_horizontalLift_eq_zero (A r₀) γ s p₀ u
    rw [Manifold.curveVelocity_apply, ← Matrix.vec_single_eq_const] at h
    exact neg_eq_zero.2 h
  have hlift (r : ℝ) : horizontalLift (A r) γ s p₀ t =
      op (rightEvolution IG G (a r) s t) • σ t := by
    have h := (hA r).horizontalLift_op_smul_eq_op_rightEvolution_smul
      (hσ.mdifferentiable one_ne_zero)
      ((hA r₀).proj_horizontalLift hγ hp₀) (a := a r)
      (ha.comp (contDiff_const.prodMk contDiff_id)) (fun _ ↦ rfl) s 1
    rw [op_one, one_smul, show σ s = p₀ from horizontalLift_self (A r₀) γ s p₀] at h
    simpa using congrFun h t
  -- `a r₀ = 0`, so `g_r t` is `1` at `r₀`, with velocity the integral of `∂_r a = -c`.
  have h1 : rightEvolution IG G (a r₀) s t = 1 :=
    (congrArg (fun b : ℝ → EG ↦ rightEvolution IG G b s t) (funext ha₀ : a r₀ = 0)).trans
      (rightEvolution_zero s t)
  have hg := hasMFDerivAt_rightEvolution_param_of_eq_zero (I := IG) (G := G) ha ha₀
    (fun u ↦ (hc u).fun_neg) s t
  exact (hasMFDerivAt_op_smul_of_eq_one (g := fun r ↦ rightEvolution IG G (a r) s t) h1
    (hg.congr_mfderiv (congrArg (fun w : EG ↦ (1 : ℝ →L[ℝ] ℝ).smulRight w)
      intervalIntegral.integral_neg)) (σ t)).congr_of_eventuallyEq_abuse (.of_forall hlift)

/-- **The derivative of parallel transport in the connection.** Let `A` be a connection form, `α` a
one-form tensorial of type `Ad`, and `L` the horizontal lift for `A` of a `C²` path `γ` through
`p₀` at time `s`. The parallel transport of `p₀` along `γ` from time `s` to time `t` for the
connection form `A + r α` has at `r = 0` the velocity `-(∫ u in s..t, α (L' u))♯` at `L t`, for the
fundamental vector field `ξ♯` of a Lie algebra element `ξ`. -/
theorem hasMFDerivAt_horizontalLift_add_smul
    {A α : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (hα : IsAdTensorialForm α) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB 2 γ) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (IB.prod IG) (fun r : ℝ ↦ horizontalLift (A + r • α) γ s p₀ t) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (rightFundamentalVectorField (I := IG) (G := G)
        (IB.prod IG) (-∫ u in s..t, α.val (horizontalLift A γ s p₀ u)
          ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) (horizontalLift A γ s p₀) u 1] : EG)
        (horizontalLift A γ s p₀ t))) := by
  set σ := horizontalLift A γ s p₀
  have hσ : ContMDiff 𝓘(ℝ, ℝ) (IB.prod IG) 1 σ :=
    hA.contMDiff_horizontalLift (n := 1) (hγ.of_le (by norm_num))
  have hπ : ContMDiff 𝓘(ℝ, ℝ) IB 2 fun u ↦ proj G P (σ u) := by
    rcases proj_horizontalLift_or_eq_const A γ s p₀ with h | h
    · exact hγ.congr h
    · exact contMDiff_const.congr fun u ↦ congrArg (proj G P) (congrFun h u)
  have hval (r u : ℝ) : (A + r • α).val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1] =
      r • α.val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1] := by
    have h₀ : A.val (σ u) ![mfderiv 𝓘(ℝ, ℝ) (IB.prod IG) σ u 1] = 0 := by
      have h := apply_curveVelocity_horizontalLift_eq_zero A γ s p₀ u
      rwa [Manifold.curveVelocity_apply, ← Matrix.vec_single_eq_const] at h
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, add_apply,
      smul_apply, h₀, zero_add]
  refine hasMFDerivAt_horizontalLift_param (A := fun r : ℝ ↦ A + r • α)
    (fun r ↦ hA.add_isAdTensorialForm (hα.smul r)) (by rw [zero_smul, add_zero]) hγ ?_
    (fun u ↦ ?_) t
  · exact (congrArg (ContDiff ℝ 1) (funext fun p : ℝ × ℝ ↦ hval p.1 p.2)).mpr (contDiff_fst.smul
      ((contDiff_apply_mfderiv_one_of_isAdTensorialForm hα hσ hπ).comp contDiff_snd))
  · exact (((hasDerivAt_id' (0 : ℝ)).smul_const _).congr_deriv
      (one_smul ℝ _)).congr_of_eventuallyEq (.of_forall fun r ↦ hval r u)

end IsConnectionForm

end TauCeti.PrincipalBundle
