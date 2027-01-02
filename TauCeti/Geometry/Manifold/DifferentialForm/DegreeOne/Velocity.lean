/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift

/-!
# One-forms along the velocity of a curve

Let `φ` be a smooth one-form on a manifold `M`, with values in a normed space `F`, and let
`σ : ℝ → M` be a curve. Evaluating `φ` on the velocity `σ' u = dσ_u 1` gives a function
`u ↦ φ (σ' u)` of the time, the coefficient of the pullback `σ^* φ = φ (σ') dt`. This file proves
that it is `C^n` where `σ` is `C^(n + 1)`: the velocity is the tangent map of `σ` along the
constant field `1` of `ℝ`, which loses one derivative, and `φ` is a smooth section of the bundle of
linear maps `T_x M →L[ℝ] F` (`TauCeti.SmoothForm.degreeOneEquiv`).

Such functions are the coefficients of time-dependent equations along curves, for instance the
local potential `A (σ')` of a connection form along a curve in the total space of a principal
bundle, which drives the equation of horizontal lifts.

## Main results

* `TauCeti.SmoothForm.contDiffAt_apply_mfderiv_one`: if `σ` is `C^(n + 1)` at `t`, then
  `u ↦ φ (σ' u)` is `C^n` at `t`.
* `TauCeti.SmoothForm.contDiff_apply_mfderiv_one`: if `σ` is `C^(n + 1)`, then `u ↦ φ (σ' u)` is
  `C^n`.
* `TauCeti.SmoothForm.contDiffOn_apply_mfderiv_param`: for a family of curves `u ↦ σ (c, u)`
  which is jointly `C^(n + 1)` on an open set, `(c, u) ↦ φ (∂ᵤ σ (c, u))` is `C^n` there.
* `TauCeti.IsSmoothForm.continuousOn_apply_curveVelocityWithin`: if `σ` is `C¹` on a set of
  parameters with unique derivatives, for instance a closed interval, then a continuous one-form is
  continuous along the velocity of `σ` within this set.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A smooth one-form along the velocity of a curve.** If a curve `σ` is `C^(n + 1)` at `t`, the
values `φ (σ' u)` of a smooth one-form `φ` on its velocity form a `C^n` function of `u` at `t`. -/
theorem contDiffAt_apply_mfderiv_one {n : ℕ∞} (φ : SmoothForm I M F 1) {σ : ℝ → M} {t : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I (n + 1) σ t) :
    ContDiffAt ℝ n (fun u ↦ φ.val (σ u) ![mfderiv 𝓘(ℝ, ℝ) I σ u 1]) t := by
  -- The velocity `u ↦ σ' u` is the tangent map of `σ` along the constant field `1` of `ℝ`.
  have hsec : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent n
      (fun u : ℝ ↦ (⟨u, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hv : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent n
      (fun u ↦ TotalSpace.mk' E (E := TangentSpace I) (σ u) (mfderiv 𝓘(ℝ, ℝ) I σ u 1)) t :=
    (hσ.contMDiffAt_tangentMap (X := (⟨t, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) le_rfl).comp t
      (hsec t)
  have hφ : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun u ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M F x) (σ u) (degreeOneEquiv φ (σ u))) t :=
    (((degreeOneEquiv φ).contMDiff (σ t)).of_le (WithTop.coe_le_coe.2 le_top)).comp t
      (hσ.of_le le_self_add)
  have h := ContMDiffAt.clm_bundle_apply (E₂ := Trivial M F) hφ hv
  rw [contMDiffAt_totalSpace_iff] at h
  simpa [contMDiffAt_iff_contDiffAt] using h.2

/-- **A smooth one-form along the velocity of a curve.** If a curve `σ` is `C^(n + 1)`, the values
`φ (σ' u)` of a smooth one-form `φ` on its velocity form a `C^n` function of `u`. -/
theorem contDiff_apply_mfderiv_one {n : ℕ∞} (φ : SmoothForm I M F 1) {σ : ℝ → M}
    (hσ : ContMDiff 𝓘(ℝ, ℝ) I (n + 1) σ) :
    ContDiff ℝ n (fun u ↦ φ.val (σ u) ![mfderiv 𝓘(ℝ, ℝ) I σ u 1]) :=
  contDiff_iff_contDiffAt.2 fun t ↦ φ.contDiffAt_apply_mfderiv_one (hσ t)

/-- **A smooth one-form along the velocities of a family of curves.** Let `σ : F' × ℝ → M` be a
family of curves `u ↦ σ (c, u)`, indexed by the points `c` of a normed space `F'`, which is jointly
`C^(n + 1)` on an open set `U`. Then the values `φ (∂ᵤ σ (c, u))` of a smooth one-form `φ` on the
velocities of the curves form a `C^n` function of `(c, u)` on `U`. -/
theorem contDiffOn_apply_mfderiv_param {n : ℕ∞} (φ : SmoothForm I M F 1)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {σ : F' × ℝ → M} {U : Set (F' × ℝ)}
    (hU : IsOpen U) (hσ : ContMDiffOn 𝓘(ℝ, F' × ℝ) I (n + 1) σ U) :
    ContDiffOn ℝ n (fun z ↦ φ.val (σ z) ![mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ σ (z.1, u)) z.2 1]) U := by
  intro z hz
  have hσz (z : F' × ℝ) (hz : z ∈ U) : ContMDiffAt 𝓘(ℝ, F' × ℝ) I (n + 1) σ z :=
    (hσ z hz).contMDiffAt (hU.mem_nhds hz)
  -- The velocity of `u ↦ σ (c, u)` is the derivative of `σ` in the direction `(0, 1)`.
  have hvel (z : F' × ℝ) (hz : z ∈ U) : mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ σ (z.1, u)) z.2 1 =
      mfderiv 𝓘(ℝ, F' × ℝ) I σ z (0, 1) := by
    have hincl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F' × ℝ) (fun u : ℝ ↦ (z.1, u)) z.2
        ((0 : ℝ →L[ℝ] F').prod (ContinuousLinearMap.id ℝ ℝ)) :=
      ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)).hasMFDerivAt
    have hd : MDifferentiableAt 𝓘(ℝ, F' × ℝ) I σ (z.1, z.2) :=
      (hσz z hz).mdifferentiableAt (by simp)
    rw [show (fun u ↦ σ (z.1, u)) = σ ∘ fun u ↦ (z.1, u) from rfl,
      (hd.hasMFDerivAt.comp z.2 hincl).mfderiv]
    -- The goal `(dσ ∘L (0, id)) 1 = dσ (0, 1)` is only type-correct after unfolding the tangent
    -- spaces to the model spaces, so `simp` with the `comp`/`prod` lemmas fails on it. It holds by
    -- unfolding `ContinuousLinearMap.comp` and `ContinuousLinearMap.prod`, and `(z.1, z.2) = z`
    -- by eta for structures.
    rfl
  -- The direction `(0, 1)` is a constant vector field on `F' × ℝ`.
  have hsec : ContMDiff 𝓘(ℝ, F' × ℝ) 𝓘(ℝ, F' × ℝ).tangent n
      (fun z : F' × ℝ ↦ (⟨z, ((0 : F'), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, F' × ℝ) (F' × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hv : ContMDiffAt 𝓘(ℝ, F' × ℝ) I.tangent n
      (fun z ↦ TotalSpace.mk' E (E := TangentSpace I) (σ z)
        (mfderiv 𝓘(ℝ, F' × ℝ) I σ z (0, 1))) z :=
    ((hσz z hz).contMDiffAt_tangentMap (X := (⟨z, (0, 1)⟩ : TangentBundle 𝓘(ℝ, F' × ℝ) _))
      le_rfl).comp z (hsec z)
  have hφ : ContMDiffAt 𝓘(ℝ, F' × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M F x) (σ z) (degreeOneEquiv φ (σ z)))
      z :=
    (((degreeOneEquiv φ).contMDiff (σ z)).of_le (WithTop.coe_le_coe.2 le_top)).comp z
      ((hσz z hz).of_le le_self_add)
  have h := ContMDiffAt.clm_bundle_apply (E₂ := Trivial M F) hφ hv
  rw [contMDiffAt_totalSpace_iff] at h
  refine ContDiffAt.contDiffWithinAt ?_
  refine (contMDiffAt_iff_contDiffAt.1 h.2).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hz] with z' hz'
  simp [hvel z' hz']

end SmoothForm

/-- **A continuous one-form along the velocity of a curve on a parameter set.** If a curve `σ` is
`C¹` on a set `s` with unique derivatives, for instance a nondegenerate closed interval, the values
of a continuous one-form `φ` on its velocity within `s` form a continuous function on `s`. -/
theorem IsSmoothForm.continuousOn_apply_curveVelocityWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 1}
    (hφ : IsSmoothForm I 0 φ) {σ : ℝ → M} {s : Set ℝ}
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ s) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn (fun t ↦ φ (σ t) ![Manifold.curveVelocityWithin I σ s t]) s := by
  -- `φ` is a continuous function on the tangent bundle, and the velocity of `σ` is continuous.
  have hform : Continuous fun w : TangentBundle I M ↦ φ w.proj ![w.snd] :=
    hφ.continuous_apply (FiberBundle.continuous_proj E _) fun j ↦ by
      fin_cases j; exact continuous_id
  exact (hform.comp_continuousOn (hσ.continuousOn_curveVelocityLiftWithin
    hs.uniqueMDiffOn)).congr fun t _ ↦ (congrArg (fun w : TangentBundle I M ↦
      φ w.proj ![w.snd]) (Manifold.curveVelocityLiftWithin_apply σ s t)).symm

end TauCeti
