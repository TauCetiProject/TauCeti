/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Fredholm
public import TauCeti.Analysis.Calculus.Morse.Fredholm.Moduli
public import TauCeti.Analysis.ODE.TrajectoryOperator.Kernel
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Smoothness of the comparison of the two models of the transverse moduli of trajectories

Let `f` be a `C^(n+2)` function, `n ≤ ∞`, on a finite-dimensional real inner product space `E`,
with globally Lipschitz gradient, and let `γ` be a negative gradient trajectory from a
nondegenerate critical point `p` at `-∞` to a nondegenerate critical point `q` at `+∞`. Morse
homology describes the trajectories from `p` to `q` near `γ` in two ways: as the points of
`W^u(p) ∩ W^s(q)`, in the finite-dimensional flow model, and as the paths `ξ ∈ W^{1,2}(ℝ, E)` for
which `γ + ξ` is again a trajectory, in Schwarz's functional-analytic model. Evaluation at time
`0`, `Φ(ξ) = γ 0 + ξ 0`, is a homeomorphism from the second set onto the first
(`IsIntegralCurve.sobolevModuliHomeomorph`).

This file shows that `Φ` is smooth on the transverse moduli, and an immersion there. Suppose that
the linearized operator `D_γ ξ = ξ' + Hess f(γ) ξ` from `W^{1,2}(ℝ, E)` to `L²(ℝ, E)` is onto. The
implicit function theorem gives a chart `e` of the Sobolev moduli at `0`, with values in
`ℝ^(ind p - ind q)`, whose inverse is `C^(n+1)` into `W^{1,2}(ℝ, E)` with derivative an
isomorphism onto `ker D_γ`
(`IsIntegralCurve.exists_openPartialHomeomorph_setOf_isIntegralCurve_neg_gradient`). Transported
along `Φ`, it is a chart of `W^u(p) ∩ W^s(q)` at `γ 0`, in which `Φ` reads as the identity. Its
inverse, followed by the inclusion into `E`, is `γ 0` plus the evaluation at time `0` of the inverse
of `e`; evaluation is continuous and linear on `W^{1,2}(ℝ, E)`, so this is again `C^(n+1)`. Its
derivative at `0` is the evaluation at time `0` on `ker D_γ`, which is injective, with image the
space of initial values of the square-integrable solutions of the linearized equation
`v' + Hess f(γ) v = 0`, by uniqueness of solutions of linear equations
(`TauCeti.WeakDerivStep.kerTrajectoryOperatorEquiv_apply_eq_toZeroAtInfty`).

So `Φ`, read in the chart `e`, is a `C^(n+1)` immersion of an open subset of `ℝ^(ind p - ind q)`
into `E` at `0`, which is a homeomorphism onto a neighbourhood of `γ 0` in `W^u(p) ∩ W^s(q)`. When
`γ` is the orbit of `γ 0`, the image of its derivative is the intersection of the tangent spaces of
`W^u(p)` and `W^s(q)` at `γ 0`
(`TauCeti.squareIntegrableSolutions_hessianOperator_negativeGradientFlow`),
the tangent space of the submanifold `W^u(p) ∩ W^s(q)` of the flow model
(`TauCeti.IsNondegenerateCriticalPoint.exists_unstableSet_inter_stableSet_chart`).

## Main results

* `IsIntegralCurve.exists_openPartialHomeomorph_contDiffAt_sobolevModuliHomeomorph`: the chart of
  the Sobolev moduli is `C^(n+1)` into `W^{1,2}(ℝ, E)`, and transported along `Φ` it is a chart of
  `W^u(p) ∩ W^s(q)` whose inverse is a `C^(n+1)` immersion into `E` at `γ 0`, with tangent space the
  initial values of the square-integrable linearized solutions.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (the trajectory section and the comparison of its zero set with the intersection of the unstable
  and stable manifolds).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 10 (the space of trajectories as the zero set of a Fredholm section).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {γ : ℝ → E} {p q : E} {K : ℝ≥0}

namespace IsIntegralCurve

open TauCeti TauCeti.WeakDerivStep

/-- **The comparison of the two models of the trajectories is smooth on the transverse moduli.**
Let `f` be a `C^(n+2)` function, `n ≤ ∞`, on a finite-dimensional real inner product space, with
globally Lipschitz gradient, and let `γ` be a negative gradient trajectory from a nondegenerate
critical point `p` at `-∞` to a nondegenerate critical point `q` at `+∞`, along which the
linearized operator `ξ ↦ ξ' + Hess f(γ) ξ` from `W^{1,2}(ℝ, E)` to `L²(ℝ, E)` is onto. Then
there is a chart `e` at `0` of the paths `ξ ∈ W^{1,2}(ℝ, E)` for which `γ + ξ` is a trajectory,
with values in `ℝ^(ind p - ind q)`, such that

* the inverse of `e`, followed by the inclusion into `W^{1,2}(ℝ, E)`, is `C^(n+1)` at `0`;
* the transport of `e` along the evaluation homeomorphism `Φ` onto `W^u(p) ∩ W^s(q)`
  (`IsIntegralCurve.sobolevModuliHomeomorph`) is a chart of `W^u(p) ∩ W^s(q)` whose inverse,
  followed by the inclusion into `E`, is `C^(n+1)` at `0`, with injective derivative there whose
  image is the space of initial values of the square-integrable solutions of
  `v' + Hess f(γ) v = 0`.

In these two charts `Φ` is the identity. -/
theorem exists_openPartialHomeomorph_contDiffAt_sobolevModuliHomeomorph {n : ℕ∞}
    (hγ : IsIntegralCurve γ fun _ x ↦ -∇ f x) (hf : ContDiff ℝ (n + 2) f)
    (hL : LipschitzWith K (∇ f)) (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q) (hbot : Tendsto γ atBot (𝓝 p))
    (htop : Tendsto γ atTop (𝓝 q))
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ hessianOperator f (γ s))
    (hsurj : Function.Surjective (trajectoryOperator (p := 2) AL)) :
    ∃ e : OpenPartialHomeomorph
        {ξ : WeakDerivStep volume ⊤ 2
            (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) |
          IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ)) fun _ x ↦ -∇ f x}
        (Fin (morseIndex f p - morseIndex f q) → ℝ),
      ⟨0, by simpa using hγ⟩ ∈ e.source ∧ e ⟨0, by simpa using hγ⟩ = 0 ∧
      ContDiffAt ℝ (n + 1) (fun v ↦ (e.symm v).val) 0 ∧
      ContDiffAt ℝ (n + 1) (fun v ↦ (((sobolevModuliHomeomorph hγ (hf.differentiable (by simp)) hL
        hp hq hbot htop).symm.toOpenPartialHomeomorph.trans e).symm v : E)) 0 ∧
      Function.Injective (fderiv ℝ (fun v ↦ (((sobolevModuliHomeomorph hγ
        (hf.differentiable (by simp)) hL hp hq hbot htop).symm.toOpenPartialHomeomorph.trans
          e).symm v : E)) 0) ∧
      (fderiv ℝ (fun v ↦ (((sobolevModuliHomeomorph hγ
        (hf.differentiable (by simp)) hL hp hq hbot htop).symm.toOpenPartialHomeomorph.trans
          e).symm v : E)) 0).range =
        squareIntegrableSolutions fun s ↦ hessianOperator f (γ s) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  obtain ⟨e, he, he0, hsmooth, L, hderiv⟩ :=
    exists_openPartialHomeomorph_setOf_isIntegralCurve_neg_gradient hγ hf hp hq hbot htop hAL hsurj
  refine ⟨e, he, he0, hsmooth, ?_⟩
  -- Read in the transported chart, `Φ` is `γ 0` plus the evaluation at time `0` of the path.
  set ev := (ZeroAtInftyContinuousMap.evalCLM ℝ (0 : ℝ)).comp
    (toZeroAtInfty (F := E) (p := 2) ENNReal.ofNat_ne_top)
  have hψ : (fun v ↦ (((sobolevModuliHomeomorph hγ (hf.differentiable (by simp)) hL hp hq hbot
      htop).symm.toOpenPartialHomeomorph.trans e).symm v : E)) =
      fun v ↦ γ 0 + ev (e.symm v).val := by
    funext v
    simp only [OpenPartialHomeomorph.coe_trans_symm, Homeomorph.symm_toOpenPartialHomeomorph,
      Function.comp_apply, ContinuousLinearMap.comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply,
      ev]
    exact coe_sobolevModuliHomeomorph_apply hγ _ hL hp hq hbot htop _
  have hD : HasStrictFDerivAt (fun v ↦ γ 0 + ev (e.symm v).val)
      (ev ∘L ((trajectoryOperator (p := 2) AL).ker.subtypeL ∘L
        (L : (Fin (morseIndex f p - morseIndex f q) → ℝ) →L[ℝ]
          (trajectoryOperator (p := 2) AL).ker))) 0 :=
    (ev.hasStrictFDerivAt.comp 0 hderiv).const_add (γ 0)
  -- On the kernel of `D_γ`, evaluation at time `0` is the identification with the initial values
  -- of the square-integrable solutions.
  have hA : Continuous fun s ↦ hessianOperator f (γ s) :=
    (hf2.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.comp hγ.continuous
  set S := kerTrajectoryOperatorEquiv hA AL hAL
  have hev : ev ∘L (trajectoryOperator (p := 2) AL).ker.subtypeL ∘L
      (L : (Fin (morseIndex f p - morseIndex f q) → ℝ) →L[ℝ]
        (trajectoryOperator (p := 2) AL).ker) =
      (squareIntegrableSolutions fun s ↦ hessianOperator f (γ s)).subtypeL ∘L
        ((L.toLinearEquiv.trans S : (Fin (morseIndex f p - morseIndex f q) → ℝ) ≃ₗ[ℝ]
          squareIntegrableSolutions fun s ↦ hessianOperator f (γ s)).toContinuousLinearEquiv :
            (Fin (morseIndex f p - morseIndex f q) → ℝ) →L[ℝ]
              squareIntegrableSolutions fun s ↦ hessianOperator f (γ s)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ZeroAtInftyContinuousMap.evalCLM_apply, ev]
    exact (kerTrajectoryOperatorEquiv_apply_eq_toZeroAtInfty hA AL hAL (L v)).symm
  rw [hψ, hD.hasFDerivAt.fderiv, hev]
  refine ⟨contDiffAt_const.add (ev.contDiff.contDiffAt.comp 0 hsmooth), ?_, ?_⟩
  · exact Subtype.val_injective.comp (ContinuousLinearEquiv.injective _)
  · ext x
    refine ⟨?_, fun hx ↦ ⟨(L.toLinearEquiv.trans S).symm ⟨x, hx⟩, by simp⟩⟩
    rintro ⟨v, rfl⟩
    simp

end IsIntegralCurve
