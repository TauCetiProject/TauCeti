/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Divergence calculus identities

This file develops pointwise identities for the divergence
`x ↦ LinearMap.trace ℝ E (fderiv ℝ f x : E →ₗ[ℝ] E)` of a differentiable vector field on a
finite-dimensional real normed or inner product space, without any test-function or measure-theory
dependency.

## Main results

* `TauCeti.trace_fderiv_smul` and `TauCeti.trace_fderiv_smul_const`: the Leibniz rule
  `div (χ φ) = χ div φ + Dχ φ` for the divergence `tr (D ·)` of a vector field multiplied by a
  scalar function.
* `TauCeti.trace_fderiv_eq_sum_fderiv_apply_single`: on `EuclideanSpace ℝ ι`, the divergence
  `tr (D f)` is the sum `∑ⱼ ∂ⱼ fⱼ` of the coordinate derivatives.
* `TauCeti.trace_fderiv_exp_neg_smul`: the weighted divergence
  `div (e^{−W} φ) = (div φ − DW φ) e^{−W}`.
* `TauCeti.trace_fderiv_smul_comp_mul`: pointwise Leibniz-and-chain-rule identity for the
  divergence of a rescaled family `z ↦ a z • A z (a z * u)`.
* `TauCeti.trace_fderiv_orthogonalLine_eq`: decomposes the divergence `tr (Df)` in orthogonal line
  coordinates along a unit vector `e` into the hyperplane divergence of the transverse projection
  `(ℝ ∙ e)ᗮ.orthogonalProjectionOnto ∘ f` plus the longitudinal derivative `d/ds ⟪e, f (y + s • e)⟫`
  along `e`.
-/

public section

namespace TauCeti

section TraceFDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Leibniz rule for the divergence**: `div (χ φ) = χ div φ + Dχ φ`, where the divergence of a
vector field is the trace of its Fréchet derivative. -/
theorem trace_fderiv_smul {χ : E → ℝ} {φ : E → E} {x : E} (hχ : DifferentiableAt ℝ χ x)
    (hφ : DifferentiableAt ℝ φ x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => χ y • φ y) x : E →ₗ[ℝ] E) =
      χ x * LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) + fderiv ℝ χ x (φ x) := by
  simp [fderiv_fun_smul hχ hφ, LinearMap.trace_smulRight]

/-- **Divergence of a scalar function times a constant vector**: `div (χ v) = Dχ v`. -/
theorem trace_fderiv_smul_const {χ : E → ℝ} {x : E} (hχ : DifferentiableAt ℝ χ x) (v : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => χ y • v) x : E →ₗ[ℝ] E) = fderiv ℝ χ x v := by
  simpa using trace_fderiv_smul hχ (differentiableAt_const v)

/-- **The divergence in Euclidean coordinates**: the trace of the derivative of a map
`f : ℝⁿ → ℝⁿ` is `∑ⱼ ∂ⱼ fⱼ`, the sum of the derivatives of its coordinates in the coordinate
directions. -/
theorem trace_fderiv_eq_sum_fderiv_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f x) :
    LinearMap.trace ℝ _ (fderiv ℝ f x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      ∑ j, fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single j 1) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : HasFDerivAt (fun y ↦ f y j) ((EuclideanSpace.proj j).comp (fderiv ℝ f x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hf.hasFDerivAt
  rw [hd.fderiv]
  simp [EuclideanSpace.inner_single_left]

/-- **The weighted divergence.** For a differentiable weight `W` and vector field `X`,
`div (e^{−W} X) = (div X − DW X) e^{−W}`, where `div = tr ∘ D`. -/
theorem trace_fderiv_exp_neg_smul {W : E → ℝ} {X : E → E} {x : E}
    (hW : DifferentiableAt ℝ W x) (hX : DifferentiableAt ℝ X x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => Real.exp (-W y) • X y) x : E →ₗ[ℝ] E) =
      (LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) - fderiv ℝ W x (X x)) *
        Real.exp (-W x) := by
  have hW' : DifferentiableAt ℝ (fun y => -W y) x := hW.neg
  rw [trace_fderiv_smul hW'.exp hX, fderiv_exp hW', fderiv_fun_neg]
  simp only [smul_apply, neg_apply, smul_eq_mul]
  ring

/-- Pointwise Leibniz-and-chain-rule identity for the divergence of a field rescaled along a
scalar function `a`: `z ↦ a z • A z (a z * u)`. -/
theorem trace_fderiv_smul_comp_mul {A : E → ℝ → E} {a : E → ℝ} {u : ℝ} {y : E}
    (hA : DifferentiableAt ℝ (Function.uncurry A) (y, a y * u))
    (ha : DifferentiableAt ℝ a y) :
    LinearMap.trace ℝ E (fderiv ℝ (fun z : E => a z • A z (a z * u)) y : E →ₗ[ℝ] E) =
      a y * LinearMap.trace ℝ E (fderiv ℝ (fun z : E => A z (a y * u)) y : E →ₗ[ℝ] E) +
        deriv (fun s : ℝ => fderiv ℝ a y (s • A y (a y * s))) u := by
  have hmul : HasFDerivAt (fun z : E => a z * u) (u • fderiv ℝ a y) y := by
    simpa only [mul_comm] using (ha.hasFDerivAt.const_mul u).congr_of_eventuallyEq
      (.of_forall fun z => mul_comm (a z) u)
  have hAd : DifferentiableAt ℝ (A y) (a y * u) :=
    hA.comp (a y * u) (differentiableAt_const y |>.prodMk differentiableAt_id)
  have hcomp_diff : DifferentiableAt ℝ (fun z : E => A z (a z * u)) y :=
    hA.fun_comp' y (differentiableAt_id.prodMk hmul.differentiableAt)
  have hcomp_eq : fderiv ℝ (fun z : E => A z (a z * u)) y =
      fderiv ℝ (fun z : E => A z (a y * u)) y +
        (u • fderiv ℝ a y).smulRight (deriv (A y) (a y * u)) := by
    ext v
    have hg := fderiv_comp_graph_apply (f := Function.uncurry A) hmul.differentiableAt hA v
    have hleft := congrArg (fun L => L v) (fderiv_slice_left hA)
    simp only [Function.uncurry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      at hg hleft
    rw [hg, ← hleft, hmul.fderiv, hAd.hasDerivAt.hasFDerivAt.fderiv]
    simp [ContinuousLinearMap.smulRight_apply]
  have hlin : HasDerivAt (fun s : ℝ => a y * s) (a y) u := by
    simpa using (hasDerivAt_id u).const_mul (a y)
  have hsm := (hasDerivAt_id u).smul (hAd.hasDerivAt.scomp u hlin)
  have hΦd : HasDerivAt (fun s : ℝ => fderiv ℝ a y (s • A y (a y * s)))
      (fderiv ℝ a y (u • (a y • deriv (A y) (a y * u)) + (1 : ℝ) • A y (a y * u))) u :=
    (fderiv ℝ a y).hasFDerivAt.comp_hasDerivAt u hsm
  rw [trace_fderiv_smul ha hcomp_diff, hcomp_eq, ContinuousLinearMap.toLinearMap_add, map_add,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight, hΦd.deriv]
  simp only [smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    map_add, map_smul, one_smul]
  ring

end TraceFDeriv

section OrthogonalLine

open scoped RealInnerProductSpace

/-- Decompose the divergence `tr (Df)` in orthogonal line coordinates along a unit vector `e` into
the hyperplane divergence of the transverse projection `(ℝ ∙ e)ᗮ.orthogonalProjectionOnto ∘ f`
plus the longitudinal derivative `d/ds ⟪e, f (y + s • e)⟫` along `e`. -/
theorem trace_fderiv_orthogonalLine_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (e : F) (he : ‖e‖ = 1)
    {f : F → F} {y : (ℝ ∙ e)ᗮ} {t : ℝ} (hf : DifferentiableAt ℝ f ((y : F) + t • e)) :
    LinearMap.trace ℝ F (fderiv ℝ f ((y : F) + t • e) : F →ₗ[ℝ] F) =
      LinearMap.trace ℝ (ℝ ∙ e)ᗮ
          (fderiv ℝ (fun z : (ℝ ∙ e)ᗮ =>
            (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (f ((z : F) + t • e))) y :
            (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ) +
        deriv (fun s : ℝ => ⟪e, f ((y : F) + s • e)⟫) t := by
  set P : F →L[ℝ] (ℝ ∙ e)ᗮ := (ℝ ∙ e)ᗮ.orthogonalProjectionOnto
  set g : F → (ℝ ∙ e)ᗮ := fun x => P (f x)
  have hdecomp : f = fun x => (ℝ ∙ e)ᗮ.subtypeL (g x) + ⟪e, f x⟫ • e := by
    funext x
    simp only [g, P, Submodule.coe_subtypeL, Submodule.subtype_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, add_comm,
      inner_smul_add_starProjection_eq ℝ he]
  set x₀ : F := (y : F) + t • e
  have hgd : DifferentiableAt ℝ g x₀ := P.differentiableAt.comp x₀ hf
  have h1d : DifferentiableAt ℝ (fun x => (ℝ ∙ e)ᗮ.subtypeL (g x)) x₀ :=
    (ℝ ∙ e)ᗮ.subtypeL.differentiableAt.comp x₀ hgd
  have hinner : DifferentiableAt ℝ (fun x => ⟪e, f x⟫) x₀ :=
    (innerSL ℝ e).differentiableAt.comp x₀ hf
  conv_lhs =>
    rw [hdecomp, fderiv_fun_add h1d (hinner.smul_const e), ContinuousLinearMap.toLinearMap_add,
      map_add, fderiv_smul_const hinner, ContinuousLinearMap.coe_smulRight,
      LinearMap.trace_smulRight]
  congr 1
  · have hf1 : fderiv ℝ (fun x => (ℝ ∙ e)ᗮ.subtypeL (g x)) x₀ =
        (ℝ ∙ e)ᗮ.subtypeL.comp (fderiv ℝ g x₀) :=
      ((ℝ ∙ e)ᗮ.subtypeL.hasFDerivAt.comp x₀ hgd.hasFDerivAt).fderiv
    have haff : HasFDerivAt (fun z : (ℝ ∙ e)ᗮ => (z : F) + t • e) (ℝ ∙ e)ᗮ.subtypeL y :=
      ((ℝ ∙ e)ᗮ.subtypeL.hasFDerivAt (x := y)).add_const (t • e)
    have hf2 : fderiv ℝ (fun z : (ℝ ∙ e)ᗮ => P (f ((z : F) + t • e))) y =
        (fderiv ℝ g x₀).comp (ℝ ∙ e)ᗮ.subtypeL :=
      (HasFDerivAt.comp (f := fun z : (ℝ ∙ e)ᗮ => (z : F) + t • e) y
        hgd.hasFDerivAt haff).fderiv
    rw [hf1, hf2, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp]
    exact LinearMap.trace_comp_comm' _ _
  · have hl : HasDerivAt (fun s : ℝ => (y : F) + s • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add (y : F)
    exact (hinner.hasFDerivAt.comp_hasDerivAt t hl).deriv.symm

end OrthogonalLine

end TauCeti
