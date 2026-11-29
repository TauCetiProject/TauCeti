/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Divergence calculus identities

This file develops pointwise identities for the divergence
`x ↦ LinearMap.trace ℝ E (fderiv ℝ f x : E →ₗ[ℝ] E)` of a differentiable vector field on a
finite-dimensional real inner product space, without any test-function or measure-theory
dependency.

## Main results

* `TauCeti.trace_fderiv_orthogonalLine_eq`: decomposes the divergence `tr (Df)` in orthogonal line
  coordinates along a unit vector `e` into the hyperplane divergence of the transverse projection
  `(ℝ ∙ e)ᗮ.orthogonalProjectionOnto ∘ f` plus the longitudinal derivative `d/ds ⟪e, f (y + s • e)⟫`
  along `e`.
-/

public section

namespace TauCeti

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
    change f x = (P (f x) : F) + ⟪e, f x⟫ • e
    rw [Submodule.coe_orthogonalProjectionOnto_apply, add_comm,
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
