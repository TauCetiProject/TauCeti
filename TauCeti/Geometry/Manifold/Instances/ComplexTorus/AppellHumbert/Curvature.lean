/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexTorus.AppellHumbert.LineBundle
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# The curvature of the line bundle of an Appell–Humbert datum

Let `D = (B, χ)` be an Appell–Humbert datum for a discrete subgroup `L` of a finite-dimensional
complex vector space `V`, with Riemann form `E (u, v) = Im (B (v, u) - B (u, v)) / 2π`
(`TauCeti.AppellHumbertData.riemannForm`). The line bundle `L(H, χ)` on `V / L`
(`TauCeti.AppellHumbertData.LineBundle`) has the Hermitian metric `exp (-Re B (z, z)) |w|²`, and
hence a Chern connection (`TauCeti.AppellHumbertData.lineBundleConnection`). Its curvature `Θ` is
the constant form

`Θ = 2πi E`,

on `V / L` with its tangent spaces identified with `V` by the projection. In the terms of
`CovariantDerivative.lineCurvatureForm`, the real two-form `f` with `Θ = i f` is `2π E`
(`TauCeti.AppellHumbertData.lineCurvatureForm_lineBundleConnection_apply`). So the form
`(i / 2π) Θ`, which represents the first Chern class, is `-E`. For the datum of a Hermitian form
`H`, complex linear in its first variable, `E` is `Im H` and the metric is `exp (-π H (z, z)) |w|²`.

## Main results

* `TauCeti.AppellHumbertData.isHermitianLine_lineBundleConnection`: the Chern connection of
  `L(H, χ)` is unitary and complex linear.
* `TauCeti.AppellHumbertData.ddbarForm_neg_re_form_apply`: `i∂∂bar (-Re B (z, z)) = 2π E`.
* `TauCeti.AppellHumbertData.lineCurvatureForm_lineBundleConnection_apply`: its curvature form is
  `2π E`.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorems 1.17–1.18 and
  Corollary 1.20.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, Chapter 2.
-/

public section

noncomputable section

open Bundle Complex Filter Module
open scoped ContDiff Manifold Real Topology TauCeti.ComplexManifold

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  (D : AppellHumbertData L)

/-- **The real `(1, 1)`-form of the invariant metric**: `i∂∂bar (-Re B (z, z)) = 2π E` on `V`, where
`-Re B (z, z)` is the logarithm of the metric `exp (-Re B (z, z))` and `E` is the Riemann form of
the datum. -/
theorem ddbarForm_neg_re_form_apply (z u v : V) :
    ddbarForm V (fun w ↦ -(D.form w w).re) z ![u, v] = 2 * π * D.riemannForm u v := by
  obtain ⟨R, hR⟩ : ∃ R : V →L[ℝ] V →L[ℝ] ℝ, ∀ a b, R a b = -(D.form a b).re :=
    ⟨-(ContinuousLinearMap.compL ℝ V ℂ ℝ reCLM).comp
      ((ContinuousLinearMap.restrictScalarsL ℂ V ℂ ℝ ℝ).comp D.form), fun _ _ ↦ rfl⟩
  have hI (a b : V) : (D.form a (I • b)).re = -(D.form a b).im := by simp
  rw [ddbarForm_modelSpace_apply, funext fun w ↦ (hR w w).symm]
  simp only [im_leviForm_apply, R.fderiv_fderiv_apply_self, add_apply,
    ContinuousLinearMap.flip_apply]
  simp only [hR, D.re_form_comm (I • _), hI, riemannForm_apply, sub_im]
  field_simp
  ring

variable [FiniteDimensional ℂ V] [DiscreteTopology L]

/-- **The Chern connection of `L(H, χ)`** for its Hermitian metric `exp (-Re B (z, z)) |w|²`. -/
def lineBundleConnection : CovariantDerivative 𝓘(ℝ, V) ℂ D.LineBundle :=
  chernConnection V ℂ D.LineBundle D.inner_I_smul_I_smul_lineBundle

/-- The connection of `L(H, χ)` is its Chern connection. -/
theorem lineBundleConnection_def : D.lineBundleConnection =
    chernConnection V ℂ D.LineBundle D.inner_I_smul_I_smul_lineBundle :=
  (rfl)

/-- The Chern connection of `L(H, χ)` is smooth. -/
instance instContMDiffCovariantDerivativeLineBundleConnection :
    D.lineBundleConnection.ContMDiffCovariantDerivative ∞ := by
  rw [lineBundleConnection_def]
  infer_instance

/-- The Chern connection of `L(H, χ)` is unitary: with multiplication by `i` it is a Hermitian
line. -/
theorem isHermitianLine_lineBundleConnection :
    D.lineBundleConnection.IsHermitianLine
      (fun x ↦ (Complex.smulIEquiv (D.LineBundle x)).toContinuousLinearMap) :=
  isHermitianLine_chernConnection _ (finrank_self ℂ)

/-- **The curvature of `L(H, χ)` is constant**: the real curvature form of its Chern connection,
for which the curvature is `Θ = i f`, is `f = 2π E`. The tangent space of `V / L` is identified with
`V` by the projection, whose derivative is the identity
(`Submodule.mfderiv_orbitRelQuotient_mk`). -/
theorem lineCurvatureForm_lineBundleConnection_apply (x : AddAction.orbitRel.Quotient L V)
    (u v : V) :
    D.lineBundleConnection.lineCurvatureForm
        (fun x ↦ (Complex.smulIEquiv (D.LineBundle x)).toContinuousLinearMap) x ![u, v] =
      2 * π * D.riemannForm u v := by
  obtain ⟨z, rfl⟩ := _root_.Quotient.mk_surjective x
  -- A section `σ` whose function on `V` is `1` near `z`: it is holomorphic near `z mod L`, and
  -- `log ‖σ‖²` is `-Re B (w, w)` near `z`.
  obtain ⟨σ, hσ⟩ := D.exists_lineBundleSectionEquiv_eventuallyEq (fun _ ↦ 1) z
  have hhol : ContMDiffAt 𝓘(ℂ, V) (𝓘(ℂ, V).prod 𝓘(ℂ, ℂ)) ω (fun x ↦ TotalSpace.mk' ℂ x (σ x))
      (_root_.Quotient.mk (AddAction.orbitRel L V) z) :=
    D.contMDiffAt_lineBundle_iff.2 (contDiffAt_const.congr_of_eventuallyEq hσ)
  have hne : σ (_root_.Quotient.mk (AddAction.orbitRel L V) z) ≠ 0 := by
    rw [Ne, ← D.lineBundleSectionEquiv_apply_eq_zero_iff, hσ.self_of_nhds]
    exact one_ne_zero
  have hlog : (fun x ↦ Real.log (‖σ x‖ ^ 2)) ∘ _root_.Quotient.mk (AddAction.orbitRel L V) =ᶠ[𝓝 z]
      fun w ↦ -(D.form w w).re := by
    filter_upwards [hσ] with w hw
    rw [Function.comp_apply, D.norm_sq_lineBundle, hw]
    simp
  have hsmooth : ContDiff ℝ 2 fun w ↦ -(D.form w w).re :=
    (reCLM.contDiff.comp (((ContinuousLinearMap.restrictScalarsL ℂ V ℂ ℝ ℝ).comp
      D.form).contDiff.clm_apply contDiff_id)).neg
  have hu : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ) 2 (fun x ↦ Real.log (‖σ x‖ ^ 2))
      (_root_.Quotient.mk (AddAction.orbitRel L V) z) := by
    rw [← (isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℝ, V)) (n := 2) z).contMDiffAt_comp_iff le_rfl]
    exact hsmooth.contDiffAt.contMDiffAt.congr_of_eventuallyEq hlog
  have h := ddbarForm_comp_apply hu
    (isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ, V)) (n := 2) z).contMDiffAt u v
  rw [ddbarForm_congr_of_eventuallyEq hlog, ddbarForm_neg_re_form_apply,
    L.mfderiv_orbitRelQuotient_mk] at h
  simp only [lineBundleConnection_def]
  rw [lineCurvatureForm_chernConnection_eq_ddbarForm _ (finrank_self ℂ)
    ((contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).1 hhol) hne]
  exact h.symm

end TauCeti.AppellHumbertData
