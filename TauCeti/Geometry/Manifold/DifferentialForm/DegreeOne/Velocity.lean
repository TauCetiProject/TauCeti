/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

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

end SmoothForm

end TauCeti
