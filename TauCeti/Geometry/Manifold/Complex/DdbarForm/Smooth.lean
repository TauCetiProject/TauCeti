/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.TwoForm.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.Complex.DdbarForm.DC
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

/-!
# The smooth form `i∂∂bar u`

Let `M` be a complex manifold and `u : M → ℝ` a smooth function. The real (1,1)-form `i∂∂bar u`
(`TauCeti.ddbarForm`) is then smooth and closed, because it is `(1/2) d dᶜ u`. This file bundles it
as a smooth two-form, and evaluates it through the Levi form `L_u` of `u`.

## Main definitions

* `TauCeti.ddbarSmoothForm`: the form `i∂∂bar u` of a smooth function, as a smooth two-form.

## Main results

* `TauCeti.ddbarSmoothForm_const`, `TauCeti.ddbarSmoothForm_add`, `TauCeti.ddbarSmoothForm_neg`,
  `TauCeti.ddbarSmoothForm_smul`: `i∂∂bar c = 0` and `i∂∂bar` is real linear on smooth functions.
* `TauCeti.isClosed_ddbarSmoothForm`: `i∂∂bar u` is closed.
* `TauCeti.contDiffAt_ddbarForm` and `TauCeti.extDeriv_ddbarForm_eq_zero`: for a function `u` that
  is smooth on an open subset of a complex vector space, `i∂∂bar u` is smooth and closed there.
* `TauCeti.eval₂_ddbarSmoothForm`, `TauCeti.eval₂_ddbarSmoothForm_ofComplexManifold`:
  `(i∂∂bar u)(v, w) = 2·Im L_u(v, w)` and `(i∂∂bar u)(v, i w) = 2·Re L_u(v, w)`.
-/

public section

open Complex
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {u : M → ℝ}

/-- The smooth real two-form `Re ((1/2) d dᶜ u)`. -/
private def ddbarAux (u : M → ℝ) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    SmoothTwoForm 𝓘(ℝ, E) M :=
  mextDerivₗ 𝓘(ℝ, E) 1 (SmoothForm.mapCoeff ((2 : ℝ)⁻¹ • reCLM) ((ofComplexManifold E M).dC
    (SmoothForm.ofFunction (ContMDiffMap.ofReal ⟨u, hu⟩))))

private theorem ddbarAux_val (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    (ddbarAux u hu).val = ddbarForm E u := by
  funext x
  refine _root_.ContinuousAlternatingMap.ext fun v ↦ ?_
  have h := congrArg re (ddbarForm_apply_eq_inv_two_smul_mextDerivₗ_dC_apply
    (SmoothForm.ofFunction (ContMDiffMap.ofReal ⟨u, hu⟩))
    (u := u) (fun y ↦ by
      rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
      exact ContMDiffMap.ofReal_apply ⟨u, hu⟩ y)
    x (v 0) (v 1))
  have hv : ![v 0, v 1] = v := FinVec.etaExpand_eq v
  rw [ofReal_re, hv] at h
  rw [ddbarAux, SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.mapCoeff_val_apply, h]
  simp

/-- The real (1,1)-form **`i∂∂bar u`** of a smooth real function `u` on a complex manifold, as a
smooth two-form. Its underlying rough form is `TauCeti.ddbarForm E u`. -/
def ddbarSmoothForm (u : M → ℝ) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) : SmoothTwoForm 𝓘(ℝ, E) M :=
  ⟨ddbarForm E u, ddbarAux_val hu ▸ (ddbarAux u hu).property⟩

variable (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u)

/-- The rough form underlying `ddbarSmoothForm u` is `ddbarForm E u`. -/
@[simp]
theorem val_ddbarSmoothForm : (ddbarSmoothForm u hu).val = ddbarForm E u :=
  (rfl)

/-- The form `i∂∂bar u` depends only on the function `u`. -/
theorem ddbarSmoothForm_congr {w : M → ℝ} (h : u = w) :
    ddbarSmoothForm u hu = ddbarSmoothForm w (h ▸ hu) :=
  Subtype.ext <| by rw [val_ddbarSmoothForm, val_ddbarSmoothForm, h]

/-- `i∂∂bar c = 0` for every constant `c`. -/
@[simp]
theorem ddbarSmoothForm_const (c : ℝ) :
    ddbarSmoothForm (E := E) (fun _ : M ↦ c) contMDiff_const = 0 :=
  Subtype.ext (ddbarForm_const c)

/-- `i∂∂bar (u + w) = i∂∂bar u + i∂∂bar w`. -/
@[simp]
theorem ddbarSmoothForm_add {w : M → ℝ} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w) :
    ddbarSmoothForm (u + w) (hu.add hw) = ddbarSmoothForm u hu + ddbarSmoothForm w hw :=
  Subtype.ext <| funext fun x ↦
    ddbarForm_add ((hu x).of_le (by simp)) ((hw x).of_le (by simp))

/-- `i∂∂bar (-u) = -i∂∂bar u`. -/
@[simp]
theorem ddbarSmoothForm_neg : ddbarSmoothForm (-u) hu.neg = -ddbarSmoothForm u hu :=
  Subtype.ext (ddbarForm_neg u)

/-- `i∂∂bar (a • u) = a • i∂∂bar u` for a real constant `a`. -/
@[simp]
theorem ddbarSmoothForm_smul (a : ℝ) :
    ddbarSmoothForm (a • u) ((contDiff_const_smul a).comp_contMDiff hu) =
      a • ddbarSmoothForm u hu :=
  Subtype.ext (ddbarForm_smul a u)

/-- **`i∂∂bar u` is closed**: it is `(1/2) d dᶜ u`. -/
theorem isClosed_ddbarSmoothForm : (ddbarSmoothForm u hu).IsClosed := by
  have h : ddbarSmoothForm u hu = ddbarAux u hu := Subtype.ext (ddbarAux_val hu).symm
  rw [h]
  exact SmoothForm.isClosed_mextDerivₗ _

/-- `(i∂∂bar u)(v, w) = 2·Im L_u(v, w)` for the Levi form `L_u` of `u`. -/
theorem eval₂_ddbarSmoothForm (x : M) (v w : E) :
    (ddbarSmoothForm u hu).eval₂ x v w = 2 * (manifoldLeviForm E u x v w).im :=
  (SmoothBundleForm.eval₂_apply _ x v w).trans
    (ddbarForm_apply_of_contMDiffAt ((hu x).of_le (by simp)) v w)

/-- `(i∂∂bar u)(v, i w) = 2·Re L_u(v, w)` for the Levi form `L_u` of `u`. -/
theorem eval₂_ddbarSmoothForm_ofComplexManifold (x : M) (v w : E) :
    (ddbarSmoothForm u hu).eval₂ x v (ofComplexManifold E M x w) =
      2 * (manifoldLeviForm E u x v w).re := by
  rw [ofComplexManifold_apply]
  refine (eval₂_ddbarSmoothForm hu x v (I • w)).trans ?_
  simp

/-! ### Functions smooth on an open subset of a complex vector space -/

/-- On a complex vector space, `i∂∂bar u` is smooth where `u` is. -/
theorem contDiffAt_ddbarForm {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ ∞ u z) :
    ContDiffAt (E := E) (F := E [⋀^Fin 2]→L[ℝ] ℝ) ℝ ∞ (ddbarForm E u) z := by
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ u)) z :=
    (hu.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have h : ContDiffAt ℝ ∞ (imLeviFormCLM u) z := by
    have hL := ContinuousLinearMap.contDiff (n := ∞) (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (ContinuousLinearMap.imLeviFormL E)
    exact (hL.contDiffAt.comp z h₂).congr_of_eventuallyEq
      (.of_eq (funext fun y ↦ imLeviFormCLM_def u y))
  have hA := ContinuousLinearMap.contDiff (n := ∞) (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ) (ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ)
  exact (hA.contDiffAt.comp z h).congr_of_eventuallyEq
    (.of_eq (funext fun y ↦ ddbarForm_modelSpace u y))

/-- On a finite-dimensional complex vector space, `i∂∂bar u` is closed on every open set where `u`
is smooth. -/
theorem extDeriv_ddbarForm_eq_zero [FiniteDimensional ℂ E] {u : E → ℝ} {s : Set E}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) {z : E} (hz : z ∈ s) :
    extDeriv (E := E) (F := ℝ) (ddbarForm E u) z = 0 := by
  have := FiniteDimensional.complexToReal E
  -- Near `z`, the function `u` agrees with a function smooth on all of `E`.
  obtain ⟨w, hw, -, hwu⟩ := hu.exists_contDiff_eventuallyEq_of_finiteDimensional (hs.mem_nhds hz)
  have heq : Filter.EventuallyEq (β := E [⋀^Fin 2]→L[ℝ] ℝ) (nhds z)
      (ddbarForm E u) (ddbarForm E w) := by
    filter_upwards [hwu.eventuallyEq_nhds] with y hy
    exact ddbarForm_congr_of_eventuallyEq hy.symm
  have h := congrFun ((SmoothForm.isClosed_def _).1 (isClosed_ddbarSmoothForm hw.contMDiff)) z
  rw [val_ddbarSmoothForm, mextDeriv_eq_extDeriv] at h
  exact heq.extDeriv_eq.trans h

end TauCeti
