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
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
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
* `TauCeti.contDiffAt_ddbarForm` and `TauCeti.extDeriv_ddbarForm_eq_zero`: on a complex vector
  space, `i∂∂bar u` is `C^m` at a point where `u` is `C^(m+2)`, and closed at a point where `u` is
  `C³`.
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

/-! ### Functions on a complex vector space, at a point -/

/-- On a complex vector space, `i∂∂bar u` is `C^m` where `u` is `C^(m+2)`. -/
theorem contDiffAt_ddbarForm {m : ℕ∞ω} {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ (m + 2) u z) :
    ContDiffAt (E := E) (F := E [⋀^Fin 2]→L[ℝ] ℝ) ℝ m (ddbarForm E u) z := by
  have h₂ : ContDiffAt ℝ m (fderiv ℝ (fderiv ℝ u)) z :=
    (hu.fderiv_right (m := m + 1) (by rw [add_assoc, one_add_one_eq_two])).fderiv_right le_rfl
  have h : ContDiffAt ℝ m (imLeviFormCLM u) z := by
    have hL := ContinuousLinearMap.contDiff (n := m) (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
      (F := E →L[ℝ] E →L[ℝ] ℝ) (ContinuousLinearMap.imLeviFormL E)
    exact (hL.contDiffAt.comp z h₂).congr_of_eventuallyEq
      (.of_eq (funext fun y ↦ imLeviFormCLM_def u y))
  have hA := ContinuousLinearMap.contDiff (n := m) (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ) (ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ)
  exact (hA.contDiffAt.comp z h).congr_of_eventuallyEq
    (.of_eq (funext fun y ↦ ddbarForm_modelSpace u y))

/-- The continuous linear map sending a real covector `A` to the one-form `v ↦ -A (i v) / 2`. The
one-form `(1/2) dᶜ u` is its value at `du`. -/
private def halfDC : (E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      ((-(2 : ℝ)⁻¹) • (ContinuousLinearMap.compL ℝ E E ℝ).flip (ContinuousLinearMap.lsmul ℝ ℂ I))

/-- On a complex vector space, `i∂∂bar u = d ((1/2) dᶜ u)` where `u` is `C²`. The left side is
`i∂∂bar u` by `ddbarForm_modelSpace`. -/
private theorem alternatizeBilinCLM_imLeviFormCLM_eq_extDeriv {u : E → ℝ} {z : E}
    (hu : ContDiffAt ℝ 2 u z) :
    ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ (imLeviFormCLM u z) =
      extDeriv (fun y ↦ halfDC (fderiv ℝ u y)) z := by
  have hd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm : IsSymmSndFDerivAt ℝ u z := hu.isSymmSndFDerivAt (by simp)
  have hD : fderiv ℝ (fun y ↦ halfDC (fderiv ℝ u y)) z = halfDC ∘L fderiv ℝ (fderiv ℝ u) z :=
    (halfDC.hasFDerivAt.comp z hd).fderiv
  rw [extDeriv, hD, halfDC, ContinuousLinearMap.comp_assoc,
    ContinuousAlternatingMap.alternatizeUncurryFin_ofSubsingletonLIE_comp]
  refine _root_.ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [ContinuousAlternatingMap.alternatizeBilinCLM_apply,
    ContinuousAlternatingMap.alternatizeBilinCLM_apply, imLeviFormCLM_def,
    ContinuousLinearMap.imLeviFormL_def]
  simp [hsymm.eq (I • v 0) (v 1), hsymm.eq (I • v 1) (v 0)]
  ring

/-- On a complex vector space, `i∂∂bar u` is closed at every point where `u` is `C³`. -/
theorem extDeriv_ddbarForm_eq_zero {u : E → ℝ} {z : E} (hu : ContDiffAt ℝ 3 u z) :
    extDeriv (E := E) (F := ℝ) (ddbarForm E u) z = 0 := by
  have heq : Filter.EventuallyEq (β := E [⋀^Fin 2]→L[ℝ] ℝ) (nhds z)
      (ddbarForm E u) (extDeriv fun y ↦ halfDC (fderiv ℝ u y)) := by
    filter_upwards [(hu.of_le (m := 2) (by norm_num)).eventually (by simp)] with y hy
    exact (ddbarForm_modelSpace u y).trans (alternatizeBilinCLM_imLeviFormCLM_eq_extDeriv hy)
  have h : ContDiffAt ℝ 2 (fun y ↦ halfDC (fderiv ℝ u y)) z :=
    halfDC.contDiff.contDiffAt.comp z (hu.fderiv_right (by norm_num))
  exact heq.extDeriv_eq.trans (extDeriv_extDeriv_apply h (by simp))

end TauCeti
