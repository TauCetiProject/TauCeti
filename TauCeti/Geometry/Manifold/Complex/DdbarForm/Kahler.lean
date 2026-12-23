/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
public import TauCeti.Geometry.Manifold.Complex.KahlerMetric
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.Complex.DdbarForm.DC
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

/-!
# Kähler potentials

Let `M` be a complex manifold and `u : M → ℝ` a smooth function. The real (1,1)-form `i∂∂bar u`
(`TauCeti.ddbarForm`) is then smooth and closed. It is compatible with the complex structure exactly
when the Levi form of `u` is positive definite at every point, that is, when `u` is strictly
plurisubharmonic; `u` is then a **Kähler potential** of the Kähler form `i∂∂bar u`. The Riemannian
metric `g(v, w) = (i∂∂bar u)(v, i w)` of this form is twice the real part of the Levi form of `u`.

## Main definitions

* `TauCeti.ddbarSmoothForm`: the form `i∂∂bar u` of a smooth function, as a smooth two-form.
* `TauCeti.potentialMetric`: the Riemannian metric `2 Re L_u` of a smooth strictly
  plurisubharmonic function `u`.

## Main results

* `TauCeti.ddbarSmoothForm_const`, `TauCeti.ddbarSmoothForm_add`, `TauCeti.ddbarSmoothForm_neg`,
  `TauCeti.ddbarSmoothForm_smul`: `i∂∂bar c = 0` and `i∂∂bar` is real linear on smooth functions.
* `TauCeti.isClosed_ddbarSmoothForm`: `i∂∂bar u` is closed.
* `TauCeti.isKahler_ddbarSmoothForm_iff`: `i∂∂bar u` is a Kähler form exactly when `u` is strictly
  plurisubharmonic at every point.
* `TauCeti.isKahlerMetric_potentialMetric` and
  `TauCeti.fundamentalForm_potentialMetric`: the metric of a Kähler potential is Kähler, with
  fundamental form `i∂∂bar u`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 3.1.
-/

public section

open Bundle Complex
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

/-- **Kähler potentials.** The form `i∂∂bar u` of a smooth function is compatible with the complex
structure exactly when `u` is strictly plurisubharmonic at every point. -/
theorem compatible_ddbarSmoothForm_iff :
    (ddbarSmoothForm u hu).Compatible (ofComplexManifold E M) ↔
      ∀ x, IsManifoldStrictlyPlurisubharmonicAt E u x := by
  have ht : (ddbarSmoothForm u hu).Tames (ofComplexManifold E M) ↔
      ∀ x, IsManifoldStrictlyPlurisubharmonicAt E u x := by
    rw [SmoothTwoForm.tames_iff]
    refine forall_congr' fun x ↦ ?_
    rw [isManifoldStrictlyPlurisubharmonicAt_iff]
    refine forall₂_congr fun v hv ↦ ?_
    rw [eval₂_ddbarSmoothForm_ofComplexManifold hu x v v]
    exact mul_pos_iff_of_pos_left two_pos
  -- `hI` is stated for vectors of the model space `E`, because the scalar multiplication by `I`
  -- and the Levi form live there; `TangentSpace 𝓘(ℝ, E) x` is `E` by definition, which is how the
  -- final `exact` applies `hI` to tangent vectors.
  have hI (x : M) (v w : E) : (ddbarSmoothForm u hu).eval₂ x (I • v) (I • w) =
      (ddbarSmoothForm u hu).eval₂ x v w :=
    (eval₂_ddbarSmoothForm hu x (I • v) (I • w)).trans <|
      (congrArg (fun z : ℂ ↦ 2 * z.im) (manifoldLeviForm_I_smul_I_smul u x v w)).trans
        (eval₂_ddbarSmoothForm hu x v w).symm
  refine ⟨fun h ↦ ht.1 h.tames, fun h ↦ ⟨SmoothTwoForm.invariant_iff.2 fun x v w ↦ ?_, ht.2 h⟩⟩
  rw [ofComplexManifold_apply_tangentSpace, ofComplexManifold_apply_tangentSpace]
  exact hI x v w

variable [FiniteDimensional ℂ E]

/-- The form `i∂∂bar u` of a smooth function is a Kähler form exactly when `u` is strictly
plurisubharmonic at every point. -/
theorem isKahler_ddbarSmoothForm_iff :
    (ddbarSmoothForm u hu).IsKahler (ofComplexManifold E M) ↔
      ∀ x, IsManifoldStrictlyPlurisubharmonicAt E u x := by
  rw [SmoothTwoForm.isKahler_ofComplexManifold_iff, compatible_ddbarSmoothForm_iff,
    and_iff_right (isClosed_ddbarSmoothForm hu)]

variable (hpsh : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E u x)

/-- **The metric of a Kähler potential.** A smooth strictly plurisubharmonic function `u` on a
complex manifold determines the Riemannian metric `g(v, w) = (i∂∂bar u)(v, i w)`, which is twice
the real part of the Levi form of `u` (`TauCeti.potentialMetric_inner`). -/
def potentialMetric (u : M → ℝ) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u)
    (hpsh : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E u x) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  ((compatible_ddbarSmoothForm_iff hu).2 hpsh).metric

/-- The metric of a Kähler potential is twice the real part of its Levi form. -/
theorem potentialMetric_inner (x : M) (v w : E) :
    (potentialMetric u hu hpsh).inner x v w = 2 * (manifoldLeviForm E u x v w).re :=
  (((compatible_ddbarSmoothForm_iff hu).2 hpsh).metric_inner x v w).trans
    (eval₂_ddbarSmoothForm_ofComplexManifold hu x v w)

/-- The metric of a Kähler potential is a Kähler metric. -/
theorem isKahlerMetric_potentialMetric : IsKahlerMetric (potentialMetric u hu hpsh) :=
  isKahlerMetric_iff_exists_isKahler.2 ⟨ddbarSmoothForm u hu,
    (isKahler_ddbarSmoothForm_iff hu).2 hpsh,
    ((compatible_ddbarSmoothForm_iff hu).2 hpsh).metric_inner⟩

/-- The fundamental form of the metric of a Kähler potential `u` is `i∂∂bar u`. -/
theorem fundamentalForm_potentialMetric
    (h : ∀ x (v w : E), (potentialMetric u hu hpsh).inner x (I • v) (I • w) =
      (potentialMetric u hu hpsh).inner x v w) :
    (potentialMetric u hu hpsh).fundamentalForm h = ddbarSmoothForm u hu := by
  -- `key` is stated for vectors of the model space `E`, where the Levi form lives;
  -- `TangentSpace 𝓘(ℝ, E) x` is `E` by definition, which is how the final `exact` applies `key` to
  -- tangent vectors.
  have key (x : M) (v w : E) : (potentialMetric u hu hpsh).inner x (I • v) w =
      (ddbarSmoothForm u hu).eval₂ x v w :=
    (potentialMetric_inner hu hpsh x (I • v) w).trans <|
      Eq.trans (by simp) (eval₂_ddbarSmoothForm hu x v w).symm
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [Bundle.ContMDiffRiemannianMetric.eval₂_fundamentalForm,
    ofComplexManifold_apply_tangentSpace]
  exact key x v w

end TauCeti
