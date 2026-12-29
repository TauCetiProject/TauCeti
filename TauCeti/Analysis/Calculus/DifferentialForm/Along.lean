/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The exterior derivative along a linear map

Let `P : V → E` be a continuous linear map and `ω` a function on `E` whose values are alternating
forms on `V`. The *exterior derivative of `ω` along `P`* is the function `D_P ω` on `E` with values
in the alternating forms on `V` of one degree more,

`D_P ω (x; v₀, …, vₙ) = ∑ᵢ (-1) ^ i D_x ω (x; v₀, …, v̂ᵢ, …, vₙ) · P vᵢ`.

For `P = id` it is the exterior derivative. For `V = E × E` and `P` one of the two projections it is
one of the operators `d'`, `d''` on superforms. Along the affine map `v ↦ x + P v` from `V` to `E`
it becomes the exterior derivative of differential forms on `V`, from which it inherits
`D_P ∘ D_P = 0` and the Leibniz rule. Since `D_P` is linear in `P`, polarizing `D_P ∘ D_P = 0` gives
`D_P ∘ D_Q = -D_Q ∘ D_P` for all `P` and `Q`.

## Main definitions

* `TauCeti.extDerivAlong`: the exterior derivative `D_P` along a continuous linear map `P`.

## Main results

* `TauCeti.extDerivAlong_id`: `D_id` is the exterior derivative.
* `TauCeti.extDerivAlong_extDerivAlong_self`, `TauCeti.extDerivAlong_anticomm`: `D_P ∘ D_P = 0` and
  `D_P ∘ D_Q = -D_Q ∘ D_P`.
* `TauCeti.extDerivAlong_pairedWedge`: the Leibniz rule.
* `TauCeti.extDerivAlong_pullback`: compatibility with pullbacks.
* `TauCeti.integral_extDerivAlong_eq_zero`: the integral of `D_P ω` vanishes if `ω` is `C¹` with
  compact support.
* `TauCeti.integral_pairedWedge_extDerivAlong`: integration by parts.
-/

public section

noncomputable section

open ContinuousAlternatingMap MeasureTheory
open scoped Topology

namespace TauCeti

section Def

variable {𝕜 E V F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ} {r s : WithTop ℕ∞} {ω η : E → V [⋀^Fin n]→L[𝕜] F} {x : E}

/-- The exterior derivative along a continuous linear map `P : V → E` of a function on `E` with
values in the alternating forms on `V`: the alternatization of `v ↦ D_x ω (P v)`. -/
def extDerivAlong (P : V →L[𝕜] E) (ω : E → V [⋀^Fin n]→L[𝕜] F) (x : E) :
    V [⋀^Fin (n + 1)]→L[𝕜] F :=
  alternatizeUncurryFin (fderiv 𝕜 ω x ∘L P)

theorem extDerivAlong_def (P : V →L[𝕜] E) (ω : E → V [⋀^Fin n]→L[𝕜] F) (x : E) :
    extDerivAlong P ω x = alternatizeUncurryFin (fderiv 𝕜 ω x ∘L P) :=
  (rfl)

theorem extDerivAlong_apply (P : V →L[𝕜] E) (ω : E → V [⋀^Fin n]→L[𝕜] F) (x : E)
    (v : Fin (n + 1) → V) :
    extDerivAlong P ω x v =
      ∑ i, (-1) ^ i.val • fderiv 𝕜 ω x (P (v i)) (i.removeNth v) := by
  simp [extDerivAlong, alternatizeUncurryFin_apply]

/-- The exterior derivative along the identity is the exterior derivative. -/
@[simp]
theorem extDerivAlong_id (ω : E → E [⋀^Fin n]→L[𝕜] F) :
    extDerivAlong (.id 𝕜 E) ω = extDeriv ω := by
  ext1 x
  rw [extDerivAlong, ContinuousLinearMap.comp_id, extDeriv]

/-- The exterior derivative along `P` of a function is its derivative composed with `P`. -/
theorem extDerivAlong_constOfIsEmpty (P : V →L[𝕜] E) (f : E → F) (x : E) :
    extDerivAlong P (fun x ↦ constOfIsEmpty 𝕜 V (Fin 0) (f x)) x =
      .ofSubsingleton _ _ _ (0 : Fin 1) (fderiv 𝕜 f x ∘L P) := by
  simp only [extDerivAlong, ← constOfIsEmptyLIE_apply, ← Function.comp_def _ f,
    (constOfIsEmptyLIE 𝕜 V F (Fin 0)).comp_fderiv, ContinuousLinearMap.comp_assoc,
    alternatizeUncurryFin_constOfIsEmptyLIE_comp]

/-- The continuous linear map sending the derivative of `ω` at a point to the value of
`extDerivAlong P ω` there. -/
private def extDerivAlongCLM (P : V →L[𝕜] E) :
    (E →L[𝕜] V [⋀^Fin n]→L[𝕜] F) →L[𝕜] V [⋀^Fin (n + 1)]→L[𝕜] F :=
  alternatizeUncurryFinCLM 𝕜 V F ∘L (ContinuousLinearMap.compL 𝕜 V E (V [⋀^Fin n]→L[𝕜] F)).flip P

private theorem extDerivAlongCLM_apply_fderiv (P : V →L[𝕜] E) (ω : E → V [⋀^Fin n]→L[𝕜] F)
    (x : E) : extDerivAlongCLM P (fderiv 𝕜 ω x) = extDerivAlong P ω x := by
  simp [extDerivAlongCLM, extDerivAlong]

/-! ### Linearity -/

@[simp]
theorem extDerivAlong_zero_left (ω : E → V [⋀^Fin n]→L[𝕜] F) (x : E) :
    extDerivAlong (0 : V →L[𝕜] E) ω x = 0 := by
  ext v
  simp [extDerivAlong_apply]

@[simp]
theorem extDerivAlong_zero (P : V →L[𝕜] E) :
    extDerivAlong P (0 : E → V [⋀^Fin n]→L[𝕜] F) = 0 := by
  ext x v
  simp [extDerivAlong_apply]

theorem extDerivAlong_add_left (P Q : V →L[𝕜] E) (ω : E → V [⋀^Fin n]→L[𝕜] F) (x : E) :
    extDerivAlong (P + Q) ω x = extDerivAlong P ω x + extDerivAlong Q ω x := by
  rw [extDerivAlong, ContinuousLinearMap.comp_add, alternatizeUncurryFin_add, extDerivAlong,
    extDerivAlong]

theorem extDerivAlong_smul_left (c : 𝕜) (P : V →L[𝕜] E) (ω : E → V [⋀^Fin n]→L[𝕜] F) (x : E) :
    extDerivAlong (c • P) ω x = c • extDerivAlong P ω x := by
  rw [extDerivAlong, ContinuousLinearMap.comp_smul, alternatizeUncurryFin_smul, extDerivAlong]

theorem extDerivAlong_fun_add (P : V →L[𝕜] E) (hω : DifferentiableAt 𝕜 ω x)
    (hη : DifferentiableAt 𝕜 η x) :
    extDerivAlong P (fun y ↦ ω y + η y) x = extDerivAlong P ω x + extDerivAlong P η x := by
  rw [extDerivAlong, fderiv_fun_add hω hη, ContinuousLinearMap.add_comp, alternatizeUncurryFin_add,
    extDerivAlong, extDerivAlong]

theorem extDerivAlong_fun_const_smul (P : V →L[𝕜] E) (c : 𝕜) (ω : E → V [⋀^Fin n]→L[𝕜] F) (x : E) :
    extDerivAlong P (fun y ↦ c • ω y) x = c • extDerivAlong P ω x := by
  have h : fderiv 𝕜 (fun y ↦ c • ω y) x = c • fderiv 𝕜 ω x :=
    congrFun (fderiv_const_smul_field c) x
  rw [extDerivAlong, h, ContinuousLinearMap.smul_comp, alternatizeUncurryFin_smul, extDerivAlong]

/-! ### Locality, regularity and support -/

theorem _root_.Filter.EventuallyEq.extDerivAlong_eq (P : V →L[𝕜] E) (h : ω =ᶠ[𝓝 x] η) :
    extDerivAlong P ω x = extDerivAlong P η x := by
  rw [extDerivAlong, h.fderiv_eq, extDerivAlong]

theorem _root_.ContDiffAt.extDerivAlong (P : V →L[𝕜] E) (hω : ContDiffAt 𝕜 r ω x)
    (hs : s + 1 ≤ r) : ContDiffAt 𝕜 s (extDerivAlong P ω) x := by
  simpa only [Function.comp_def, extDerivAlongCLM_apply_fderiv] using
    (extDerivAlongCLM P).contDiff.contDiffAt.comp x (hω.fderiv_right hs)

theorem _root_.ContDiff.extDerivAlong (P : V →L[𝕜] E) (hω : ContDiff 𝕜 r ω) (hs : s + 1 ≤ r) :
    ContDiff 𝕜 s (extDerivAlong P ω) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hω.contDiffAt.extDerivAlong P hs

theorem _root_.HasCompactSupport.extDerivAlong (P : V →L[𝕜] E) (hω : HasCompactSupport ω) :
    HasCompactSupport (extDerivAlong P ω) :=
  (hω.fderiv (𝕜 := 𝕜)).mono fun x hx h ↦ hx <| by
    ext v
    simp [extDerivAlong_apply, h]

/-! ### Comparison with the exterior derivative on `V` -/

/-- Along the affine map `v ↦ x + P v`, the exterior derivative along `P` is the exterior derivative
of a differential form on `V`. -/
theorem extDeriv_comp_const_add (P : V →L[𝕜] E) {v : V} (hω : DifferentiableAt 𝕜 ω (x + P v)) :
    extDeriv (fun w ↦ ω (x + P w)) v = extDerivAlong P ω (x + P v) := by
  have h : HasFDerivAt (fun w ↦ x + P w) P v := P.hasFDerivAt.const_add x
  rw [extDeriv, fderiv_fun_comp v hω h.differentiableAt, h.fderiv, extDerivAlong]

/-- **The exterior derivative along a linear map squares to zero.** -/
theorem extDerivAlong_extDerivAlong_self (P : V →L[𝕜] E) (hω : ContDiffAt 𝕜 r ω x)
    (hr : minSmoothness 𝕜 2 ≤ r) : extDerivAlong P (extDerivAlong P ω) x = 0 := by
  have h2 : (1 : WithTop ℕ∞) + 1 ≤ r := by
    rw [one_add_one_eq_two]
    exact le_minSmoothness.trans hr
  have hA : ContDiff 𝕜 r fun w : V ↦ x + P w := contDiff_const.add P.contDiff
  have hx : x + P 0 = x := by simp
  have hω' : ContDiffAt 𝕜 r ω (x + P 0) := by rwa [hx]
  have hev : extDeriv (fun w ↦ ω (x + P w)) =ᶠ[𝓝 0] fun w ↦ extDerivAlong P ω (x + P w) := by
    have h1 := (hω'.of_le (le_add_self.trans h2)).eventually (by simp)
    filter_upwards [hA.continuous.continuousAt.eventually h1] with w hw
    exact extDeriv_comp_const_add P (hw.differentiableAt one_ne_zero)
  rw [← extDeriv_extDeriv_apply (hω'.comp (0 : V) hA.contDiffAt) hr, Function.comp_def,
    hev.extDeriv_eq, extDeriv_comp_const_add P
      ((hω'.extDerivAlong P h2).differentiableAt one_ne_zero), hx]

/-- **The exterior derivatives along two linear maps anticommute.** -/
theorem extDerivAlong_anticomm (P Q : V →L[𝕜] E) (hω : ContDiffAt 𝕜 r ω x)
    (hr : minSmoothness 𝕜 2 ≤ r) :
    extDerivAlong P (extDerivAlong Q ω) x = -extDerivAlong Q (extDerivAlong P ω) x := by
  have h2 : (1 : WithTop ℕ∞) + 1 ≤ r := by
    rw [one_add_one_eq_two]
    exact le_minSmoothness.trans hr
  have hd (R : V →L[𝕜] E) : DifferentiableAt 𝕜 (extDerivAlong R ω) x :=
    (hω.extDerivAlong R h2).differentiableAt one_ne_zero
  have h := extDerivAlong_extDerivAlong_self (P + Q) hω hr
  rw [funext (extDerivAlong_add_left P Q ω), extDerivAlong_add_left,
    extDerivAlong_fun_add P (hd P) (hd Q), extDerivAlong_fun_add Q (hd P) (hd Q),
    extDerivAlong_extDerivAlong_self P hω hr, extDerivAlong_extDerivAlong_self Q hω hr, zero_add,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The exterior derivative along a linear map commutes with pullbacks.** Let `f : E' → E` be
differentiable at `x`, and `L : V' → V` a linear map such that `P ∘ L = f' ∘ P'`, where `f'` is the
derivative of `f` at `x`. Then `D_P'` of the form `y ↦ L^* (ω (f y))` is `L^* (D_P ω)` at `f x`. -/
theorem extDerivAlong_pullback {E' V' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup V'] [NormedSpace 𝕜 V'] {P : V →L[𝕜] E} {P' : V' →L[𝕜] E'} {f : E' → E}
    {f' : E' →L[𝕜] E} {L : V' →L[𝕜] V} {x : E'} (hω : DifferentiableAt 𝕜 ω (f x))
    (hf : HasFDerivAt f f' x) (hL : P ∘L L = f' ∘L P') :
    extDerivAlong P' (fun y ↦ (ω (f y)).compContinuousLinearMap L) x =
      (extDerivAlong P ω (f x)).compContinuousLinearMap L := by
  have h : HasFDerivAt (fun y ↦ (ω (f y)).compContinuousLinearMap L)
      (compContinuousLinearMapCLM L ∘L fderiv 𝕜 ω (f x) ∘L f') x := by
    simpa only [Function.comp_def, compContinuousLinearMapCLM_apply] using
      (compContinuousLinearMapCLM (𝕜 := 𝕜) (F := F) (ι := Fin n) L).hasFDerivAt.comp x
        (hω.hasFDerivAt.comp x hf)
  ext v
  have hP (w : V') : P (L w) = f' (P' w) := DFunLike.congr_fun hL w
  simp +unfoldPartialApp [extDerivAlong_apply, h.fderiv, hP, Fin.removeNth, Function.comp_def]

end Def

section Wedge

variable {E V F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {k l : ℕ} {x : E} {φ : E → V [⋀^Fin k]→L[ℝ] F₁} {ψ : E → V [⋀^Fin l]→L[ℝ] F₂}

/-- **The Leibniz rule for the exterior derivative along a linear map**:
`D_P (φ ∧ ψ) = D_P φ ∧ ψ + (-1) ^ k • φ ∧ D_P ψ` for `φ` of degree `k`. The degrees `k + 1 + l` and
`k + (l + 1)` are identified with `k + l + 1` by `Fin.cast`. -/
theorem extDerivAlong_pairedWedge (P : V →L[ℝ] E) (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (v : Fin (k + l + 1) → V) :
    extDerivAlong P (fun y ↦ pairedWedge μ μ.continuous₂ (φ y) (ψ y)) x v =
      pairedWedge μ μ.continuous₂ (extDerivAlong P φ x) (ψ x)
          (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • pairedWedge μ μ.continuous₂ (φ x) (extDerivAlong P ψ x)
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) := by
  have hx : x + P 0 = x := by simp
  rw [← hx] at hφ hψ
  have hA : DifferentiableAt ℝ (fun w : V ↦ x + P w) 0 := by fun_prop
  have h := extDeriv_pairedWedge μ (hφ.comp (0 : V) hA) (hψ.comp (0 : V) hA) v
  have hw : DifferentiableAt ℝ (fun y ↦ pairedWedge μ μ.continuous₂ (φ y) (ψ y)) (x + P 0) :=
    (differentiableAt_const μ).pairedWedge hφ hψ
  simp only [Function.comp_def] at h
  rw [extDeriv_comp_const_add P hφ, extDeriv_comp_const_add P hψ,
    extDeriv_comp_const_add P (ω := fun y ↦ pairedWedge μ μ.continuous₂ (φ y) (ψ y)) hw, hx] at h
  exact h

end Wedge

section Integral

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {ω : E → V [⋀^Fin n]→L[ℝ] F}
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Stokes' theorem for the exterior derivative along a linear map.** If `ω` is `C¹` with compact
support, then every coefficient of `D_P ω` has integral zero. -/
theorem integral_extDerivAlong_eq_zero (P : V →L[ℝ] E) (hω : ContDiff ℝ 1 ω)
    (hc : HasCompactSupport ω) (v : Fin (n + 1) → V) : ∫ x, extDerivAlong P ω x v ∂μ = 0 := by
  by_cases hF : CompleteSpace F
  swap
  · exact integral_of_not_completeSpace hF
  -- On a space of infinite dimension only the zero function is continuous with compact support.
  rcases hc.eq_zero_or_finiteDimensional ℝ hω.continuous with rfl | _
  · simp
  have h := (ContinuousAlternatingMap.apply ℝ V F v ∘L extDerivAlongCLM P).integral_comp_comm
    ((hω.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (μ := μ)
      (hc.fderiv (𝕜 := ℝ)))
  rw [integral_fderiv_eq_zero_of_hasCompactSupport hω hc, _root_.map_zero] at h
  simpa [extDerivAlongCLM_apply_fderiv] using h

/-- **Integration by parts for the exterior derivative along a linear map.** If `φ` has degree `k`
and `ψ` has compact support, then the coefficients of `φ ∧ D_P ψ` have the integrals of those of
`(-1) ^ (k + 1) • D_P φ ∧ ψ`. The degrees `k + 1 + l` and `k + (l + 1)` are identified with
`k + l + 1` by `Fin.cast`. -/
theorem integral_pairedWedge_extDerivAlong {F₁ F₂ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {k l : ℕ} (P : V →L[ℝ] E)
    (B : F₁ →L[ℝ] F₂ →L[ℝ] F) {φ : E → V [⋀^Fin k]→L[ℝ] F₁} {ψ : E → V [⋀^Fin l]→L[ℝ] F₂}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (v : Fin (k + l + 1) → V) :
    ∫ x, pairedWedge B B.continuous₂ (φ x) (extDerivAlong P ψ x)
        (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) ∂μ =
      (-1 : ℝ) ^ (k + 1) • ∫ x, pairedWedge B B.continuous₂ (extDerivAlong P φ x) (ψ x)
        (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) ∂μ := by
  rcases hc.eq_zero_or_finiteDimensional ℝ hψ.continuous with rfl | _
  · simp
  have hw : ContDiff ℝ 1 fun x ↦ pairedWedge B B.continuous₂ (φ x) (ψ x) :=
    contDiff_const.pairedWedge hφ hψ
  have h0 := integral_extDerivAlong_eq_zero (μ := μ) P hw
    (hc.pairedWedge_left (μ := fun _ ↦ B)) v
  simp only [extDerivAlong_pairedWedge P B (hφ.differentiable one_ne_zero _)
    (hψ.differentiable one_ne_zero _)] at h0
  have h1 := integrable_pairedWedge_apply (μ := μ) B
    (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega))
    (hφ.extDerivAlong P (s := 0) (by simp)).continuous hψ.continuous hc
  have h2 := integrable_pairedWedge_apply (μ := μ) B
    (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) hφ.continuous
    (hψ.extDerivAlong P (s := 0) (by simp)).continuous (hc.extDerivAlong P)
  rw [integral_add h1 (h2.fun_smul _), integral_smul] at h0
  rcases neg_one_pow_eq_or ℝ k with hk | hk <;> rw [hk] at h0 <;> rw [pow_succ, hk]
  · linear_combination (norm := module) h0
  · linear_combination (norm := module) -h0

end Integral

end TauCeti
