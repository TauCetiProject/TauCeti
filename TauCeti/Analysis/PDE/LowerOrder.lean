/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Lower-order pointwise forms for divergence-form PDEs

For a divergence-form operator `L u = -∂ᵢ(aⁱʲ ∂ⱼ u) + bⁱ ∂ᵢ u + c u`, the principal matrix
coefficient lives in `TauCeti.Analysis.PDE.Ellipticity.Basic`. This file records the two
lower-order pointwise forms:

* `u ↦ b(x) · ∇u`, the first-order drift form `driftForm (b x)`, for a drift coefficient in a
  real inner product space;
* `u ↦ c(x) u`, the zeroth-order mass form `massForm (c x)`, for a mass coefficient in a
  nontrivially normed field.

Boundedness of the coefficients is not given its own predicate: following Mathlib, a result
that needs a bound states it inline, as `∀ x ∈ Ω, ‖b x‖ ≤ β`, and the energy-form estimates in
`TauCeti.Analysis.PDE.EnergyForm.Basic` and `TauCeti.Analysis.PDE.EnergyLowerBounds` take their
bounds in that shape.

## Main declarations

* `TauCeti.PDE.driftForm`, `TauCeti.PDE.massForm`: the pointwise lower-order forms.
* `TauCeti.PDE.driftFormLinear`: the drift coefficient-to-form map as a continuous linear map.
* `TauCeti.PDE.massFormLinear`: the mass coefficient-to-form map as a continuous linear map.
* `TauCeti.PDE.norm_driftForm_apply_le` and `TauCeti.PDE.opNorm_driftForm`.
* `TauCeti.PDE.norm_massForm_apply` and `TauCeti.PDE.opNorm_massForm`.
* Bound-by-a-constant and radius-restricted variants for both forms.
-/

public section

namespace TauCeti

namespace PDE

open scoped InnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The pointwise first-order drift form `(u, ξ) ↦ ⟪b, ξ⟫ u`. -/
noncomputable def driftForm (b : E) : ℝ →L[ℝ] E →L[ℝ] ℝ :=
  StrongDual.smulRightL ℝ E ℝ (innerSL ℝ b)

/-- The pointwise zeroth-order mass form `(u, v) ↦ c u v`. -/
noncomputable def massForm (c : 𝕜) : 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜 :=
  c • ContinuousLinearMap.mul 𝕜 𝕜

/-- Applying the drift form is the scalar product with the drift coefficient times `u`. -/
@[simp]
lemma driftForm_apply (b : E) (u : ℝ) (ξ : E) :
    driftForm b u ξ = ⟪b, ξ⟫_ℝ * u := by
  rw [driftForm, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]

/-- Applying the mass form is multiplication by the mass coefficient. -/
@[simp]
lemma massForm_apply (c u v : 𝕜) :
    massForm c u v = c * u * v := by
  rw [massForm, smul_apply, smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, mul_assoc]

/-! ## Continuity in lower-order coefficients -/

/-- The drift coefficient-to-form map as a continuous linear map. -/
noncomputable def driftFormLinear : E →L[ℝ] ℝ →L[ℝ] E →L[ℝ] ℝ :=
  (StrongDual.smulRightL ℝ E ℝ).comp (innerSL ℝ)

/-- Applying `driftFormLinear` recovers `driftForm`. -/
@[simp]
lemma driftFormLinear_apply (b : E) : driftFormLinear b = driftForm b := by
  rw [driftFormLinear, driftForm, ContinuousLinearMap.comp_apply]

/-- The drift coefficient-to-form map is continuous. -/
lemma continuous_driftForm : Continuous (fun b : E => driftForm b) :=
  (driftFormLinear (E := E)).continuous.congr driftFormLinear_apply

/-- The mass coefficient-to-form map as a continuous linear map. -/
noncomputable def massFormLinear : 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜 :=
  ContinuousLinearMap.toSpanSingleton 𝕜 (ContinuousLinearMap.mul 𝕜 𝕜)

/-- Applying `massFormLinear` recovers `massForm`. -/
@[simp]
lemma massFormLinear_apply (c : 𝕜) : massFormLinear c = massForm c :=
  ContinuousLinearMap.toSpanSingleton_apply ..

/-- The mass coefficient-to-form map is continuous. -/
lemma continuous_massForm : Continuous (fun c : 𝕜 => massForm c) :=
  massFormLinear.continuous.congr massFormLinear_apply

/-! ## Drift form bounds -/

/-- The drift form is bounded by the norm of the drift coefficient. -/
lemma norm_driftForm_apply_le (b : E) (u : ℝ) (ξ : E) :
    ‖driftForm b u ξ‖ ≤ ‖b‖ * ‖u‖ * ‖ξ‖ := by
  rw [driftForm_apply, norm_mul, mul_right_comm]
  gcongr
  exact norm_inner_le_norm b ξ

/-- If the drift coefficient is bounded by `β`, then `‖driftForm b u ξ‖ ≤ β * ‖u‖ * ‖ξ‖`. -/
lemma norm_driftForm_apply_le_of_norm_le {b : E} {β : ℝ}
    (hb : ‖b‖ ≤ β) (u : ℝ) (ξ : E) :
    ‖driftForm b u ξ‖ ≤ β * ‖u‖ * ‖ξ‖ :=
  (norm_driftForm_apply_le b u ξ).trans (by gcongr)

grind_pattern norm_driftForm_apply_le_of_norm_le =>
  ‖b‖ ≤ β, driftForm b u ξ

/-- The operator norm of the drift form is the norm of the drift coefficient. -/
@[simp, grind =]
lemma opNorm_driftForm (b : E) : ‖driftForm b‖ = ‖b‖ :=
  (driftForm b).homothety_norm fun u => by
    have h : driftForm b u = (innerSL ℝ b).smulRight u := ContinuousLinearMap.ext fun ξ => by simp
    rw [h, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]

/-- Radius-restricted drift estimate from a coefficient bound. -/
lemma norm_driftForm_apply_le_of_norm_le_of_le {b : E}
    {β R S : ℝ} (hb : ‖b‖ ≤ β) {u : ℝ} {ξ : E} (hu : ‖u‖ ≤ R) (hξ : ‖ξ‖ ≤ S) :
    ‖driftForm b u ξ‖ ≤ β * R * S :=
  (driftForm b).le_of_opNorm₂_le_of_le ((opNorm_driftForm b).trans_le hb) hu hξ

grind_pattern norm_driftForm_apply_le_of_norm_le_of_le =>
  ‖b‖ ≤ β, ‖u‖ ≤ R, ‖ξ‖ ≤ S, driftForm b u ξ

/-! ## Mass form bounds -/

/-- The norm of the mass form is the product of the norms of its inputs. -/
lemma norm_massForm_apply (c u v : 𝕜) :
    ‖massForm c u v‖ = ‖c‖ * ‖u‖ * ‖v‖ := by
  rw [massForm_apply, norm_mul, norm_mul]

/-- If the mass coefficient is bounded by `γ`, then `‖massForm c u v‖ ≤ γ * ‖u‖ * ‖v‖`. -/
lemma norm_massForm_apply_le_of_norm_le {c : 𝕜} {γ : ℝ} (hc : ‖c‖ ≤ γ) (u v : 𝕜) :
    ‖massForm c u v‖ ≤ γ * ‖u‖ * ‖v‖ := by
  rw [norm_massForm_apply]
  gcongr

grind_pattern norm_massForm_apply_le_of_norm_le =>
  ‖c‖ ≤ γ, massForm c u v

/-- The operator norm of the mass form is the norm of the mass coefficient. -/
@[simp, grind =]
lemma opNorm_massForm (c : 𝕜) : ‖massForm c‖ = ‖c‖ :=
  (massForm c).homothety_norm fun u => (massForm c u).homothety_norm (norm_massForm_apply c u)

/-- Radius-restricted mass estimate from a coefficient bound. -/
lemma norm_massForm_apply_le_of_norm_le_of_le {c : 𝕜} {γ R S : ℝ} (hc : ‖c‖ ≤ γ)
    {u v : 𝕜} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ S) :
    ‖massForm c u v‖ ≤ γ * R * S :=
  (massForm c).le_of_opNorm₂_le_of_le ((opNorm_massForm c).trans_le hc) hu hv

grind_pattern norm_massForm_apply_le_of_norm_le_of_le =>
  ‖c‖ ≤ γ, ‖u‖ ≤ R, ‖v‖ ≤ S, massForm c u v

end PDE

end TauCeti

namespace Continuous

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [TopologicalSpace X]

/-- A continuous drift coefficient field gives a continuous field of drift forms. -/
lemma driftForm {b : X → E} (hb : Continuous b) :
    Continuous (fun x => TauCeti.PDE.driftForm (b x)) :=
  TauCeti.PDE.continuous_driftForm.comp hb

/-- A continuous mass coefficient field gives a continuous field of mass forms. -/
lemma massForm {c : X → 𝕜} (hc : Continuous c) :
    Continuous (fun x => TauCeti.PDE.massForm (c x)) :=
  TauCeti.PDE.continuous_massForm.comp hc

end Continuous

namespace ContinuousOn

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [TopologicalSpace X]

/-- A continuous drift coefficient field on a set gives a continuous field of drift forms on
that set. -/
lemma driftForm {s : Set X} {b : X → E} (hb : ContinuousOn b s) :
    ContinuousOn (fun x => TauCeti.PDE.driftForm (b x)) s :=
  TauCeti.PDE.continuous_driftForm.comp_continuousOn hb

/-- A continuous mass coefficient field on a set gives a continuous field of mass forms on
that set. -/
lemma massForm {s : Set X} {c : X → 𝕜} (hc : ContinuousOn c s) :
    ContinuousOn (fun x => TauCeti.PDE.massForm (c x)) s :=
  TauCeti.PDE.continuous_massForm.comp_continuousOn hc

end ContinuousOn
