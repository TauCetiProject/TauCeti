/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Orthochronous

/-!
# Lorentz boosts of Minkowski space

For a future timelike vector `k = (σ, ξ)` of Minkowski space `ℝ × E`, `σ > ‖ξ‖`, and
`s = √(σ² - ‖ξ‖²)`, the *Lorentz boost* carrying `(s, 0)` to `(σ, ξ)` is the linear map

`(t, x) ↦ ((σ t + ⟪ξ, x⟫)/s, x + (t/s + ⟪ξ, x⟫/(s (σ + s))) ξ)`.

It is an isometry of the Minkowski form that preserves the time orientation. It reduces
statements about a general future timelike vector to the rest frame `(s, 0)`.

## Main definitions

* `TauCeti.minkowskiBoost σ ξ`: the boost carrying `(√(σ² - ‖ξ‖²), 0)` to `(σ, ξ)`, as a linear
  map of `ℝ × E`.
* `TauCeti.orthochronousMinkowskiBoost`: for `σ > ‖ξ‖` and finite-dimensional `E`, the boost as
  an element of the orthochronous subgroup of the Minkowski form.

## Main results

* `TauCeti.isIsometry_minkowskiBoost`: for timelike `(σ, ξ)`, `‖ξ‖ < |σ|`, the boost is an
  isometry of the Minkowski form.
* `TauCeti.minkowskiBoost_apply_sqrt_sub_sq_zero`: for timelike `(σ, ξ)` the boost carries
  `(√(σ² - ‖ξ‖²), 0)` to `(σ, ξ)`.
* `TauCeti.orthochronousMinkowskiBoost_apply`: the orthochronous isometry acts as the boost.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Lorentz boost of Minkowski space `ℝ × E` carrying `(s, 0)` to `(σ, ξ)`, where
`s = √(σ² - ‖ξ‖²)`: `(t, x) ↦ ((σ t + ⟪ξ, x⟫)/s, x + (t/s + ⟪ξ, x⟫/(s (σ + s))) ξ)`. It is an
isometry of the Minkowski form when `(σ, ξ)` is timelike, `‖ξ‖ < |σ|`
(`TauCeti.isIsometry_minkowskiBoost`). -/
def minkowskiBoost (σ : ℝ) (ξ : E) : ℝ × E →ₗ[ℝ] ℝ × E where
  toFun p := ((σ * p.1 + ⟪ξ, p.2⟫) / √(σ ^ 2 - ‖ξ‖ ^ 2),
    p.2 + (p.1 / √(σ ^ 2 - ‖ξ‖ ^ 2) +
      ⟪ξ, p.2⟫ / (√(σ ^ 2 - ‖ξ‖ ^ 2) * (σ + √(σ ^ 2 - ‖ξ‖ ^ 2)))) • ξ)
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      ring
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right, add_div, add_smul]
      abel
  map_smul' c p := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right, RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right, RingHom.id_apply,
        smul_add, smul_smul]
      congr 2
      ring

/-- The formula for the boost: `(t, x) ↦ ((σ t + ⟪ξ, x⟫)/s, x + (t/s + ⟪ξ, x⟫/(s (σ + s))) ξ)`
with `s = √(σ² - ‖ξ‖²)`. -/
theorem minkowskiBoost_apply (σ : ℝ) (ξ : E) (p : ℝ × E) :
    minkowskiBoost σ ξ p = ((σ * p.1 + ⟪ξ, p.2⟫) / √(σ ^ 2 - ‖ξ‖ ^ 2),
      p.2 + (p.1 / √(σ ^ 2 - ‖ξ‖ ^ 2) +
        ⟪ξ, p.2⟫ / (√(σ ^ 2 - ‖ξ‖ ^ 2) * (σ + √(σ ^ 2 - ‖ξ‖ ^ 2)))) • ξ) :=
  (rfl)

omit [InnerProductSpace ℝ E] in
/-- For timelike `(σ, ξ)`, that is `‖ξ‖ < |σ|`, the quantity `σ² - ‖ξ‖²` under the square root
of the boost is positive. -/
private theorem sq_sub_sq_norm_pos_of_lt_abs {σ : ℝ} {ξ : E} (hσ : ‖ξ‖ < |σ|) :
    0 < σ ^ 2 - ‖ξ‖ ^ 2 := by
  rw [sub_pos, ← sq_abs σ]
  exact pow_lt_pow_left₀ hσ (norm_nonneg ξ) two_ne_zero

/-- For timelike `(σ, ξ)`, that is `‖ξ‖ < |σ|`, the boost is an isometry of the Minkowski
form. -/
theorem isIsometry_minkowskiBoost {σ : ℝ} {ξ : E} (hσ : ‖ξ‖ < |σ|) :
    TauCeti.BilinForm.IsIsometry (minkowskiForm E) (minkowskiBoost σ ξ) := by
  refine TauCeti.BilinForm.isIsometry_iff.2 fun p q ↦ ?_
  have hpos := sq_sub_sq_norm_pos_of_lt_abs hσ
  have hs : 0 < √(σ ^ 2 - ‖ξ‖ ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : √(σ ^ 2 - ‖ξ‖ ^ 2) ^ 2 = σ ^ 2 - ‖ξ‖ ^ 2 := Real.sq_sqrt hpos.le
  simp only [minkowskiBoost_apply, minkowskiForm_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm ξ,
    RCLike.conj_to_real]
  generalize √(σ ^ 2 - ‖ξ‖ ^ 2) = s at hs hsq ⊢
  have hξ : ‖ξ‖ ^ 2 = σ ^ 2 - s ^ 2 := by linarith
  rcases eq_or_ne (σ + s) 0 with hσs | hσs
  · -- `σ + s = 0` forces `ξ = 0`, and the boost is the time reversal `(t, x) ↦ (-t, x)`.
    have hξ0 : ξ = 0 := by
      rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, hξ, show σ = -s by linarith]
      ring
    subst hξ0
    have hσ2 : σ ^ 2 = s ^ 2 := by
      rw [norm_zero] at hξ
      linarith
    simp only [inner_zero_left, norm_zero, add_zero, mul_zero, zero_div]
    field_simp
    linear_combination (-(p.1 * q.1)) * hσ2
  rw [hξ]
  field_simp
  ring

/-- For timelike `(σ, ξ)`, that is `‖ξ‖ < |σ|`, the boost carries `(√(σ² - ‖ξ‖²), 0)` to
`(σ, ξ)`. -/
theorem minkowskiBoost_apply_sqrt_sub_sq_zero {σ : ℝ} {ξ : E} (hσ : ‖ξ‖ < |σ|) :
    minkowskiBoost σ ξ (√(σ ^ 2 - ‖ξ‖ ^ 2), 0) = (σ, ξ) := by
  have hpos := sq_sub_sq_norm_pos_of_lt_abs hσ
  have hs : √(σ ^ 2 - ‖ξ‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  simp [minkowskiBoost_apply, hs]

variable [FiniteDimensional ℝ E]

/-- For `σ > ‖ξ‖` and finite-dimensional `E`, the boost `TauCeti.minkowskiBoost σ ξ` as an
orthochronous isometry of the Minkowski form: it preserves the future cone of `(1, 0)`. -/
def orthochronousMinkowskiBoost {σ : ℝ} {ξ : E} (hσ : ‖ξ‖ < σ) :
    (minkowskiForm E).orthochronousSubgroup ((1 : ℝ), (0 : E)) :=
  ⟨(isIsometry_minkowskiBoost (hσ.trans_le (le_abs_self σ))).toIsometryGroup
      (LinearMap.separatingLeft_iff_ker_eq_bot.2 ker_minkowskiForm), by
    have hv : (minkowskiForm E).IsTimelike ((1 : ℝ), (0 : E)) := by
      rw [Prod.isTimelike_minkowskiForm_iff]
      simp
    have hσ0 : 0 < σ := (norm_nonneg ξ).trans_lt hσ
    have hs : 0 < √(σ ^ 2 - ‖ξ‖ ^ 2) :=
      Real.sqrt_pos.2 (sq_sub_sq_norm_pos_of_lt_abs (hσ.trans_le (le_abs_self σ)))
    rw [isLorentzian_minkowskiForm.mem_orthochronousSubgroup_iff_apply_neg hv,
      TauCeti.BilinForm.IsIsometry.toIsometryGroup_apply]
    simp only [minkowskiForm_apply, minkowskiBoost_apply, inner_zero_left, inner_zero_right,
      add_zero, mul_one, one_mul]
    linarith [div_pos hσ0 hs]⟩

/-- The orthochronous isometry `TauCeti.orthochronousMinkowskiBoost hσ` acts as the boost
`TauCeti.minkowskiBoost σ ξ`. -/
@[simp]
theorem orthochronousMinkowskiBoost_apply {σ : ℝ} {ξ : E} (hσ : ‖ξ‖ < σ) (p : ℝ × E) :
    ((orthochronousMinkowskiBoost hσ : (minkowskiForm E).isometryGroup) :
      (ℝ × E) ≃ₗ[ℝ] (ℝ × E)) p = minkowskiBoost σ ξ p :=
  TauCeti.BilinForm.IsIsometry.toIsometryGroup_apply _ _ p

end TauCeti
