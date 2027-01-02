/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Ring.Units

/-!
# The pushforward Beltrami coefficient of a real-linear endomorphism

Let `M` be a real-linear endomorphism of a complex normed space, with complex-linear part `P` and
complex-antilinear part `A`. If `P` is invertible, then the images `Z = M ∘ u` of holomorphic curves
`u` satisfy the Beltrami equation `∂bar Z = D (∂ Z)` with the operator coefficient `D = A ∘ P⁻¹`,
the **pushforward Beltrami coefficient** of `M` (`ContinuousLinearMap.pushforwardBeltramiCoeff`).
When `M` is invertible too, these are the curves which are holomorphic for the complex structure
pushed forward by `M`.

An endomorphism `M` of a complex inner product space which preserves the symplectic form
`Im ⟪·, ·⟫` satisfies `‖P⁻¹ w‖² = ‖w‖² - ‖D w‖²` when `P` is invertible, as it is in finite
dimension. So its coefficient has norm less than one, and the Beltrami equation is elliptic.

## Main declarations

* `ContinuousLinearMap.pushforwardBeltramiCoeff`: the coefficient `A ∘ P⁻¹`, characterized by
  `D (P v) = A v` when `P` is a unit
  (`ContinuousLinearMap.pushforwardBeltramiCoeff_apply_complexLinearPart`) and equal to `0`
  otherwise (`ContinuousLinearMap.pushforwardBeltramiCoeff_of_not_isUnit`). The characterization
  determines it (`ContinuousLinearMap.eq_pushforwardBeltramiCoeff_iff`).
* `ContinuousLinearMap.pushforwardBeltramiCoeff_apply_smul` and
  `ContinuousLinearMap.pushforwardBeltramiCoeff_restrictScalars`: the coefficient is
  complex-antilinear, and `0` for a complex-linear map.
* `ContinuousLinearMap.pushforwardBeltramiCoeff_comp_restrictScalars` and
  `ContinuousLinearMap.pushforwardBeltramiCoeff_restrictScalars_comp`: it does not change when a
  complex-linear unit is composed on the right, and is conjugated by a complex-linear unit composed
  on the left.
* `ContinuousLinearMap.wirtingerPartsCLM_pushforwardBeltramiCoeff`: the Beltrami equation. When `P`
  is a unit, the real-linear maps `ℂ → E` with parts `w` and `D w` are the composites of `M` with
  complex-linear maps.
* `ContinuousLinearMap.continuousAt_pushforwardBeltramiCoeff`: on a complete space it depends
  continuously on `M` wherever `P` is a unit.
* `ContinuousLinearMap.norm_sq_ringInverse_complexLinearPart_apply` and
  `ContinuousLinearMap.norm_pushforwardBeltramiCoeff_lt_one`: for an endomorphism preserving
  `Im ⟪·, ·⟫`, the identity `‖P⁻¹ w‖² = ‖w‖² - ‖D w‖²` when `P` is a unit, and the bound `‖D‖ < 1`.

## References

* A. Sukhov and A. Tumanov, *Gromov's non-squeezing theorem and Beltrami type equation*,
  arXiv:1306.5489.
-/

public noncomputable section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **pushforward Beltrami coefficient** `D = A ∘ P⁻¹` of a real-linear endomorphism `M` with
complex-linear part `P` and complex-antilinear part `A`. When `P` is not invertible, the value is
`0`. When `P` is invertible, the images `M ∘ u` of holomorphic curves `u` satisfy the Beltrami
equation `∂bar (M ∘ u) = D (∂ (M ∘ u))`.

This is not the complex dilatation `P⁻¹ ∘ A` of `M`. For `M z = a z + b conj z` on `ℂ` the
pushforward coefficient is `w ↦ (b / conj a) conj w` if `a ≠ 0`, while the dilatation
`LinearMap.beltramiCoeff` is `b / a` if `M` has positive determinant, that is, if `|b| < |a|`. -/
def pushforwardBeltramiCoeff (M : E →L[ℝ] E) : E →L[ℝ] E :=
  (complexAntilinearPartL M).comp ((Ring.inverse M.complexLinearPart).restrictScalars ℝ)

/-- The pushforward Beltrami coefficient sends `w` to `A (P⁻¹ w)`. -/
theorem pushforwardBeltramiCoeff_apply (M : E →L[ℝ] E) (w : E) :
    pushforwardBeltramiCoeff M w =
      M.complexAntilinearPart (Ring.inverse M.complexLinearPart w) := by
  simp [pushforwardBeltramiCoeff]

/-- The pushforward Beltrami coefficient is complex-antilinear. -/
@[simp]
theorem pushforwardBeltramiCoeff_apply_smul (M : E →L[ℝ] E) (c : ℂ) (w : E) :
    pushforwardBeltramiCoeff M (c • w) = (starRingEnd ℂ) c • pushforwardBeltramiCoeff M w := by
  simp only [pushforwardBeltramiCoeff_apply, map_smul, map_smulₛₗ]

/-- The pushforward Beltrami coefficient of a complex-linear map is `0`. -/
@[simp]
theorem pushforwardBeltramiCoeff_restrictScalars (L : E →L[ℂ] E) :
    pushforwardBeltramiCoeff (L.restrictScalars ℝ) = 0 := by
  ext w
  simp [pushforwardBeltramiCoeff_apply]

/-- When the complex-linear part `P` is a unit, the pushforward Beltrami coefficient `D` satisfies
`D (P v) = A v`, where `A` is the complex-antilinear part. The simp lemma is tried before `P v` is
expanded. -/
@[simp↓]
theorem pushforwardBeltramiCoeff_apply_complexLinearPart {M : E →L[ℝ] E}
    (hM : IsUnit M.complexLinearPart) (v : E) :
    pushforwardBeltramiCoeff M (M.complexLinearPart v) = M.complexAntilinearPart v := by
  rw [pushforwardBeltramiCoeff_apply, ringInverse_apply_apply hM]

/-- When the complex-linear part is not a unit, the pushforward Beltrami coefficient is `0`. -/
@[simp]
theorem pushforwardBeltramiCoeff_of_not_isUnit {M : E →L[ℝ] E} (hM : ¬IsUnit M.complexLinearPart) :
    pushforwardBeltramiCoeff M = 0 := by
  ext w
  simp [pushforwardBeltramiCoeff_apply, Ring.inverse_non_unit _ hM]

/-- When the complex-linear part `P` is a unit, the pushforward Beltrami coefficient is the only
real-linear map `D` with `D (P v) = A v` for all `v`, where `A` is the complex-antilinear part. -/
theorem eq_pushforwardBeltramiCoeff_iff {M D : E →L[ℝ] E}
    (hM : IsUnit M.complexLinearPart) :
    D = pushforwardBeltramiCoeff M ↔
      ∀ v, D (M.complexLinearPart v) = M.complexAntilinearPart v := by
  refine ⟨fun h v ↦ by rw [h, pushforwardBeltramiCoeff_apply_complexLinearPart hM], fun h ↦ ?_⟩
  ext w
  rw [pushforwardBeltramiCoeff_apply, ← h, apply_ringInverse_apply hM]

/-- Precomposing with a complex-linear unit does not change the pushforward Beltrami coefficient. -/
@[simp]
theorem pushforwardBeltramiCoeff_comp_restrictScalars (M : E →L[ℝ] E) {L : E →L[ℂ] E}
    (hL : IsUnit L) :
    pushforwardBeltramiCoeff (M.comp (L.restrictScalars ℝ)) = pushforwardBeltramiCoeff M := by
  have hP : IsUnit (M.comp (L.restrictScalars ℝ)).complexLinearPart ↔
      IsUnit M.complexLinearPart := by
    rw [complexLinearPart_comp_restrictScalars, ← mul_def, hL.mul_right_iff]
  by_cases hM : IsUnit M.complexLinearPart
  · refine ((eq_pushforwardBeltramiCoeff_iff (hP.2 hM)).2 fun v ↦ ?_).symm
    rw [complexLinearPart_comp_restrictScalars, complexAntilinearPart_comp_restrictScalars,
      comp_apply, comp_apply, pushforwardBeltramiCoeff_apply_complexLinearPart hM]
  · rw [pushforwardBeltramiCoeff_of_not_isUnit hM,
      pushforwardBeltramiCoeff_of_not_isUnit (hP.not.2 hM)]

/-- Postcomposing with a complex-linear unit `L` conjugates the pushforward Beltrami coefficient
by `L`. -/
@[simp]
theorem pushforwardBeltramiCoeff_restrictScalars_comp (M : E →L[ℝ] E) {L : E →L[ℂ] E}
    (hL : IsUnit L) :
    pushforwardBeltramiCoeff ((L.restrictScalars ℝ).comp M) =
      (L.restrictScalars ℝ).comp
        ((pushforwardBeltramiCoeff M).comp ((Ring.inverse L).restrictScalars ℝ)) := by
  have hP : IsUnit ((L.restrictScalars ℝ).comp M).complexLinearPart ↔
      IsUnit M.complexLinearPart := by
    rw [complexLinearPart_restrictScalars_comp, ← mul_def, hL.mul_left_iff]
  by_cases hM : IsUnit M.complexLinearPart
  · refine ((eq_pushforwardBeltramiCoeff_iff (hP.2 hM)).2 fun v ↦ ?_).symm
    rw [complexLinearPart_restrictScalars_comp, complexAntilinearPart_restrictScalars_comp]
    simp only [comp_apply, coe_restrictScalars', ringInverse_apply_apply hL]
    rw [pushforwardBeltramiCoeff_apply_complexLinearPart hM]
  · rw [pushforwardBeltramiCoeff_of_not_isUnit hM,
      pushforwardBeltramiCoeff_of_not_isUnit (hP.not.2 hM), zero_comp, comp_zero]

/-- When the complex-linear part `P` is a unit, the real-linear map `ℂ → E` with parts `∂ = w` and
`∂bar = D w`, where `D` is the pushforward Beltrami coefficient of `M`, is the composition of `M`
with the complex-linear map `v ↦ v • P⁻¹ w`. -/
theorem wirtingerPartsCLM_pushforwardBeltramiCoeff {M : E →L[ℝ] E}
    (hM : IsUnit M.complexLinearPart) (w : E) :
    TauCeti.wirtingerPartsCLM w (pushforwardBeltramiCoeff M w) =
      M.comp (TauCeti.wirtingerPartsCLM (Ring.inverse M.complexLinearPart w) 0) := by
  have hw := apply_ringInverse_apply hM w
  ext1 v
  rw [ContinuousLinearMap.comp_apply, TauCeti.wirtingerPartsCLM_apply,
    TauCeti.wirtingerPartsCLM_apply, smul_zero, add_zero,
    ← complexLinearPart_add_complexAntilinearPart_apply M, map_smul, hw, map_smulₛₗ,
    pushforwardBeltramiCoeff_apply]

/-- On a complete space, the pushforward Beltrami coefficient depends continuously on the operator
at every real-linear endomorphism whose complex-linear part is a unit. -/
theorem continuousAt_pushforwardBeltramiCoeff [CompleteSpace E] {M : E →L[ℝ] E}
    (hM : IsUnit M.complexLinearPart) : ContinuousAt (pushforwardBeltramiCoeff (E := E)) M := by
  have h : pushforwardBeltramiCoeff (E := E) = fun N ↦ (complexAntilinearPartL N).comp
      (restrictScalarsL ℂ E E ℝ ℝ (Ring.inverse N.complexLinearPart)) := by
    ext N w
    simp [pushforwardBeltramiCoeff_apply]
  rw [h]
  exact complexAntilinearPartL.continuous.continuousAt.clm_comp
    ((restrictScalarsL ℂ E E ℝ ℝ).continuous.continuousAt.comp
      (continuous_complexLinearPart.continuousAt.ringInverse hM))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- For a real-linear endomorphism preserving `Im ⟪·, ·⟫`, whose complex-linear part `P` is a unit,
and its pushforward Beltrami coefficient `D`, `‖P⁻¹ w‖² = ‖w‖² - ‖D w‖²`. -/
theorem norm_sq_ringInverse_complexLinearPart_apply {Ψ : V →L[ℝ] V}
    (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) (hP : IsUnit Ψ.complexLinearPart) (w : V) :
    ‖Ring.inverse Ψ.complexLinearPart w‖ ^ 2 = ‖w‖ ^ 2 - ‖pushforwardBeltramiCoeff Ψ w‖ ^ 2 := by
  have := norm_sq_complexLinearPart_apply hΨ (Ring.inverse Ψ.complexLinearPart w)
  rw [apply_ringInverse_apply hP] at this
  rw [pushforwardBeltramiCoeff_apply]
  linarith

/-- The pushforward Beltrami coefficient of a real-linear endomorphism of a complex inner product
space preserving `Im ⟪·, ·⟫` has norm less than one. -/
theorem norm_pushforwardBeltramiCoeff_lt_one {Ψ : V →L[ℝ] V}
    (hΨ : ∀ x y, (⟪Ψ x, Ψ y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) : ‖pushforwardBeltramiCoeff Ψ‖ < 1 := by
  by_cases hP : IsUnit Ψ.complexLinearPart
  swap
  · simp [pushforwardBeltramiCoeff_of_not_isUnit hP]
  -- With `c = ‖P‖²`, `‖P⁻¹ w‖² ≥ ‖w‖² / (1 + c)`, so that `‖D w‖² ≤ (1 - 1 / (1 + c)) ‖w‖²`.
  set c := ‖Ψ.complexLinearPart‖ ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  set b := 1 - 1 / (1 + c)
  have hb1 : b < 1 := sub_lt_self _ (by positivity)
  have hb0 : 0 ≤ b := sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))
  refine lt_of_le_of_lt (opNorm_le_bound _ (Real.sqrt_nonneg b) fun w ↦ ?_)
    ((Real.sqrt_lt' one_pos).2 (by simpa using hb1))
  have h1 := norm_sq_ringInverse_complexLinearPart_apply hΨ hP w
  have h2 : ‖w‖ ^ 2 ≤ c * ‖Ring.inverse Ψ.complexLinearPart w‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
    simpa [apply_ringInverse_apply hP] using
      Ψ.complexLinearPart.le_opNorm (Ring.inverse Ψ.complexLinearPart w)
  have h3 : ‖w‖ ^ 2 / (1 + c) ≤ ‖Ring.inverse Ψ.complexLinearPart w‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖Ring.inverse Ψ.complexLinearPart w‖]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hb0]
  have : b * ‖w‖ ^ 2 = ‖w‖ ^ 2 - ‖w‖ ^ 2 / (1 + c) := by ring
  linarith

end ContinuousLinearMap
