/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Form
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Acoustical
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Subspace
import TauCeti.LinearAlgebra.BilinearForm.Null.Hyperplane
import TauCeti.LinearAlgebra.Prod

/-!
# Sound cones and characteristic covectors of an acoustical form

Let `g = -c² dt² + |dx - v dt|²` be the acoustical form of speed `c > 0` and velocity `v` over the
inner product of a real inner product space `E`. A nonzero vector `(a, X)` is causal exactly when
`|X - a v| ≤ c |a|`. A covector `ζ` with spatial part `ζ'` has inverse square
`g⁻¹(ζ, ζ) = -c⁻² ζ (1, v)² + |ζ'|²`, where `(1, v)` is the material direction `∂ₜ + v`. Hence:

* `ζ` is nonnegative on the causal vectors with positive time component exactly when
  `c |ζ'| ≤ ζ (1, v)`;
* `ζ` is `g⁻¹`-timelike with `0 < ζ (1, v)` exactly when `c |ζ'| < ζ (1, v)`;
* for `ζ ≠ 0`, the hyperplane `ker ζ` is spacelike, null or timelike according as `|ζ (1, v)|` is
  greater than, equal to or less than `c |ζ'|`.

A hyperplane is *timelike* when it contains a timelike vector. The form is indefinite on a timelike
hyperplane when `dim E ≥ 2`, and negative definite on it when `dim E = 1`.

## Main declarations

* `LinearMap.BilinForm.isCausal_acousticalForm_innerₗ_iff`: the causal vectors.
* `LinearMap.BilinForm.forall_isCausal_acousticalForm_nonneg_iff`: the future causal covectors.
* `LinearMap.BilinForm.dualForm_acousticalForm_apply_self`: the inverse square of a covector.
* `LinearMap.BilinForm.isTimelike_dualForm_acousticalForm_and_pos_iff`: the future timelike
  covectors.
* `LinearMap.BilinForm.isSpacelike_dualForm_acousticalForm_of_apply_eq_zero`: the covectors that
  annihilate the material direction are spacelike.
* `LinearMap.BilinForm.forall_isSpacelike_ker_acousticalForm_iff`,
  `LinearMap.BilinForm.not_nondegenerate_restrict_ker_acousticalForm_iff` and
  `LinearMap.BilinForm.exists_isTimelike_ker_acousticalForm_iff`: the causal character of `ker ζ`.
* `LinearMap.BilinForm.exists_ker_acousticalForm_apply_self_pos_of_two_le_finrank` and
  `LinearMap.BilinForm.acousticalForm_apply_self_neg_of_finrank_eq_one`: the form takes a positive
  value on every hyperplane when `dim E ≥ 2`, and is negative definite on the timelike ones when
  `dim E = 1`.

## References

* D. Christodoulou, S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9 (2014), Chapter 1.
-/

public section

open Module
open scoped InnerProductSpace

namespace LinearMap.BilinForm

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ} {v : E}

/-- **The sound cone.** A nonzero vector `(a, X)` is causal for the acoustical form exactly when
`|X - a v| ≤ c |a|`. -/
theorem isCausal_acousticalForm_innerₗ_iff (hc : 0 ≤ c) (p : ℝ × E) :
    (acousticalForm (innerₗ E) c v).IsCausal p ↔ p ≠ 0 ∧ ‖p.2 - p.1 • v‖ ≤ c * |p.1| := by
  have h : ‖p.2 - p.1 • v‖ ≤ c * |p.1| ↔ acousticalForm (innerₗ E) c v p p ≤ 0 := by
    rw [acousticalForm_innerₗ_apply_self, neg_add_nonpos_iff, sq_le_sq, abs_norm, abs_mul,
      abs_of_nonneg hc]
  rw [h, isCausal_iff, and_comm]

/-- **Future causal covectors.** For `c ≥ 0`, a covector is nonnegative on every causal vector with
positive time component exactly when `c |ζ'| ≤ ζ (1, v)`. -/
theorem forall_isCausal_acousticalForm_nonneg_iff (hc : 0 ≤ c) (ζ : (ℝ × E) →L[ℝ] ℝ) :
    (∀ p, (acousticalForm (innerₗ E) c v).IsCausal p → 0 < p.1 → 0 ≤ ζ p) ↔
      c * ‖ζ.comp (.inr ℝ ℝ E)‖ ≤ ζ (1, v) := by
  -- Split `ζ` along the material direction `(1, v)`.
  have hζ (p : ℝ × E) : ζ p = p.1 * ζ (1, v) + ζ.comp (.inr ℝ ℝ E) (p.2 - p.1 • v) := by
    rw [LinearMap.map_eq_fst_smul_add ζ v, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
  constructor
  · intro h
    -- Test on the vectors `(1, v + c y)` with `|y| = 1`.
    have hy (y : E) (hy : ‖y‖ ≤ 1) : -(c * ζ.comp (.inr ℝ ℝ E) y) ≤ ζ (1, v) := by
      have := h (1, v + c • y) ((isCausal_acousticalForm_innerₗ_iff hc _).2
        ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), by
          simpa [norm_smul, abs_of_nonneg hc] using mul_le_of_le_one_right hc hy⟩) one_pos
      rw [hζ] at this
      simp only [one_mul, one_smul, add_sub_cancel_left, map_smul, smul_eq_mul] at this
      linarith
    have h₀ : 0 ≤ ζ (1, v) := by
      have := hy 0 (by simp)
      rwa [map_zero, mul_zero, neg_zero] at this
    obtain rfl | hc := hc.eq_or_lt
    · rwa [zero_mul]
    rw [← le_div_iff₀' hc]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun y hy₁ ↦ ?_
    have h₁ := hy y hy₁.le
    have h₂ := hy (-y) (by rw [norm_neg, hy₁])
    rw [map_neg] at h₂
    rw [Real.norm_eq_abs, abs_le, neg_le, le_div_iff₀' hc,
      le_div_iff₀' hc]
    constructor <;> linarith
  · intro h p hp hp₁
    have hp₂ := ((isCausal_acousticalForm_innerₗ_iff hc p).1 hp).2
    rw [abs_of_pos hp₁] at hp₂
    rw [hζ]
    have h₁ := (ζ.comp (.inr ℝ ℝ E)).le_opNorm (p.2 - p.1 • v)
    have h₂ := mul_le_mul_of_nonneg_left hp₂ (norm_nonneg (ζ.comp (.inr ℝ ℝ E)))
    have h₃ := mul_le_mul_of_nonneg_left h hp₁.le
    have h₄ := (abs_le.1 (Real.norm_eq_abs _ ▸ h₁)).1
    nlinarith

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **The inverse square of a covector.** The inverse acoustical form takes the value
`g⁻¹(ζ, ζ) = -c⁻² ζ (1, v)² + |ζ'|²` on a covector `ζ` with spatial part `ζ'`. -/
theorem dualForm_acousticalForm_apply_self (hc : c ≠ 0) (ζ : (ℝ × E) →L[ℝ] ℝ) :
    (acousticalForm (innerₗ E) c v).dualForm
        (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc) ζ ζ =
      -(ζ (1, v) ^ 2 / c ^ 2) + ‖ζ.comp (.inr ℝ ℝ E)‖ ^ 2 := by
  rw [dualForm_apply, acousticalForm_toDual_symm_toDual_symm TauCeti.nondegenerate_inner hc,
    ← ContinuousLinearMap.coe_inr, ← ContinuousLinearMap.toLinearMap_comp,
    TauCeti.innerₗ_toDual_symm_toDual_symm, sq (ζ (1, v)), ContinuousLinearMap.coe_coe]

/-- The sign of the inverse square of a covector is that of `c |ζ'| - |ζ (1, v)|`. -/
private theorem dualForm_acousticalForm_mul_sq (hc : 0 < c) (ζ : (ℝ × E) →L[ℝ] ℝ) :
    (acousticalForm (innerₗ E) c v).dualForm
        (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc.ne') ζ ζ * c ^ 2 =
      (c * ‖ζ.comp (.inr ℝ ℝ E)‖) ^ 2 - |ζ (1, v)| ^ 2 := by
  rw [dualForm_acousticalForm_apply_self hc.ne', sq_abs]
  field_simp
  ring

/-- A covector is timelike for the inverse acoustical form exactly when `c |ζ'| < |ζ (1, v)|`. -/
theorem isTimelike_dualForm_acousticalForm_iff (hc : 0 < c) (ζ : (ℝ × E) →L[ℝ] ℝ) :
    ((acousticalForm (innerₗ E) c v).dualForm
        (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc.ne')).IsTimelike ζ ↔
      c * ‖ζ.comp (.inr ℝ ℝ E)‖ < |ζ (1, v)| := by
  have h := dualForm_acousticalForm_mul_sq (v := v) hc ζ
  have ha : 0 < c ^ 2 := by positivity
  rw [isTimelike_iff, ← mul_lt_mul_iff_left₀ ha, zero_mul, h, sub_neg,
    sq_lt_sq₀ (by positivity) (abs_nonneg _)]

/-- A nonzero covector is null for the inverse acoustical form exactly when
`|ζ (1, v)| = c |ζ'|`. -/
theorem isNull_dualForm_acousticalForm_iff (hc : 0 < c) {ζ : (ℝ × E) →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    ((acousticalForm (innerₗ E) c v).dualForm
        (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc.ne')).IsNull ζ ↔
      |ζ (1, v)| = c * ‖ζ.comp (.inr ℝ ℝ E)‖ := by
  have h := dualForm_acousticalForm_mul_sq (v := v) hc ζ
  have ha : 0 < c ^ 2 := by positivity
  have hζ' : (ζ : (ℝ × E) →ₗ[ℝ] ℝ) ≠ 0 :=
    fun h ↦ hζ (ContinuousLinearMap.coe_injective h)
  rw [isNull_iff, and_iff_left hζ', ← mul_eq_zero_iff_right ha.ne', h, sub_eq_zero,
    sq_eq_sq₀ (by positivity) (abs_nonneg _), eq_comm]

/-- A covector that annihilates the material direction `(1, v)` is spacelike for the inverse
acoustical form. -/
theorem isSpacelike_dualForm_acousticalForm_of_apply_eq_zero (hc : c ≠ 0) {ζ : (ℝ × E) →L[ℝ] ℝ}
    (hζ : ζ (1, v) = 0) :
    ((acousticalForm (innerₗ E) c v).dualForm
      (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc)).IsSpacelike ζ := by
  refine isSpacelike_iff.2 (or_iff_not_imp_right.2 fun hζ₀ ↦ ?_)
  rw [dualForm_acousticalForm_apply_self hc, hζ, zero_pow two_ne_zero, zero_div, neg_zero, zero_add]
  refine pow_pos (norm_pos_iff.2 fun h ↦ hζ₀ (LinearMap.ext fun p ↦ ?_)) 2
  rw [ContinuousLinearMap.coe_coe, LinearMap.map_eq_fst_smul_add ζ v, hζ, smul_zero, zero_add]
  simpa using congrArg (· (p.2 - p.1 • v)) h

/-- **Future timelike covectors.** A covector is timelike for the inverse acoustical form and
positive on the material direction `(1, v)` exactly when `c |ζ'| < ζ (1, v)`. -/
theorem isTimelike_dualForm_acousticalForm_and_pos_iff (hc : 0 < c) (ζ : (ℝ × E) →L[ℝ] ℝ) :
    ((acousticalForm (innerₗ E) c v).dualForm
          (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc.ne')).IsTimelike ζ ∧
        0 < ζ (1, v) ↔
      c * ‖ζ.comp (.inr ℝ ℝ E)‖ < ζ (1, v) := by
  rw [isTimelike_dualForm_acousticalForm_iff hc]
  refine ⟨fun ⟨h, h₀⟩ ↦ by rwa [abs_of_pos h₀] at h, fun h ↦ ?_⟩
  have h₀ : 0 < ζ (1, v) := (by positivity : 0 ≤ c * ‖ζ.comp (.inr ℝ ℝ E)‖).trans_lt h
  exact ⟨by rwa [abs_of_pos h₀], h₀⟩

/-- The time differential `dt` is future timelike: it is timelike for the inverse acoustical form
and positive on the material direction `(1, v)`. -/
theorem isTimelike_dualForm_acousticalForm_fst_and_pos (hc : c ≠ 0) (v : E) :
    ((acousticalForm (innerₗ E) c v).dualForm
          (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc)).IsTimelike
        (ContinuousLinearMap.fst ℝ ℝ E) ∧ 0 < ContinuousLinearMap.fst ℝ ℝ E (1, v) := by
  rw [isTimelike_iff, dualForm_acousticalForm_apply_self hc]
  simpa using pow_pos (abs_pos.2 hc) 2

/-! ### The causal character of hyperplanes -/

/-- **Spacelike hyperplanes.** The hyperplane `ker ζ` consists of spacelike vectors exactly when
`c |ζ'| < |ζ (1, v)|`. -/
theorem forall_isSpacelike_ker_acousticalForm_iff (hc : 0 < c) (ζ : (ℝ × E) →L[ℝ] ℝ) :
    (∀ p, ζ p = 0 → (acousticalForm (innerₗ E) c v).IsSpacelike p) ↔
      c * ‖ζ.comp (.inr ℝ ℝ E)‖ < |ζ (1, v)| := by
  rw [← isTimelike_dualForm_acousticalForm_iff hc, isTimelike_iff, dualForm_apply]
  refine Iff.trans ?_ (((isLorentzian_acousticalForm_innerₗ hc.ne' v).forall_isSpacelike_ker_iff
    (ζ : (ℝ × E) →ₗ[ℝ] ℝ)).trans isTimelike_iff)
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- **Null hyperplanes.** For `ζ ≠ 0`, the acoustical form is degenerate on the hyperplane `ker ζ`
exactly when `|ζ (1, v)| = c |ζ'|`. -/
theorem not_nondegenerate_restrict_ker_acousticalForm_iff (hc : 0 < c) {ζ : (ℝ × E) →L[ℝ] ℝ}
    (hζ : ζ ≠ 0) :
    ¬((acousticalForm (innerₗ E) c v).restrict
        (LinearMap.ker (ζ : (ℝ × E) →ₗ[ℝ] ℝ))).Nondegenerate ↔
      |ζ (1, v)| = c * ‖ζ.comp (.inr ℝ ℝ E)‖ := by
  have hζ' : (ζ : (ℝ × E) →ₗ[ℝ] ℝ) ≠ 0 :=
    fun h ↦ hζ (ContinuousLinearMap.coe_injective h)
  have hg := isLorentzian_acousticalForm_innerₗ hc.ne' v
  rw [← isNull_dualForm_acousticalForm_iff hc hζ, isNull_iff, and_iff_left hζ', dualForm_apply,
    restrict_ker_nondegenerate_iff hg.nondegenerate hg.isSymm.isRefl hζ', not_not]

/-- **Timelike hyperplanes.** For `ζ ≠ 0`, the hyperplane `ker ζ` contains a timelike vector exactly
when `|ζ (1, v)| < c |ζ'|`. -/
theorem exists_isTimelike_ker_acousticalForm_iff (hc : 0 < c) {ζ : (ℝ × E) →L[ℝ] ℝ} (hζ : ζ ≠ 0) :
    (∃ p, ζ p = 0 ∧ (acousticalForm (innerₗ E) c v).IsTimelike p) ↔
      |ζ (1, v)| < c * ‖ζ.comp (.inr ℝ ℝ E)‖ := by
  have hζ' : (ζ : (ℝ × E) →ₗ[ℝ] ℝ) ≠ 0 :=
    fun h ↦ hζ (ContinuousLinearMap.coe_injective h)
  have hg := isLorentzian_acousticalForm_innerₗ hc.ne' v
  have h := dualForm_acousticalForm_mul_sq (v := v) hc ζ
  have ha : 0 < c ^ 2 := by positivity
  refine (hg.exists_isTimelike_ker_iff hζ').trans ?_
  rw [← dualForm_apply hg.nondegenerate, ← mul_pos_iff_of_pos_right ha, h, sub_pos,
    sq_lt_sq₀ (abs_nonneg _) (by positivity)]

end FiniteDimensional

/-- In space dimension at least two every hyperplane contains a vector of positive square. In
particular the acoustical form is indefinite on every timelike hyperplane. -/
theorem exists_ker_acousticalForm_apply_self_pos_of_two_le_finrank (hE : 2 ≤ finrank ℝ E)
    (ζ : (ℝ × E) →L[ℝ] ℝ) (c : ℝ) (v : E) :
    ∃ p, ζ p = 0 ∧ 0 < acousticalForm (innerₗ E) c v p p := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (ζ.comp (.inr ℝ ℝ E) : E →ₗ[ℝ] ℝ))
      (by rw [finrank_self]; omega))
  refine ⟨(0, x), by simpa using hx, ?_⟩
  rw [acousticalForm_innerₗ_apply_self]
  simpa using pow_pos (norm_pos_iff.2 hx₀) 2

/-- In space dimension one the acoustical form is negative definite on every timelike hyperplane:
such a hyperplane is a line. -/
theorem acousticalForm_apply_self_neg_of_finrank_eq_one (hE : finrank ℝ E = 1)
    {ζ : (ℝ × E) →L[ℝ] ℝ} (hζ : ζ ≠ 0) {p q : ℝ × E} (hp : ζ p = 0)
    (hpt : (acousticalForm (innerₗ E) c v).IsTimelike p) (hq : ζ q = 0) (hq₀ : q ≠ 0) :
    acousticalForm (innerₗ E) c v q q < 0 := by
  have hζ' : (ζ : (ℝ × E) →ₗ[ℝ] ℝ) ≠ 0 :=
    fun h ↦ hζ (ContinuousLinearMap.coe_injective h)
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hker : finrank ℝ (LinearMap.ker (ζ : (ℝ × E) →ₗ[ℝ] ℝ)) = 1 := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hζ'
    rw [finrank_prod, finrank_self, hE] at this
    omega
  exact isTimelike_iff.1 (hpt.of_finrank_eq_one hker hp hq hq₀)

end InnerProductSpace

end LinearMap.BilinForm
