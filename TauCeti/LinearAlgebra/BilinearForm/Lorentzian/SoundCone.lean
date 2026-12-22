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
import TauCeti.LinearAlgebra.BilinearForm.NullHyperplane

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

* `LinearMap.BilinForm.det_toMatrix_acousticalForm_innerₗ`: the Gram determinant `-c²`.
* `LinearMap.BilinForm.isCausal_acousticalForm_innerₗ_iff`: the causal vectors.
* `LinearMap.BilinForm.forall_isCausal_acousticalForm_nonneg_iff`: the future causal covectors.
* `LinearMap.BilinForm.dualForm_acousticalForm_apply_self`: the inverse square of a covector.
* `LinearMap.BilinForm.isTimelike_dualForm_acousticalForm_and_pos_iff`: the future timelike
  covectors.
* `LinearMap.BilinForm.forall_isSpacelike_ker_acousticalForm_iff`,
  `LinearMap.BilinForm.not_nondegenerate_restrict_ker_acousticalForm_iff` and
  `LinearMap.BilinForm.exists_isTimelike_ker_acousticalForm_iff`: the causal character of `ker ζ`.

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

/-- In the basis of `ℝ × E` made of `(1, 0)` and an orthonormal basis of `E`, the Gram determinant
of the acoustical form is `-c²`. -/
theorem det_toMatrix_acousticalForm_innerₗ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (c : ℝ) (v : E) :
    (toMatrix ((Basis.singleton Unit ℝ).prod b.toBasis) (acousticalForm (innerₗ E) c v)).det =
      -c ^ 2 := by
  have : toMatrix b.toBasis (innerₗ E) = 1 := by
    ext i j
    simp [toMatrix_apply, Matrix.one_apply, b.inner_eq_ite]
  rw [det_toMatrix_acousticalForm, this, Matrix.det_one, mul_one]

/-- The volume density `√(-det g)` of the acoustical form is the speed `c`. -/
theorem sqrt_neg_det_toMatrix_acousticalForm_innerₗ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (hc : 0 ≤ c) (v : E) :
    √(-(toMatrix ((Basis.singleton Unit ℝ).prod b.toBasis)
      (acousticalForm (innerₗ E) c v)).det) = c := by
  rw [det_toMatrix_acousticalForm_innerₗ, neg_neg, Real.sqrt_sq hc]

/-- The square of a vector for the acoustical form is `-(c a)² + |X - a v|²`. -/
theorem acousticalForm_innerₗ_apply_self (p : ℝ × E) :
    acousticalForm (innerₗ E) c v p p = -(c * p.1) ^ 2 + ‖p.2 - p.1 • v‖ ^ 2 := by
  rw [acousticalForm_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq]
  ring

/-- **The sound cone.** A nonzero vector `(a, X)` is causal for the acoustical form exactly when
`|X - a v| ≤ c |a|`. -/
theorem isCausal_acousticalForm_innerₗ_iff (hc : 0 ≤ c) (p : ℝ × E) :
    (acousticalForm (innerₗ E) c v).IsCausal p ↔ p ≠ 0 ∧ ‖p.2 - p.1 • v‖ ≤ c * |p.1| := by
  have h : ‖p.2 - p.1 • v‖ ≤ c * |p.1| ↔ acousticalForm (innerₗ E) c v p p ≤ 0 := by
    rw [acousticalForm_innerₗ_apply_self, neg_add_nonpos_iff, sq_le_sq, abs_norm, abs_mul,
      abs_of_nonneg hc]
  rw [h, isCausal_iff, and_comm]

/-- For `c ≠ 0`, a vector pairs negatively with the material direction `(1, v)` exactly when its
time component is positive. -/
theorem acousticalForm_mk_one_velocity_neg_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {h : LinearMap.BilinForm ℝ V} {v : V} (hc : c ≠ 0) (p : ℝ × V) :
    h.acousticalForm c v (1, v) p < 0 ↔ 0 < p.1 := by
  rw [acousticalForm_apply_mk_one_velocity_left, neg_lt_zero,
    mul_pos_iff_of_pos_left (by positivity)]

/-- A covector splits along the material direction: `ζ (a, X) = a ζ (1, v) + ζ' (X - a v)`. -/
private theorem apply_eq_mul_add_comp_inr (ζ : (ℝ × E) →L[ℝ] ℝ) (v : E) (p : ℝ × E) :
    ζ p = p.1 * ζ (1, v) + ζ.comp (.inr ℝ ℝ E) (p.2 - p.1 • v) := by
  rw [← smul_eq_mul, ← map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ← map_add]
  simp

/-- **Future causal covectors.** For `c > 0`, a covector is nonnegative on every causal vector with
positive time component exactly when `c |ζ'| ≤ ζ (1, v)`. -/
theorem forall_isCausal_acousticalForm_nonneg_iff (hc : 0 < c) (ζ : (ℝ × E) →L[ℝ] ℝ) :
    (∀ p, (acousticalForm (innerₗ E) c v).IsCausal p → 0 < p.1 → 0 ≤ ζ p) ↔
      c * ‖ζ.comp (.inr ℝ ℝ E)‖ ≤ ζ (1, v) := by
  constructor
  · intro h
    -- Test on the vectors `(1, v + c y)` with `|y| = 1`.
    have hy (y : E) (hy : ‖y‖ ≤ 1) : -(c * ζ.comp (.inr ℝ ℝ E) y) ≤ ζ (1, v) := by
      have := h (1, v + c • y) ((isCausal_acousticalForm_innerₗ_iff hc.le _).2
        ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), by
          simpa [norm_smul, abs_of_pos hc] using mul_le_of_le_one_right hc.le hy⟩) one_pos
      rw [apply_eq_mul_add_comp_inr ζ v] at this
      simp only [one_mul, one_smul, add_sub_cancel_left, map_smul, smul_eq_mul] at this
      linarith
    have h₀ : 0 ≤ ζ (1, v) := by
      have := hy 0 (by simp)
      rwa [map_zero, mul_zero, neg_zero] at this
    rw [← le_div_iff₀' hc]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun y hy₁ ↦ ?_
    have h₁ := hy y hy₁.le
    have h₂ := hy (-y) (by rw [norm_neg, hy₁])
    rw [map_neg] at h₂
    rw [Real.norm_eq_abs, abs_le, neg_le, le_div_iff₀' hc,
      le_div_iff₀' hc]
    constructor <;> linarith
  · intro h p hp hp₁
    have hp₂ := ((isCausal_acousticalForm_innerₗ_iff hc.le p).1 hp).2
    rw [abs_of_pos hp₁] at hp₂
    rw [apply_eq_mul_add_comp_inr ζ v]
    have h₁ := (ζ.comp (.inr ℝ ℝ E)).le_opNorm (p.2 - p.1 • v)
    have h₂ := mul_le_mul_of_nonneg_left hp₂ (norm_nonneg (ζ.comp (.inr ℝ ℝ E)))
    have h₃ := mul_le_mul_of_nonneg_left h hp₁.le
    have h₄ := (abs_le.1 (Real.norm_eq_abs _ ▸ h₁)).1
    nlinarith

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The acoustical form of nonzero speed over an inner product space is Lorentzian. -/
theorem isLorentzian_acousticalForm_innerₗ (hc : c ≠ 0) (v : E) :
    (acousticalForm (innerₗ E) c v).IsLorentzian :=
  isLorentzian_acousticalForm_iff.2 ⟨hc, TauCeti.isSymm_innerₗ, fun X hX ↦ by
    simpa using pow_pos (norm_pos_iff.2 hX) 2⟩

/-- The inverse square of a covector on an inner product space is the square of its norm. -/
private theorem inner_toDual_symm_self (ξ : Dual ℝ E) (η : E →L[ℝ] ℝ) (hη : (η : E →ₗ[ℝ] ℝ) = ξ) :
    innerₗ E ((toDual (innerₗ E) TauCeti.nondegenerate_inner).symm ξ)
      ((toDual (innerₗ E) TauCeti.nondegenerate_inner).symm ξ) = ‖η‖ ^ 2 := by
  set x := (toDual (innerₗ E) TauCeti.nondegenerate_inner).symm ξ
  have hx : η = innerSL ℝ x := by
    ext y
    have : innerₗ E x y = ξ y := apply_toDual_symm_apply ξ y
    rw [innerSL_apply_apply, ← innerₗ_apply_apply, this, ← hη]
    rfl
  rw [hx, innerSL_apply_norm, innerₗ_apply_apply, real_inner_self_eq_norm_sq]

/-- **The inverse square of a covector.** The inverse acoustical form takes the value
`g⁻¹(ζ, ζ) = -c⁻² ζ (1, v)² + |ζ'|²` on a covector `ζ` with spatial part `ζ'`. -/
theorem dualForm_acousticalForm_apply_self (hc : c ≠ 0) (ζ : (ℝ × E) →L[ℝ] ℝ) :
    (acousticalForm (innerₗ E) c v).dualForm
        (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc) ζ ζ =
      -(ζ (1, v) ^ 2 / c ^ 2) + ‖ζ.comp (.inr ℝ ℝ E)‖ ^ 2 := by
  rw [dualForm_apply, acousticalForm_toDual_symm_toDual_symm TauCeti.nondegenerate_inner hc,
    inner_toDual_symm_self ((ζ : (ℝ × E) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.inr ℝ ℝ E) (ζ.comp (.inr ℝ ℝ E)) rfl,
    sq (ζ (1, v)), ContinuousLinearMap.coe_coe]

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

/-- The time differential `dt` is future timelike. -/
theorem isTimelike_dualForm_acousticalForm_fst (hc : 0 < c) (v : E) :
    ((acousticalForm (innerₗ E) c v).dualForm
          (nondegenerate_acousticalForm TauCeti.nondegenerate_inner hc.ne')).IsTimelike
        (ContinuousLinearMap.fst ℝ ℝ E) ∧ 0 < ContinuousLinearMap.fst ℝ ℝ E (1, v) := by
  rw [isTimelike_dualForm_acousticalForm_and_pos_iff hc]
  simp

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

/-- In space dimension at least two every hyperplane contains a vector of positive square. In
particular the acoustical form is indefinite on every timelike hyperplane. -/
theorem exists_ker_acousticalForm_pos (hE : 2 ≤ finrank ℝ E) (ζ : (ℝ × E) →L[ℝ] ℝ) (c : ℝ) (v : E) :
    ∃ p, ζ p = 0 ∧ 0 < acousticalForm (innerₗ E) c v p p := by
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (ζ.comp (.inr ℝ ℝ E) : E →ₗ[ℝ] ℝ))
      (by rw [finrank_self]; omega))
  refine ⟨(0, x), by simpa using hx, ?_⟩
  rw [acousticalForm_innerₗ_apply_self]
  simpa using pow_pos (norm_pos_iff.2 hx₀) 2

/-- In space dimension one the acoustical form is negative definite on every timelike hyperplane:
such a hyperplane is a line. -/
theorem acousticalForm_neg_of_mem_ker (hE : finrank ℝ E = 1) {ζ : (ℝ × E) →L[ℝ] ℝ} (hζ : ζ ≠ 0)
    {p q : ℝ × E} (hp : ζ p = 0) (hpt : (acousticalForm (innerₗ E) c v).IsTimelike p)
    (hq : ζ q = 0) (hq₀ : q ≠ 0) : acousticalForm (innerₗ E) c v q q < 0 := by
  have hζ' : (ζ : (ℝ × E) →ₗ[ℝ] ℝ) ≠ 0 :=
    fun h ↦ hζ (ContinuousLinearMap.coe_injective h)
  have hker : finrank ℝ (LinearMap.ker (ζ : (ℝ × E) →ₗ[ℝ] ℝ)) = 1 := by
    have := (ζ : (ℝ × E) →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
    rw [Module.Dual.range_eq_top_of_ne_zero hζ', finrank_top, finrank_prod, finrank_self,
      hE] at this
    omega
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hker (x := ⟨p, hp⟩)
    (fun h ↦ hpt.ne_zero (congrArg Subtype.val h)) ⟨q, hq⟩
  obtain rfl : a • p = q := congrArg Subtype.val ha
  have ha₀ : a ≠ 0 := fun h ↦ hq₀ (by rw [h, zero_smul])
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact mul_neg_of_pos_of_neg (mul_self_pos.2 ha₀) (isTimelike_iff.1 hpt)

end FiniteDimensional

end InnerProductSpace

end LinearMap.BilinForm
