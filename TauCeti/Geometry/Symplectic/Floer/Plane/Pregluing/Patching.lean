/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# The uniform estimate of the formal adjoint along a PSS plane pre-glued to a Floer cylinder

Let `u` be a map on the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose end,
read in the end lift `φ(s, t) = exp (2π (s + i t))`, converges to a one-periodic orbit `x`, and let
`v` be a Floer cylinder breaking off that end at `x`. Gluing the broken plane `(u, v)` starts from
the pre-glued plane `w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, which is `u` up to the
height `R - 1` of the end and the translate `v(s - 2R, t)` beyond `R + 1`. The Newton iteration
that corrects `w_R` to a solution needs a right inverse of the linearized operator along `w_R`
whose norm does not depend on `R`; for regular `u` and `v` it comes from an injectivity estimate
for the formal adjoint `D^*_{w_R}` (`TauCeti.SymplecticForm.floerLinearizationAdjoint`) with a
constant independent of `R`.

The energy of a covector field `η` along a map `w` is measured as in the semi-Fredholm estimate of
the adjoint on the plane
(`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearizationAdjoint_add_positive`):
the `W^{1,2}` energy beyond a height `T` of the `(0, 1)`-form `η' = η (φ ·) ∘ (a + b J)`, `η` read
in the end lift (`TauCeti.Floer.covectorPullback`), plus the `W^{1,2}` energy of `η` on the disc
`‖z‖ ≤ exp (2π T)`; the adjoint is measured by `∫ ρ⁻¹ ‖D^* η‖²` for the cylindrical weight
`ρ⁻¹ = 1 + ‖z‖²` of the plane (`TauCeti.Floer.PSSPlane.cylindricalWeight`). The injectivity
estimate along `u` bounds the energy by `C₀ ∫ ρ⁻¹ ‖D^*_u η‖²`; it expresses that `u` is regular.

This file patches the injectivity estimate along `w_R` together from two pieces:

* **the near part**, where `w_R = u`, from the injectivity estimate for `D^*_u`;
* **the far part** of the end, where `w_R` is close to the translate of `v`, from the end estimate
  `eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd`
  for covector fields supported in `‖z‖ > exp (π R)`, which holds against the weight `‖z‖²` with
  the constant `64 π² Cv` when `D^*_v` satisfies the injectivity estimate
  `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on the cylinder. Since `‖z‖² ≤ ρ⁻¹`, it holds against
  `ρ⁻¹` with the same constant.

The covector field is cut as `η = f η + (1 - f) η` by a cutoff `f = ψ((s - a) / (b - a))` of the
height `s = log ‖z‖ / 2π` of the end, for the smooth transition function `ψ`, rising from `0` to
`1` on a neck `[a, b]`. The only error is `D^*(f η) - f D^* η`, where the adjoint differentiates
the cutoff (`TauCeti.SymplecticForm.floerLinearizationAdjoint_fun_smul`). Read at `φ(ζ)`, the
derivative of `f` is `β' (a', b') / (a'² + b'²)` for the complex derivative `a' + i b'` of `φ` and
the derivative `β'` of the cutoff in `s`, so the error is `-(β' / det dφ) η'(ζ)`. In
`∫ ρ⁻¹ ‖·‖²` one Jacobian is absorbed by the change of variables along `φ`, and the other by
`ρ⁻¹ = 1 + ‖z‖² ≤ (2π ‖z‖)² = det dφ` on the part `‖z‖ ≥ 1` of the end. So the error is at most
`(M / (b - a))²` times the energy of `η`, where `M` is the supremum of `ψ'`, and a long neck
absorbs it.

## Main results

* `setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq`: if `w`
  agrees with `u` near the disc `‖z‖ ≤ exp (2π b)`, `D^*_u` satisfies the injectivity
  estimate with constant `C₀`, `D^*_w` controls with constant `C₁` the end energy of covector
  fields supported in `‖z‖ > exp (2π r)`, and `8 (C₀ + C₁) M² ≤ (b - a)²` with `0 ≤ T ≤ r < a`,
  then `D^*_w` satisfies the injectivity estimate with constant `8 (C₀ + C₁)`.
* `eventually_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates`:
  for every large `R`, the formal adjoint along the pre-glued plane `w_R` satisfies the injectivity
  estimate with the constant `8 (C₀ + 64 π² Cv)`, which does not depend on `R`.

Both are in the namespace `TauCeti.Floer.PSSPlane`. They are the plane counterparts of the
estimates along a pair of pants pre-glued at an end, in the namespace `TauCeti.SymplecticForm`:
`sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq` and
`eventually_sum_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates`.
Every PSS plane is the positive plane for the Hamiltonian `ε H(ε t)`
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the estimate covers the negative plane as
well. The target is a symplectic vector space. The Sobolev completion and the right inverse along
`w_R` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Filter Function Set MeasureTheory
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Topology Real

namespace TauCeti.Floer.PSSPlane

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The height of the end -/

/-- The height of a point of the plane in the end lift of the positive plane is `log ‖z‖ / 2π`. -/
private theorem re_endCoord_positive (z : ℝ × ℝ) :
    (positive.endCoord (Complex.equivRealProdCLM.symm z)).re =
      Real.log ‖Complex.equivRealProdCLM.symm z‖ / (2 * π) := by
  rw [re_endCoord, endSign_positive]
  ring

/-- The height of `φ(ζ)` is `ζ.1`. -/
private theorem re_endCoord_realChart (ζ : ℝ × ℝ) :
    (positive.endCoord (Complex.equivRealProdCLM.symm
      (realChart positive.cylindricalEndLift ζ))).re = ζ.1 := by
  obtain ⟨s, t⟩ := ζ
  obtain ⟨k, h, -⟩ := exists_endCoord_realChart_positive s t
  exact h

private theorem re_endCoord_le_of_norm_le {c : ℝ} (hc : 0 ≤ c) {z : ℝ × ℝ}
    (h : ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * c)) :
    (positive.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ c := by
  rw [re_endCoord_positive, div_le_iff₀ Real.two_pi_pos]
  rcases (norm_nonneg (Complex.equivRealProdCLM.symm z)).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp h0, mul_comm c]
    exact h

private theorem re_endCoord_lt_of_norm_lt {c : ℝ} (hc : 0 < c) {z : ℝ × ℝ}
    (h : ‖Complex.equivRealProdCLM.symm z‖ < Real.exp (2 * π * c)) :
    (positive.endCoord (Complex.equivRealProdCLM.symm z)).re < c := by
  rw [re_endCoord_positive, div_lt_iff₀ Real.two_pi_pos]
  rcases (norm_nonneg (Complex.equivRealProdCLM.symm z)).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    positivity
  · rw [Real.log_lt_iff_lt_exp h0, mul_comm c]
    exact h

private theorem le_re_endCoord_of_le_norm {c : ℝ} {z : ℝ × ℝ}
    (h : Real.exp (2 * π * c) ≤ ‖Complex.equivRealProdCLM.symm z‖) :
    c ≤ (positive.endCoord (Complex.equivRealProdCLM.symm z)).re := by
  rw [re_endCoord_positive, le_div_iff₀ Real.two_pi_pos,
    Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h), mul_comm c]
  exact h

/-! ### The cutoff along the end -/

/-- The cutoff `ψ((s - a) / (b - a))` of the end of the positive plane, for the smooth transition
function `ψ` and the height `s = log ‖z‖ / 2π` of the end lift: it is `0` where `s ≤ a` and `1`
where `s ≥ b`. -/
private noncomputable def endCutoff (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition
    (((positive.endCoord (Complex.equivRealProdCLM.symm z)).re - a) / (b - a))

private theorem endCutoff_mem_Icc (a b : ℝ) (z : ℝ × ℝ) : endCutoff a b z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem endCutoff_eq_zero_of_norm_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) {z : ℝ × ℝ}
    (h : ‖Complex.equivRealProdCLM.symm z‖ < Real.exp (2 * π * a)) : endCutoff a b z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith [re_endCoord_lt_of_norm_lt ha h]) (by linarith))

private theorem endCutoff_eq_one_of_le_norm {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (h : Real.exp (2 * π * b) ≤ ‖Complex.equivRealProdCLM.symm z‖) : endCutoff a b z = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith [le_re_endCoord_of_le_norm h]))

/-- Near a point with `‖z‖ < exp (2π a)`, in particular near the pole `0`, the cutoff vanishes. -/
private theorem endCutoff_eventuallyEq_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z‖ < Real.exp (2 * π * a)) :
    endCutoff a b =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hc : ContinuousAt (fun y : ℝ × ℝ ↦ ‖Complex.equivRealProdCLM.symm y‖) z :=
    Complex.equivRealProdCLM.symm.continuous.norm.continuousAt
  filter_upwards [hc.eventually_lt continuousAt_const hz] with y hy
  exact endCutoff_eq_zero_of_norm_lt ha hab hy

private theorem hasFDerivAt_endCutoff (a b : ℝ) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 0) :
    HasFDerivAt (endCutoff a b)
      (deriv Real.smoothTransition
          (((positive.endCoord (Complex.equivRealProdCLM.symm z)).re - a) / (b - a)) •
        (b - a)⁻¹ •
          fderiv ℝ (fun w ↦ (positive.endCoord (Complex.equivRealProdCLM.symm w)).re) z) z := by
  have hs : HasFDerivAt (fun w ↦ (positive.endCoord (Complex.equivRealProdCLM.symm w)).re)
      (fderiv ℝ (fun w ↦ (positive.endCoord (Complex.equivRealProdCLM.symm w)).re) z) z :=
    (((positive.contDiffAt_re_endCoord hz (n := 1)).comp z
      Complex.equivRealProdCLM.symm.contDiff.contDiffAt).differentiableAt
        one_ne_zero).hasFDerivAt
  convert ((hs.sub_const a).mul_const (b - a)⁻¹).smoothTransition using 1
  · funext y
    simp only [endCutoff, div_eq_mul_inv]
  · simp only [div_eq_mul_inv]

private theorem contDiff_endCutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) {n : ℕ∞} :
    ContDiff ℝ n (endCutoff a b) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : Complex.equivRealProdCLM.symm z = 0
  · refine contDiffAt_const.congr_of_eventuallyEq (endCutoff_eventuallyEq_zero ha hab ?_)
    rw [hz, norm_zero]
    exact Real.exp_pos _
  · exact Real.smoothTransition.contDiff.contDiffAt.comp z
      ((((positive.contDiffAt_re_endCoord hz).comp z
        Complex.equivRealProdCLM.symm.contDiff.contDiffAt).sub contDiffAt_const).div_const _)

/-- Off the neck `a < s < b`, the cutoff has derivative zero. -/
private theorem fderiv_endCutoff_eq_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) {z : ℝ × ℝ}
    (h : (positive.endCoord (Complex.equivRealProdCLM.symm z)).re ∉ Ioo a b) :
    fderiv ℝ (endCutoff a b) z = 0 := by
  by_cases hz : Complex.equivRealProdCLM.symm z = 0
  · have h0 : ‖Complex.equivRealProdCLM.symm z‖ < Real.exp (2 * π * a) := by
      rw [hz, norm_zero]
      exact Real.exp_pos _
    rw [(endCutoff_eventuallyEq_zero ha hab h0).fderiv_eq, fderiv_const_apply]
  rw [(hasFDerivAt_endCutoff a b hz).fderiv]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [Real.smoothTransition.deriv_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_smul]
  · rw [Real.smoothTransition.deriv_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right h a)), zero_smul]

/-- The cutoff read in the end lift is a function of `s` alone. -/
private theorem endCutoff_comp_realChart (a b : ℝ) :
    endCutoff a b ∘ realChart positive.cylindricalEndLift =
      fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)) := by
  funext ζ
  rw [comp_apply, endCutoff, re_endCoord_realChart]

/-- **The derivative of the cutoff on the end.** At `φ(ζ)`, the derivative of the cutoff is
`β' (a', b') / (a'² + b'²)` for the complex derivative `a' + i b'` of the end lift at `ζ` and the
derivative `β'` of the cutoff in the end coordinate `s`. -/
private theorem fderiv_endCutoff_realChart {a b : ℝ} (ha : 0 < a) (hab : a < b) (ζ : ℝ × ℝ) :
    fderiv ℝ (endCutoff a b) (realChart positive.cylindricalEndLift ζ) (1, 0) =
        ((fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det)⁻¹ *
          ((fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1 *
            (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹)) ∧
      fderiv ℝ (endCutoff a b) (realChart positive.cylindricalEndLift ζ) (0, 1) =
        ((fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det)⁻¹ *
          ((fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2 *
            (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹)) := by
  set φ := realChart positive.cylindricalEndLift
  set L := fderiv ℝ (endCutoff a b) (φ ζ)
  set β' := deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹
  have hφ : ContDiff ℝ 1 φ := contDiff_realChart positive.contDiff_cylindricalEndLift
  -- The chain rule for `f ∘ φ = ψ((s - a) / (b - a))`.
  have hg : HasFDerivAt (fun ζ : ℝ × ℝ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)))
      (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) •
        (b - a)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) ζ := by
    simpa only [div_eq_mul_inv] using
      (((hasFDerivAt_fst (p := ζ)).sub_const a).mul_const (b - a)⁻¹).smoothTransition
  have hc := ((contDiff_endCutoff ha hab (n := 1)).differentiable one_ne_zero
    (φ ζ)).hasFDerivAt.comp ζ ((hφ.differentiable one_ne_zero) ζ).hasFDerivAt
  rw [endCutoff_comp_realChart] at hc
  have hL (v : ℝ × ℝ) : L (fderiv ℝ φ ζ v) = β' * v.1 := by
    have := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ ↦ T v) (hc.unique hg)
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul] at this
    rw [this]
    ring
  -- The end lift is holomorphic: `dφ (0, 1) = (-b', a')` and `det dφ = a'² + b'²`.
  have hJφ := isComplexLinearMap_fderiv_realChart
    (positive.hasDerivAt_cylindricalEndLift (Complex.equivRealProdCLM.symm ζ))
  set a' := (fderiv ℝ φ ζ (1, 0)).1
  set b' := (fderiv ℝ φ ζ (1, 0)).2
  have hdet : (fderiv ℝ φ ζ).det = a' ^ 2 + b' ^ 2 := by
    rw [ContinuousLinearMap.det, hJφ.det_eq_sq_add_sq, ContinuousLinearMap.coe_coe,
      stdComplexLineReal_eq]
  have himag : fderiv ℝ φ ζ (0, 1) = (-b', a') := by
    have h := hJφ.apply_stdComplexLineImag_eq
    rwa [ContinuousLinearMap.coe_coe, stdComplexLineImag_eq, stdComplexLineReal_eq] at h
  have hD : a' ^ 2 + b' ^ 2 ≠ 0 :=
    hdet ▸ (det_fderiv_realChart_cylindricalEndLift_pos positive ζ).ne'
  have hlin (c d : ℝ) : L (c, d) = c * L (1, 0) + d * L (0, 1) := by
    rw [show ((c, d) : ℝ × ℝ) = c • (1, 0) + d • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul]
  have h₁ : a' * L (1, 0) + b' * L (0, 1) = β' := by
    have := hL (1, 0)
    rwa [show fderiv ℝ φ ζ (1, 0) = (a', b') from Prod.mk.eta.symm, hlin, mul_one] at this
  have h₂ : -b' * L (1, 0) + a' * L (0, 1) = 0 := by
    have := hL (0, 1)
    rwa [himag, hlin, mul_zero] at this
  rw [hdet]
  constructor
  · field_simp
    linear_combination a' * h₁ - b' * h₂
  · field_simp
    linear_combination b' * h₁ + a' * h₂

/-! ### The error of the cutoff -/

/-- **The adjoint of the cut-off field in the end lift.** At `φ(ζ)`, multiplying `η` by the
cutoff changes the formal adjoint by `-(β' / det dφ) η'(ζ)`, where `η' = η (φ ·) ∘ (a' + b' J)` is
`η` read in the end lift (`TauCeti.Floer.covectorPullback`) and `β'` is the derivative of the
cutoff in the end coordinate `s`. -/
private theorem floerLinearizationAdjoint_endCutoff_smul_sub (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    {η : ℝ × ℝ → V →L[ℝ] ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (ζ : ℝ × ℝ)
    (hη : DifferentiableAt ℝ η (realChart positive.cylindricalEndLift ζ))
    (hJw : DifferentiableAt ℝ (fun z ↦ J z (w z)) (realChart positive.cylindricalEndLift ζ)) :
    ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ endCutoff a b z • η z)
        (realChart positive.cylindricalEndLift ζ) -
      endCutoff a b (realChart positive.cylindricalEndLift ζ) •
        ω.floerLinearizationAdjoint J Ks Kt w η (realChart positive.cylindricalEndLift ζ) =
      -(((fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det)⁻¹ *
          (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹)) •
        covectorPullback (realChart positive.cylindricalEndLift) J w η ζ := by
  obtain ⟨h₁, h₂⟩ := fderiv_endCutoff_realChart ha hab ζ
  rw [floerLinearizationAdjoint_fun_smul
    ((contDiff_endCutoff ha hab (n := 1)).differentiable one_ne_zero _) hη hJw,
    stdComplexLineReal_eq, stdComplexLineImag_eq, h₁, h₂, covectorPullback_eq_add,
    stdComplexLineReal_eq]
  module

omit [FiniteDimensional ℝ V] in
/-- **The error of the cutoff, pointwise in the end lift.** If `e = -(β' / det dφ) θ` is the
error of `floerLinearizationAdjoint_endCutoff_smul_sub` at `φ(ζ)` with `ζ.1 ≥ 0`, then
`det dφ · ρ⁻¹ ‖e‖² ≤ (M / (b - a))² ‖θ‖²` there, for the cylindrical weight `ρ` and the supremum
`M` of `ψ'`: one factor of the Jacobian is absorbed by the weight, since
`ρ⁻¹ = 1 + ‖z‖² ≤ (2π ‖z‖)² = det dφ` where `‖z‖ ≥ 1`. -/
private theorem det_mul_inv_cylindricalWeight_mul_norm_sq_le {a b : ℝ} (hab : a < b)
    {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) (θ : V →L[ℝ] ℝ) :
    (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det *
        ((PSSPlane.cylindricalWeight (realChart positive.cylindricalEndLift ζ))⁻¹ *
          ‖-(((fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det)⁻¹ *
            (deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹)) • θ‖ ^ 2) ≤
      ((⨆ s, deriv Real.smoothTransition s) / (b - a)) ^ 2 * ‖θ‖ ^ 2 := by
  have hc : 1 ≤ ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)‖ := by
    rw [norm_symm_realChart_cylindricalEndLift, endSign_positive, one_mul]
    exact Real.one_le_exp (mul_nonneg Real.two_pi_pos.le hζ)
  set D := (fderiv ℝ (realChart positive.cylindricalEndLift) ζ).det
  set c := ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)‖
  set β' := deriv Real.smoothTransition ((ζ.1 - a) / (b - a)) * (b - a)⁻¹
  set M := ⨆ s, deriv Real.smoothTransition s
  have hD : D = (2 * π * c) ^ 2 := det_fderiv_realChart_cylindricalEndLift positive ζ
  have hD0 : 0 < D := det_fderiv_realChart_cylindricalEndLift_pos positive ζ
  -- The weight: `ρ⁻¹ = 1 + c² ≤ 2 c² ≤ (2π c)² = D`.
  have hρ : (PSSPlane.cylindricalWeight (realChart positive.cylindricalEndLift ζ))⁻¹ ≤ D := by
    rw [inv_cylindricalWeight, hD, mul_pow, mul_pow]
    have hπ : (2 : ℝ) ≤ 2 ^ 2 * π ^ 2 := by nlinarith [Real.two_le_pi]
    nlinarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg c)]
  -- The derivative of the cutoff: `0 ≤ β' ≤ M / (b - a)`.
  have hba : 0 < b - a := sub_pos.2 hab
  have hβ0 : 0 ≤ β' := mul_nonneg (Real.smoothTransition.deriv_nonneg _) (inv_nonneg.2 hba.le)
  have hβ : β' ≤ M / (b - a) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Real.smoothTransition.deriv_le_iSup _) (inv_nonneg.2 hba.le)
  rw [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs]
  calc D * ((PSSPlane.cylindricalWeight (realChart positive.cylindricalEndLift ζ))⁻¹ *
        ((D⁻¹ * β') ^ 2 * ‖θ‖ ^ 2)) =
        ((PSSPlane.cylindricalWeight (realChart positive.cylindricalEndLift ζ))⁻¹ / D) *
          (β' ^ 2 * ‖θ‖ ^ 2) := by
        field_simp
    _ ≤ 1 * ((M / (b - a)) ^ 2 * ‖θ‖ ^ 2) := by
        gcongr
        exact (div_le_one hD0).2 hρ
    _ = (M / (b - a)) ^ 2 * ‖θ‖ ^ 2 := one_mul _

/-- **The error of the cutoff, integrated.** For a `C¹` covector field `η` and `0 < a < b`, the
`ρ⁻¹`-weighted square norm of `D^*(f η) - f D^* η`, for the cutoff `f` of the neck `a ≤ s ≤ b`, is
at most `(M / (b - a))²` times the `L²` norm of `η` read in the end lift over the neck: the error
only lives on the neck, and is the derivative of the cutoff times `η'`. -/
private theorem lintegral_inv_cylindricalWeight_mul_norm_sq_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, w z)) (hw : ContDiff ℝ 1 w) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) :
    ∫⁻ z, ENNReal.ofReal ((PSSPlane.cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ endCutoff a b z • η z) z -
          endCutoff a b z • ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2) ≤
      ENNReal.ofReal (((⨆ s, deriv Real.smoothTransition s) / (b - a)) ^ 2 *
        ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1,
          ‖covectorPullback (realChart positive.cylindricalEndLift) J w η ζ‖ ^ 2) := by
  set φ := realChart positive.cylindricalEndLift
  have hJw (z : ℝ × ℝ) : DifferentiableAt ℝ (fun z ↦ J z (w z)) z :=
    ((hJ z).comp₂ contDiffAt_id hw.contDiffAt).differentiableAt one_ne_zero
  have hS : MeasurableSet (Icc a b ×ˢ Ico (0 : ℝ) 1) := measurableSet_Icc.prod measurableSet_Ico
  -- The error vanishes off the image of the neck `[a, b] × [0, 1)` under the end lift.
  have hsupp : support (fun z ↦ ENNReal.ofReal ((PSSPlane.cylindricalWeight z)⁻¹ *
      ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ endCutoff a b z • η z) z -
        endCutoff a b z • ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2)) ⊆
      φ '' (Icc a b ×ˢ Ico 0 1) := by
    intro z hz
    by_contra hz'
    refine hz ?_
    suffices h : ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ endCutoff a b z • η z) z -
        endCutoff a b z • ω.floerLinearizationAdjoint J Ks Kt w η z = 0 by
      simp [h]
    have hs : (positive.endCoord (Complex.equivRealProdCLM.symm z)).re ∉ Ioo a b := by
      intro hs
      -- A point of height in `(a, b)` is the image of a point of the neck.
      have hz1 : Real.exp (2 * π * 0) < ‖Complex.equivRealProdCLM.symm z‖ :=
        lt_of_not_ge fun h ↦ by linarith [re_endCoord_le_of_norm_le le_rfl h, hs.1]
      obtain ⟨ζ, -, hζ2, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz1
      rw [re_endCoord_realChart] at hs
      exact hz' ⟨ζ, ⟨⟨hs.1.le, hs.2.le⟩, hζ2⟩, rfl⟩
    rw [floerLinearizationAdjoint_fun_smul
      ((contDiff_endCutoff ha hab (n := 1)).differentiable one_ne_zero z)
      (hη.differentiable one_ne_zero z) (hJw z), fderiv_endCutoff_eq_zero ha hab hs]
    simp
  -- `η'` is continuous, so its square norm is integrable over the neck.
  have hη' : Continuous (covectorPullback φ J w η) :=
    (contDiff_covectorPullback (n := 1) (contDiff_realChart positive.contDiff_cylindricalEndLift)
      (fun z _ ↦ hJ z) (fun z _ ↦ hw.contDiffAt) hη (subset_univ _)).continuous
  have hint : IntegrableOn (fun ζ ↦ ‖covectorPullback φ J w η ζ‖ ^ 2)
      (Icc a b ×ˢ Ico (0 : ℝ) 1) :=
    ((hη'.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono subset_rfl Ico_subset_Icc_self)
  rw [← setLIntegral_eq_of_support_subset hsupp,
    ← positive.setLIntegral_ofReal_comp_realChart_cylindricalEndLift_eq (t₀ := 0) hS
      (fun ζ hζ ↦ by rw [zero_add]; exact hζ.2) (fun _ _ ↦ rfl), ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (ae_of_all _ fun _ ↦ by positivity)]
  refine setLIntegral_mono' hS fun ζ hζ ↦ ?_
  rw [floerLinearizationAdjoint_endCutoff_smul_sub ω ha hab ζ (hη.differentiable one_ne_zero _)
    (hJw _)]
  exact ENNReal.ofReal_le_ofReal
    (det_mul_inv_cylindricalWeight_mul_norm_sq_le hab (ha.le.trans hζ.1.1) _)

/-! ### The adjoint on the two cut pieces -/

/-- **The adjoint on a cut piece, pointwise.** For the cutoff `f` of the neck and `g = f` or
`g = 1 - f`, the formal adjoint on `g η` is at most that on `η` plus the error
`D^*(f η) - f D^* η` of the cutoff, at every point. -/
private theorem norm_floerLinearizationAdjoint_cut_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    (hJw : ∀ z, DifferentiableAt ℝ (fun z ↦ J z (w z)) z) (a b : ℝ)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : Differentiable ℝ η)
    (hfη : Differentiable ℝ fun z ↦ endCutoff a b z • η z) {g : ℝ × ℝ → ℝ}
    (hg : g = endCutoff a b ∨ g = fun z ↦ 1 - endCutoff a b z) (z : ℝ × ℝ) :
    ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ g z • η z) z‖ ≤
      ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ +
        ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ endCutoff a b z • η z) z -
          endCutoff a b z • ω.floerLinearizationAdjoint J Ks Kt w η z‖ := by
  set f := endCutoff a b
  set err := ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ f z • η z) z -
    f z • ω.floerLinearizationAdjoint J Ks Kt w η z
  have hsmul {c : ℝ} (hc : |c| ≤ 1) (θ : V →L[ℝ] ℝ) : ‖c • θ‖ ≤ ‖θ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have hf01 := endCutoff_mem_Icc a b z
  -- `D^* (g η) = g D^* η ± err` with `|g| ≤ 1`.
  rcases hg with rfl | rfl
  · rw [show ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ f z • η z) z =
        f z • ω.floerLinearizationAdjoint J Ks Kt w η z + err by simp [err]]
    exact (norm_add_le _ _).trans
      (add_le_add_left (hsmul (abs_le.2 ⟨by linarith [hf01.1], hf01.2⟩) _) _)
  · have h1f : (fun z ↦ (1 - f z) • η z) = η - fun z ↦ f z • η z :=
      funext fun z ↦ by rw [Pi.sub_apply]; module
    rw [h1f, floerLinearizationAdjoint_sub (hη z) (hfη z) (hJw z),
      show ω.floerLinearizationAdjoint J Ks Kt w η z -
          ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ f z • η z) z =
        (1 - f z) • ω.floerLinearizationAdjoint J Ks Kt w η z + -err by
        simp only [err]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add_left (hsmul (abs_le.2 ⟨by linarith [hf01.2], by linarith [hf01.1]⟩) _) _

/-- **The adjoint on the two pieces of a cut covector field.** For a `C²` covector field `η` with
compact support and `0 < a < b`, cut by the cutoff `f` of the neck `a ≤ s ≤ b` into `f η` and
`(1 - f) η`, the `ρ⁻¹`-weighted `L²` norm of the formal adjoint on each piece is at most
`2 ∫ ρ⁻¹ ‖D^* η‖² + 2 (M / (b - a))² ∫ ‖η'‖²`, the last integral over the neck in the end lift. -/
private theorem integral_floerLinearizationAdjoint_cut_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, w z)) (hw : ContDiff ℝ 1 w) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) {g : ℝ × ℝ → ℝ}
    (hg : g = endCutoff a b ∨ g = fun z ↦ 1 - endCutoff a b z) :
    ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w (fun z ↦ g z • η z) z‖ ^ 2 ≤
      2 * (∫ z, (PSSPlane.cylindricalWeight z)⁻¹ *
          ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2) +
        2 * (((⨆ s, deriv Real.smoothTransition s) / (b - a)) ^ 2 *
          ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1,
            ‖covectorPullback (realChart positive.cylindricalEndLift) J w η ζ‖ ^ 2) := by
  have hf : ContDiff ℝ 2 (endCutoff a b) := contDiff_endCutoff ha hab
  have hg2 : ContDiff ℝ 2 g := by
    rcases hg with rfl | rfl
    exacts [hf, contDiff_const.sub hf]
  have hθ : ContDiff ℝ 2 fun z ↦ g z • η z := hg2.smul hη
  have hfη : ContDiff ℝ 2 fun z ↦ endCutoff a b z • η z := hf.smul hη
  have hJw (z : ℝ × ℝ) : DifferentiableAt ℝ (fun z ↦ J z (w z)) z :=
    ((hJ z).comp₂ contDiffAt_id hw.contDiffAt).differentiableAt one_ne_zero
  have hρ (z : ℝ × ℝ) : 0 ≤ (PSSPlane.cylindricalWeight z)⁻¹ := by
    rw [inv_cylindricalWeight]
    positivity
  -- Pointwise, the adjoint on `g η` squared is at most twice that on `η` plus twice the error.
  have hpt (z : ℝ × ℝ) := (pow_le_pow_left₀ (norm_nonneg _)
    (norm_floerLinearizationAdjoint_cut_le ω (Ks := Ks) (Kt := Kt) hJw a b
      (hη.differentiable two_ne_zero) (hfη.differentiable two_ne_zero) hg z) 2).trans add_sq_le
  have hint (θ : ℝ × ℝ → V →L[ℝ] ℝ) (hθ1 : ContDiff ℝ 1 θ) (hθη : tsupport θ ⊆ tsupport η) :=
    ω.integrable_mul_norm_floerLinearizationAdjoint_sq isOpen_univ (fun z _ ↦ hJ z)
      (fun z _ ↦ hKs z) (fun z _ ↦ hKt z) (fun z _ ↦ hw.contDiffAt)
      continuous_inv_cylindricalWeight.continuousOn hθ1 hθη hηc (subset_univ _)
  exact integral_le_mul_add_mul_of_lintegral_ofReal_le zero_le_two zero_le_two
    (hint _ (hθ.of_le one_le_two) (tsupport_smul_subset_right _ _))
    (hint _ (hη.of_le one_le_two) subset_rfl)
    (fun z ↦ mul_nonneg (hρ z) (sq_nonneg _)) (fun z ↦ mul_nonneg (hρ z) (sq_nonneg _))
    (fun z ↦ (mul_le_mul_of_nonneg_left (hpt z) (hρ z)).trans_eq (by ring))
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
    (lintegral_inv_cylindricalWeight_mul_norm_sq_le ω hJ hw ha hab (hη.of_le one_le_two))

/-! ### The energy of the two cut pieces -/

/-- The energy of a covector field `η` on the plane along `w`, as on the left of the semi-Fredholm
estimate of the adjoint: the `W^{1,2}` energy of `η` read in the end lift beyond the height `T`,
plus that of `η` on the disc `‖z‖ ≤ exp (2π T)`. -/
private noncomputable def adjointEnergy (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) (T : ℝ)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) : ℝ :=
  (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (realChart positive.cylindricalEndLift) J w η) ζ) +
    ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)}, sobolevDensity η z

omit [FiniteDimensional ℝ V] in
private theorem adjointEnergy_nonneg (J : ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ × ℝ → V) (T : ℝ)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) : 0 ≤ adjointEnergy J w T η :=
  add_nonneg (integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)
    (integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)

omit [FiniteDimensional ℝ V] in
/-- A `C¹` covector field of compact support, read in the end lift, has integrable energy density
beyond every height: in end coordinates it vanishes far out on the end. -/
private theorem integrableOn_sobolevDensity_covectorPullback_Ioi {J : ℝ × ℝ → V → V →L[ℝ] V}
    {w : ℝ × ℝ → V} (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, w z)) (hw : ContDiff ℝ 1 w)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (T : ℝ) :
    IntegrableOn (sobolevDensity (covectorPullback (realChart positive.cylindricalEndLift) J w η))
      (Ioi T ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨N, hN⟩ := positive.exists_eventuallyEq_zero_comp_realChart_cylindricalEndLift hηc
  have hc := continuous_sobolevDensity_covectorPullback
    (contDiff_realChart positive.contDiff_cylindricalEndLift) (S := univ) (fun z _ ↦ hJ z)
    (fun z _ ↦ hw.contDiffAt) hη (subset_univ _)
  refine (hc.continuousOn.integrableOn_compact
    ((isCompact_Icc (a := T) (b := max T N)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))))
    |>.of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Icc) fun ζ hζ ↦ ?_
  -- Beyond the height `max T N`, the field vanishes near `φ(ζ)`.
  have hζN : N < ζ.1 := lt_of_not_ge fun h ↦
    hζ.2 ⟨⟨hζ.1.1.le, h.trans (le_max_right _ _)⟩, hζ.1.2⟩
  have h0 : covectorPullback (realChart positive.cylindricalEndLift) J w η =ᶠ[𝓝 ζ] 0 := by
    filter_upwards [hN ζ (by rwa [endSign_positive, one_mul])] with ζ' h
    exact covectorPullback_eq_zero_of_apply_eq_zero _ _ _ h
  rw [sobolevDensity_congr_of_eventuallyEq h0, sobolevDensity_zero]

omit [FiniteDimensional ℝ V] in
/-- **The far piece only sees the end.** A covector field supported in `‖z‖ > exp (2π r)`, with
`0 ≤ T ≤ r`, vanishes on the disc `‖z‖ ≤ exp (2π T)`, so its energy is at most that of its pullback
to the end beyond the height `0`. -/
private theorem adjointEnergy_le_of_tsupport_subset {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, w z)) (hw : ContDiff ℝ 1 w) {T r : ℝ}
    (hT : 0 ≤ T) (hTr : T ≤ r) {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hθ : ContDiff ℝ 1 θ)
    (hθc : HasCompactSupport θ)
    (hθr : tsupport θ ⊆ {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖}) :
    adjointEnergy J w T θ ≤ ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (realChart positive.cylindricalEndLift) J w θ) ζ := by
  -- On the disc the field vanishes near every point.
  have hcore : ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)},
      sobolevDensity θ z = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    have hzθ : z ∉ tsupport θ := fun h ↦ by
      have h₁ : Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ := hθr h
      have h₂ : ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T) := hz
      have h₃ : Real.exp (2 * π * T) ≤ Real.exp (2 * π * r) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hTr Real.two_pi_pos.le)
      linarith
    rw [sobolevDensity_congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hzθ),
      sobolevDensity_zero]
  rw [adjointEnergy, hcore, add_zero]
  exact setIntegral_mono_set (integrableOn_sobolevDensity_covectorPullback_Ioi hJ hw hθ hθc 0)
    (ae_of_all _ fun _ ↦ sobolevDensity_nonneg _ _)
    (ae_of_all _ fun _ hx ↦ prod_mono (Ioi_subset_Ioi hT) subset_rfl hx)

omit [FiniteDimensional ℝ V] in
/-- **Splitting the energy.** For a `C²` function `f` on the plane, the energy of a `C²` covector
field `η` with compact support is at most twice the sum of the energies of `f η` and
`(1 - f) η`. -/
private theorem adjointEnergy_le_add {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, w z)) (hw : ContDiff ℝ 1 w) (T : ℝ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) :
    adjointEnergy J w T η ≤ 2 * adjointEnergy J w T (fun z ↦ f z • η z) +
      2 * adjointEnergy J w T (fun z ↦ (1 - f z) • η z) := by
  set φ := realChart positive.cylindricalEndLift
  have h₁ : ContDiff ℝ 1 fun z ↦ f z • η z := (hf.smul hη).of_le one_le_two
  have h₂ : ContDiff ℝ 1 fun z ↦ (1 - f z) • η z :=
    ((contDiff_const.sub hf).smul hη).of_le one_le_two
  have hc (g : ℝ × ℝ → ℝ) : HasCompactSupport (fun z ↦ g z • η z) :=
    hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _))
  have hsum : η = (fun z ↦ f z • η z) + fun z ↦ (1 - f z) • η z :=
    funext fun z ↦ by rw [Pi.add_apply]; module
  have hpb : covectorPullback φ J w η = covectorPullback φ J w (fun z ↦ f z • η z) +
      covectorPullback φ J w (fun z ↦ (1 - f z) • η z) :=
    funext fun ζ ↦ by
      rw [Pi.add_apply, covectorPullback_fun_smul, covectorPullback_fun_smul]; module
  have hC (θ : ℝ × ℝ → V →L[ℝ] ℝ) (hθ : ContDiff ℝ 1 θ) :
      ContDiff ℝ 1 (covectorPullback φ J w θ) :=
    contDiff_covectorPullback (n := 1) (contDiff_realChart positive.contDiff_cylindricalEndLift)
      (fun z _ ↦ hJ z) (fun z _ ↦ hw.contDiffAt) hθ (subset_univ _)
  have hend : ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback φ J w η) ζ ≤
      2 * (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback φ J w (fun z ↦ f z • η z)) ζ) +
      2 * ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback φ J w (fun z ↦ (1 - f z) • η z)) ζ := by
    rw [hpb]
    exact setIntegral_sobolevDensity_add_le (measurableSet_Ioi.prod measurableSet_Icc)
      (fun ζ _ ↦ (hC _ h₁).differentiable one_ne_zero ζ)
      (fun ζ _ ↦ (hC _ h₂).differentiable one_ne_zero ζ)
      (integrableOn_sobolevDensity_covectorPullback_Ioi hJ hw h₁ (hc f) T)
      (integrableOn_sobolevDensity_covectorPullback_Ioi hJ hw h₂ (hc _) T)
  have hK (θ : ℝ × ℝ → V →L[ℝ] ℝ) (hθ : ContDiff ℝ 1 θ) : IntegrableOn (sobolevDensity θ)
      {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)} :=
    (continuous_sobolevDensity hθ).continuousOn.integrableOn_compact
      (isCompact_setOf_norm_equivRealProdCLM_symm_le _)
  have hcore := setIntegral_sobolevDensity_add_le
    (isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * π * T))).isClosed.measurableSet
    (fun z _ ↦ h₁.differentiable one_ne_zero z) (fun z _ ↦ h₂.differentiable one_ne_zero z)
    (hK _ h₁) (hK _ h₂)
  rw [← hsum] at hcore
  simp only [adjointEnergy]
  linarith

/-! ### The patched estimate -/

omit [FiniteDimensional ℝ V] in
/-- The far piece `f η` is supported in `‖z‖ > exp (2π r)`, for `0 ≤ r < a`. -/
private theorem tsupport_endCutoff_smul_subset {r a b : ℝ} (hr : 0 ≤ r) (hra : r < a)
    (hab : a < b) (η : ℝ × ℝ → V →L[ℝ] ℝ) :
    tsupport (fun z ↦ endCutoff a b z • η z) ⊆
      {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖} := by
  intro z hz
  rw [mem_ofPred_eq]
  refine lt_of_not_ge fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz
  have hlt : ‖Complex.equivRealProdCLM.symm z‖ < Real.exp (2 * π * a) :=
    h.trans_lt (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hra Real.two_pi_pos))
  filter_upwards [endCutoff_eventuallyEq_zero (hr.trans_lt hra) hab hlt] with y hy
  simp [hy]

omit [FiniteDimensional ℝ V] in
/-- The near piece `(1 - f) η` is supported in the disc `‖z‖ ≤ exp (2π b)`. -/
private theorem tsupport_one_sub_endCutoff_smul_subset {a b : ℝ} (hab : a < b)
    (η : ℝ × ℝ → V →L[ℝ] ℝ) :
    tsupport (fun z ↦ (1 - endCutoff a b z) • η z) ⊆
      {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * b)} := by
  intro z hz
  rw [mem_ofPred_eq]
  refine le_of_not_gt fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz
  filter_upwards [continuousAt_const.eventually_lt
    (Complex.equivRealProdCLM.symm.continuous.norm.continuousAt (x := z)) h] with y hy
  simp [endCutoff_eq_one_of_le_norm hab hy.le]

omit [FiniteDimensional ℝ V] in
/-- The square norm of `η` read in the end lift over the neck `[a, b] × [0, 1)`, beyond the
height `T < a`, is part of the energy of `η`. -/
private theorem setIntegral_norm_covectorPullback_sq_le_adjointEnergy
    {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V} (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ContDiff ℝ 1 w) {T a b : ℝ} (hTa : T < a) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1,
        ‖covectorPullback (realChart positive.cylindricalEndLift) J w η ζ‖ ^ 2 ≤
      adjointEnergy J w T η := by
  have hI := integrableOn_sobolevDensity_covectorPullback_Ioi hJ hw hη hηc T
  have hsub : Icc a b ×ˢ Ico (0 : ℝ) 1 ⊆ Ioi T ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (fun _ hx ↦ hTa.trans_le hx.1) Ico_subset_Icc_self
  calc _ ≤ ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1,
        sobolevDensity (covectorPullback (realChart positive.cylindricalEndLift) J w η) ζ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hI.mono_set hsub)
          (ae_of_all _ fun _ ↦ norm_sq_le_sobolevDensity _ _)
    _ ≤ ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (realChart positive.cylindricalEndLift) J w η) ζ :=
        setIntegral_mono_set hI (ae_of_all _ fun _ ↦ sobolevDensity_nonneg _ _)
          (ae_of_all _ fun _ hx ↦ hsub hx)
    _ ≤ adjointEnergy J w T η :=
        le_add_of_nonneg_right (integral_nonneg fun _ ↦ sobolevDensity_nonneg _ _)

/-- **Patching the estimate of the formal adjoint on a PSS plane at a long neck.** Let
`(J, K_s, K_t)` be data on the plane with `J` `C¹` and `K_s`, `K_t` `C²` along a `C¹` map `w`, and
let `u` be a map that agrees with `w` near every point of the disc `‖z‖ ≤ exp (2π b)`. Suppose that

* **along `u`** the formal adjoint satisfies the injectivity estimate
  `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²` covector field `η` with compact support, where
  `E_u(η)` is the energy of `η` read in the end lift `φ` beyond the height `T` as the
  `(0, 1)`-form `η' = η (φ ·) ∘ (a' + b' J)` (`TauCeti.Floer.covectorPullback`), plus the energy
  of `η` on the disc `‖z‖ ≤ exp (2π T)`, and `ρ⁻¹ = 1 + ‖z‖²` is the inverse of the cylindrical
  weight;
* **along `w`, far out on the end**, every such `η` supported in `‖z‖ > exp (2π r)` satisfies
  `∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ C₁ ∫ ρ⁻¹ ‖D^*_w η‖²`.

If `0 ≤ T ≤ r < a < b` and the neck `[a, b]` is long, `8 (C₀ + C₁) M² ≤ (b - a)²` for the
supremum `M` of the derivative of the smooth transition function, then `D^*_w` satisfies the
injectivity estimate `E_w(η) ≤ 8 (C₀ + C₁) ∫ ρ⁻¹ ‖D^*_w η‖²`. -/
theorem setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u w : ℝ × ℝ → V} (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, w z)) (hw : ContDiff ℝ 1 w)
    {T r a b C₀ C₁ : ℝ} (hT : 0 ≤ T) (hTr : T ≤ r) (hra : r < a) (hab : a < b)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hneck : 8 * (C₀ + C₁) * (⨆ s, deriv Real.smoothTransition s) ^ 2 ≤ (b - a) ^ 2)
    (hwu : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * b) → w =ᶠ[𝓝 z] u)
    (hu : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (realChart positive.cylindricalEndLift) J u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)},
          sobolevDensity η z ≤
      C₀ * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2)
    (hfar : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖} →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (realChart positive.cylindricalEndLift) J w η) ζ ≤
        C₁ * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ *
          ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2)
    ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄ (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (realChart positive.cylindricalEndLift) J w η) ζ) +
      ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)},
        sobolevDensity η z ≤
    8 * (C₀ + C₁) * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ *
      ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 := by
  -- The left side is `adjointEnergy J w T η` by definition.
  change adjointEnergy J w T η ≤ _
  have ha : 0 < a := hT.trans_lt (hTr.trans_lt hra)
  set f := endCutoff a b
  set X := ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ *
    ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2
  set κ := ((⨆ s, deriv Real.smoothTransition s) / (b - a)) ^ 2 with hκdef
  set B := ∫ ζ in Icc a b ×ˢ Ico (0 : ℝ) 1,
    ‖covectorPullback (realChart positive.cylindricalEndLift) J w η ζ‖ ^ 2
  have hf : ContDiff ℝ 2 f := contDiff_endCutoff ha hab
  have hc (g : ℝ × ℝ → ℝ) : HasCompactSupport (fun z ↦ g z • η z) :=
    hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _))
  have hX (g) := integral_floerLinearizationAdjoint_cut_le ω hJ hKs hKt hw ha hab hη hηc (g := g)
  -- The far piece `f η` only sees the end beyond the height `r`.
  have hfarS := tsupport_endCutoff_smul_subset (hT.trans hTr) hra hab η
  have h₁ : ContDiff ℝ 2 fun z ↦ f z • η z := hf.smul hη
  have hfar' : adjointEnergy J w T (fun z ↦ f z • η z) ≤ C₁ * (2 * X + 2 * (κ * B)) :=
    (adjointEnergy_le_of_tsupport_subset hJ hw hT hTr (h₁.of_le one_le_two) (hc f) hfarS).trans
      ((hfar h₁ (hc f) hfarS).trans (mul_le_mul_of_nonneg_left (hX f (Or.inl rfl)) hC₁))
  -- The near piece `(1 - f) η` lives in the disc `‖z‖ ≤ exp (2π b)`, where `w = u`.
  have hwu' : ∀ z ∈ tsupport (fun z ↦ (1 - f z) • η z), w =ᶠ[𝓝 z] u :=
    fun z hz ↦ hwu z (tsupport_one_sub_endCutoff_smul_subset hab η hz)
  have hpb : covectorPullback (realChart positive.cylindricalEndLift) J w
      (fun z ↦ (1 - f z) • η z) =
      covectorPullback (realChart positive.cylindricalEndLift) J u (fun z ↦ (1 - f z) • η z) :=
    covectorPullback_congr_map_of_support _ J _ fun z hz ↦
      (hwu' z (subset_tsupport _ hz)).eq_of_nhds
  have hnear' : adjointEnergy J w T (fun z ↦ (1 - f z) • η z) ≤ C₀ * (2 * X + 2 * (κ * B)) := by
    have h₂ : ContDiff ℝ 2 fun z ↦ (1 - f z) • η z := (contDiff_const.sub hf).smul hη
    have h := hu h₂ (hc _)
    rw [← ω.floerLinearizationAdjoint_congr_map_of_tsupport J Ks Kt _ hwu', ← hpb] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hX _ (Or.inr rfl)) hC₀)
  -- The neck term is part of the energy of `η`, and the long neck absorbs it.
  have hB := setIntegral_norm_covectorPullback_sq_le_adjointEnergy hJ hw (b := b)
    (hTr.trans_lt hra) (hη.of_le one_le_two) hηc
  have hκ : 4 * (C₀ + C₁) * κ ≤ 1 / 2 := by
    rw [hκdef, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (sub_pos.2 hab) 2)]
    linarith
  have hN := adjointEnergy_nonneg J w T η
  have e₁ := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 4 * (C₀ + C₁) * κ)
  have e₂ := mul_le_mul_of_nonneg_right hκ hN
  have hsplit := adjointEnergy_le_add hJ hw T hf hη hηc
  linarith

/-- **Changing the weight of the far estimate.** Since `‖z‖² ≤ 1 + ‖z‖² = ρ⁻¹`, a bound by
`C ∫ ‖z‖² ‖D^*_w θ‖²` with `C ≥ 0` is a bound by `C ∫ ρ⁻¹ ‖D^*_w θ‖²`. -/
private theorem mul_integral_norm_sq_mul_le_mul_integral_inv_cylindricalWeight_mul
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, w z)) (hw : ContDiff ℝ 1 w) {C : ℝ}
    (hC : 0 ≤ C) {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) :
    C * ∫ z, ‖Complex.equivRealProdCLM.symm z‖ ^ 2 *
        ‖ω.floerLinearizationAdjoint J Ks Kt w θ z‖ ^ 2 ≤
      C * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint J Ks Kt w θ z‖ ^ 2 := by
  have hint := ω.integrable_mul_norm_floerLinearizationAdjoint_sq isOpen_univ (fun z _ ↦ hJ z)
    (fun z _ ↦ hKs z) (fun z _ ↦ hKt z) (fun z _ ↦ hw.contDiffAt)
    continuous_inv_cylindricalWeight.continuousOn hθ subset_rfl hθc (subset_univ _)
  have hcmp := ω.mul_integral_mul_norm_floerLinearizationAdjoint_sq_le_of_le
    (g := fun z ↦ ‖Complex.equivRealProdCLM.symm z‖ ^ 2) (fun z ↦ sq_nonneg _)
    (fun z _ ↦ by rw [inv_cylindricalWeight]; linarith) hint C
  rwa [max_eq_left hC] at hcmp

/-- **The uniform estimate of the formal adjoint along the pre-glued PSS plane.** Let `H` be a
jointly `C²` period-one Hamiltonian, and let `J` be almost complex structures on the positive PSS
plane, `C¹` on the plane times `V`, which beyond the height `r` of the end lift
`φ(s, t) = exp (2π (s + i t))` are a `C²` family `J_e(t)`. Let `x` be a one-periodic orbit of `H`.
Let `u` be a `C¹` map on the plane which is `C²` and solves the Floer equation of the perturbation
of the plane on the part `‖z‖ > exp (2π r)` of the end, and let `v` be a `C²` Floer cylinder for
`J_e(t)` and `H(t) dt`, of period one in `t`. Suppose that `u ∘ φ` converges to `x` in `C¹` at the
exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support, where `E_u(η)` is the energy of `η` read in the end
  lift beyond the height `T ≥ 0` as the `(0, 1)`-form `η' = η (φ ·) ∘ (a' + b' J)`, plus the energy
  of `η` on the disc `‖z‖ ≤ exp (2π T)`, and `ρ⁻¹ = 1 + ‖z‖²` is the inverse of the cylindrical
  weight;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²`
  covector fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R`, the formal adjoint `D^*_{w_R}` along the pre-glued plane
`w_R = preglueEnd x u v R` satisfies the injectivity estimate

`E_{w_R}(η) ≤ 8 (C₀ + 64 π² Cv) ∫ ρ⁻¹ ‖D^*_{w_R} η‖²`

for every `C²` covector field `η` with compact support. The constant does not depend on `R`. -/
theorem
  eventually_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z y, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun q : ℝ × V ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap) {r : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu₁ : ContDiff ℝ 1 u)
    (hu : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ → ContDiffAt ℝ 2 u z)
    (hF : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)},
          sobolevDensity η z ≤
      C₀ * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd x u v R) η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)},
          sobolevDensity η z ≤
      8 * (C₀ + 64 * π ^ 2 * Cv) * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd x u v R) η z‖ ^ 2 := by
  set C₁ := 64 * π ^ 2 * Cv
  set M := ⨆ s, deriv Real.smoothTransition s
  have hM : 0 ≤ M := Real.smoothTransition.iSup_deriv_nonneg
  have hC₁ : 0 ≤ C₁ := by positivity
  -- The orbit `x` is `C¹`, as an integral curve of a `C¹` vector field.
  have hx₁ : ContDiff ℝ 1 x :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHs.of_le one_le_two) hx
  have hKs (z : ℝ × ℝ) (y : V) : ContDiffAt ℝ 2
      (uncurry fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1) (z, y) :=
    (contDiff_uncurry_perturbation (p := positive) hH hHs 1).contDiffAt
  have hKt (z : ℝ × ℝ) (y : V) : ContDiffAt ℝ 2
      (uncurry fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (z, y) :=
    (contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I).contDiffAt
  -- The far estimate against the weight `‖z‖²`, for covector fields beyond `R / 2`.
  have hfar :=
    eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd
      ω hH hHs hJe hJeq hx hxp hu hF hv hvp hvF hκ hux hdux hvx hdvx hCv hestv
  filter_upwards [hfar,
    eventually_ge_atTop (max (max (2 * T) 7) (2 * (√(8 * (C₀ + C₁)) * M) + 6))]
    with R hfarR hR η hη hηc
  have hRT : 2 * T ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR7 : 7 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRM : 2 * (√(8 * (C₀ + C₁)) * M) + 6 ≤ R := (le_max_right _ _).trans hR
  have hw : ContDiff ℝ 1 (preglueEnd x u v R) :=
    contDiff_preglueEnd hx₁ hxp hu₁ (hv.of_le one_le_two) hvp (by linarith)
  have hJw (z : ℝ × ℝ) : ContDiffAt ℝ 1
      (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (z, preglueEnd x u v R z) :=
    by simpa only [uncurry_def] using hJ z (preglueEnd x u v R z)
  -- The neck `[R / 2 + 1, R - 2]` of length `R / 2 - 3` is long enough.
  have hneck : 8 * (C₀ + C₁) * M ^ 2 ≤ (R - 2 - (R / 2 + 1)) ^ 2 :=
    calc 8 * (C₀ + C₁) * M ^ 2 = (√(8 * (C₀ + C₁)) * M) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (R - 2 - (R / 2 + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq ω
    hJw (fun z ↦ hKs z _) (fun z ↦ hKt z _) hw hT (by linarith) (by linarith) (by linarith) hC₀ hC₁
    hneck
    (fun z hz ↦ preglueEnd_eventuallyEq_of_lt (by
      linarith [re_endCoord_le_of_norm_le (by linarith : (0 : ℝ) ≤ R - 2) hz]))
    hest (fun θ hθ hθc hθR ↦ (hfarR hθ hθc hθR).trans
      (mul_integral_norm_sq_mul_le_mul_integral_inv_cylindricalWeight_mul ω hJw
        (fun z ↦ hKs z _) (fun z ↦ hKt z _) hw hC₁ (hθ.of_le one_le_two) hθc)) hη hηc

end TauCeti.Floer.PSSPlane
