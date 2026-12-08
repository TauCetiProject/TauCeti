/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Fourier.FourierCoeffOn
public import TauCeti.Analysis.ODE.TrajectoryOperator.FourierMode
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.ODE.ScalarLinear.Vanishing
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Fourier modes of the operator `∂s + i ∂t - ν(s)` on the cylinder

Let `f : ℝ × ℝ → ℂ` be a `C¹` function of period one in the second variable, a function on the
cylinder `ℝ × S¹`, and let `ν : ℝ → ℝ` be continuous. If `f` solves

`∂s f + i ∂t f = ν(s) f`,

then each Fourier coefficient of its slices, `bₖ(s) = ∫₀¹ e^{-2πikt} f(s, t) dt`, solves the
scalar linear equation `bₖ' = (ν(s) + 2πk) bₖ`, with the coefficient
`TauCeti.fourierModeCoeff ν k` of the `k`-th Fourier mode
(`TauCeti.hasDerivAt_fourierCoeffOn_of_cauchyRiemann`), since `∂t` multiplies the `k`-th
coefficient by `2πik`. Such a solution vanishes identically as soon as it is square integrable on
a half-line where it cannot decay (`TauCeti.eq_zero_of_hasDerivAt_of_integrableOn_Ioi`) or
bounded on a half-line where it must grow exponentially
(`TauCeti.eq_zero_of_hasDerivAt_of_bounded_Iic`); by Parseval's identity, square integrability of
`f` on `S × [0, 1]` passes to each `bₖ` on `S`
(`TauCeti.integrableOn_norm_fourierCoeffOn_slice_sq`). Since a continuous function on the circle is
determined by its Fourier coefficients (`TauCeti.eq_zero_of_fourierCoeffOn_slice_eq_zero`), this
gives a vanishing theorem for `f`: if `ν ≤ c < 2π` near `-∞` and `ν ≥ 0` near `+∞`, and `f` is
bounded near `-∞` and square integrable near `+∞`, then `f = 0`
(`TauCeti.eq_zero_of_cauchyRiemann_of_bounded_of_integrableOn`). The modes `k ≤ -1` grow
exponentially at `-∞`, and the modes `k ≥ 0` cannot decay at `+∞`.

This is the vanishing statement for the kernel of the linearized operator of a Floer plane for a
quadratic Hamiltonian, read on the end of the plane, where the operator is `∂s + i ∂t` minus a
multiple of a cutoff function of `s` alone.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operators `∂s + J ∂t + S(s)` on the cylinder and their
  Fourier modes.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace TauCeti

/-! ### Fourier modes of the slices -/

section Modes

variable {f : ℝ × ℝ → ℂ}

/-- The `k`-th Fourier coefficient of the slices `t ↦ f(s, t)` of a `C¹` function is
differentiable in `s`, with derivative the `k`-th coefficient of the slices of `∂s f`. -/
theorem hasDerivAt_fourierCoeffOn_slice (hf : ContDiff ℝ 1 f) (k : ℤ) (s : ℝ) :
    HasDerivAt (fun s ↦ AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k)
      (AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ fderiv ℝ f (s, t) (1, 0)) k) s := by
  simp only [AddCircle.fourierCoeffOn_eq_integral]
  set e : ℝ → ℂ := fun t ↦ AddCircle.fourier (-k) (t : AddCircle ((1 : ℝ) - 0))
  have he : ContDiff ℝ 1 e := by
    simp only [e, AddCircle.fourier_coe_apply]
    exact ((contDiff_const.mul ofRealCLM.contDiff).div_const _).cexp
  refine (hasDerivAt_intervalIntegral_of_contDiffAt (G := fun z ↦ e z.2 • f z)
    (r := fun t ↦ e t • fderiv ℝ f (s, t) (1, 0))
    (fun t _ ↦ ((he.comp contDiff_snd).smul hf).contDiffAt) fun t _ ↦ ?_).const_smul _
  refine HasDerivAt.const_smul (e t) ?_
  simpa only [Function.comp_def] using
    ((hf.differentiable one_ne_zero) (s, t)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))

/-- **The `∂t` derivative multiplies the Fourier coefficients by `2πik`.** For a `C¹` function of
period one in the second variable, the `k`-th Fourier coefficient of the slices of `∂t f` is
`2πik` times that of the slices of `f`. -/
theorem fourierCoeffOn_slice_fderiv_snd (hf : ContDiff ℝ 1 f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) (k : ℤ) (s : ℝ) :
    AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ fderiv ℝ f (s, t) (0, 1)) k =
      2 * π * I * k * AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k := by
  have hslice (t : ℝ) : HasDerivAt (fun t ↦ f (s, t)) (fderiv ℝ f (s, t) (0, 1)) t := by
    simpa only [Function.comp_def] using
      ((hf.differentiable one_ne_zero) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h := fourierCoeffOn_iteratedDeriv (T := 1) (k := 1) (j := 1) (f := fun t ↦ f (s, t))
    (hf.comp (contDiff_const.prodMk contDiff_id)) (fun t ↦ hper s t) 0 k le_rfl
  have hd : iteratedDeriv 1 (fun t ↦ f (s, t)) = fun t ↦ fderiv ℝ f (s, t) (0, 1) := by
    rw [iteratedDeriv_one]
    exact funext fun t ↦ (hslice t).deriv
  rw [hd, pow_one, ofReal_one, div_one] at h
  convert h using 2 <;> simp

/-- **The Fourier modes of a solution of `∂s f + i ∂t f = ν(s) f`.** For a `C¹` function `f` of
period one in the second variable with `∂s f + i ∂t f = ν(s) f`, the `k`-th Fourier coefficient
`bₖ(s)` of its slices solves `bₖ' = (ν(s) + 2πk) bₖ`. -/
theorem hasDerivAt_fourierCoeffOn_of_cauchyRiemann (hf : ContDiff ℝ 1 f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {ν : ℝ → ℝ}
    (hν : ∀ z, fderiv ℝ f z (1, 0) + I * fderiv ℝ f z (0, 1) = ν z.1 * f z) (k : ℤ) (s : ℝ) :
    HasDerivAt (fun s ↦ AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k)
      (fourierModeCoeff ν k s * AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k) s := by
  convert hasDerivAt_fourierCoeffOn_slice hf k s using 1
  have hc (v : ℝ × ℝ) : Continuous fun t ↦ fderiv ℝ f (s, t) v :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id)
  have hfs : Continuous fun t ↦ f (s, t) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  -- `∂s f = ν f - i ∂t f` on the slice.
  have heq : (fun t ↦ fderiv ℝ f (s, t) (1, 0)) =
      fun t ↦ (ν s : ℂ) * f (s, t) - I * fderiv ℝ f (s, t) (0, 1) := by
    funext t
    rw [eq_sub_iff_add_eq, hν (s, t)]
  rw [heq, fourierCoeffOn_sub zero_lt_one (f := fun t ↦ (ν s : ℂ) * f (s, t))
    (g := fun t ↦ I * fderiv ℝ f (s, t) (0, 1))
    ((continuous_const.mul hfs).intervalIntegrable _ _)
    ((continuous_const.mul (hc _)).intervalIntegrable _ _),
    AddCircle.fourierCoeffOn_const_mul, AddCircle.fourierCoeffOn_const_mul,
    fourierCoeffOn_slice_fderiv_snd hf hper, fourierModeCoeff_def]
  push_cast
  linear_combination (2 * π * k * AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k) * I_sq

end Modes

/-! ### Vanishing theorems -/

section Vanishing

variable {f : ℝ × ℝ → ℂ}

/-- **Square integrability of the Fourier coefficients of the slices.** For a continuous `f`,
square integrability on `S × [0, 1]` gives square integrability on `S` of each Fourier coefficient
of the slices `t ↦ f(s, t)`, since by Parseval's identity one coefficient is at most the mean
square of the slice. -/
theorem integrableOn_norm_fourierCoeffOn_slice_sq (hf : Continuous f) {S : Set ℝ}
    (hS : MeasurableSet S) (hi : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (S ×ˢ Icc 0 1)) (k : ℤ) :
    IntegrableOn (fun s ↦ ‖AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k‖ ^ 2) S := by
  have hprod : Integrable (fun z ↦ ‖f z‖ ^ 2)
      ((volume.restrict S).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  have hb : Continuous fun s ↦ AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k := by
    simp only [AddCircle.fourierCoeffOn_eq_integral]
    have hc : Continuous fun z : ℝ × ℝ ↦ AddCircle.fourier (-k) (z.2 : AddCircle ((1 : ℝ) - 0)) :=
      (AddCircle.fourier (-k)).continuous.comp ((AddCircle.continuous_mk' _).comp continuous_snd)
    exact continuous_const.smul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc.smul hf) 0 1)
  have hint := hprod.integral_prod_left
  refine hint.mono' (hb.norm.pow 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem hS fun s _ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  -- By Parseval's identity one coefficient is at most the mean square of the slice.
  have hfs : Continuous fun t ↦ f (s, t) := hf.comp (continuous_const.prodMk continuous_id)
  have h := le_hasSum (AddCircle.hasSum_sq_fourierCoeffOn zero_lt_one
    (hfs.memLp_restrict_Ioc 2)) k fun _ _ ↦ sq_nonneg _
  refine h.trans (le_of_eq ?_)
  rw [sub_zero, inv_one, one_smul, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

/-- **Fourier uniqueness on the cylinder.** A continuous function of period one in the second
variable whose slices have vanishing Fourier coefficients on `[0, 1]` vanishes. -/
theorem eq_zero_of_fourierCoeffOn_slice_eq_zero (hf : Continuous f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t))
    (h : ∀ k s, AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k = 0) : f = 0 := by
  funext ⟨s, t⟩
  have hfs : Continuous fun t ↦ f (s, t) := hf.comp (continuous_const.prodMk continuous_id)
  have heq := eqOn_Icc_of_fourierCoeffOn_eq zero_lt_one hfs.continuousOn continuousOn_const
    (g := fun _ ↦ (0 : ℂ)) fun k ↦ by
      rw [h k s, AddCircle.fourierCoeffOn_eq_integral]
      simp
  -- Reduce `t` to `[0, 1)` by periodicity.
  have hper' : Function.Periodic (fun t ↦ f (s, t)) 1 := fun t ↦ hper s t
  have h : f (s, Int.fract t) = 0 := heq ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h2 := (hper'.int_mul ⌊t⌋) (Int.fract t)
  simp only [mul_one, Int.fract_add_floor] at h2
  simpa [h2] using h

/-- **Vanishing of solutions of `∂s f + i ∂t f = ν(s) f` bounded at `-∞`.** Let `f` be a `C¹`
function of period one in the second variable with `∂s f + i ∂t f = ν(s) f` for a continuous `ν`
with `ν ≤ c` on `(-∞, s₁]` for some `c < 2π` and `ν ≥ 0` on `[s₂, ∞)`. If `f` is bounded on
`(-∞, s₁] × ℝ` and square integrable on `(s₂, ∞) × [0, 1]`, then `f = 0`. -/
theorem eq_zero_of_cauchyRiemann_of_bounded_of_integrableOn (hf : ContDiff ℝ 1 f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {ν : ℝ → ℝ} (hνc : Continuous ν)
    (hν : ∀ z, fderiv ℝ f z (1, 0) + I * fderiv ℝ f z (0, 1) = ν z.1 * f z) {s₁ s₂ c : ℝ}
    (hc : c < 2 * π) (h₁ : ∀ s ≤ s₁, ν s ≤ c) (h₂ : ∀ s, s₂ ≤ s → 0 ≤ ν s) {C : ℝ}
    (hC : ∀ s ≤ s₁, ∀ t, ‖f (s, t)‖ ≤ C)
    (hi : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (Ioi s₂ ×ˢ Icc 0 1)) : f = 0 := by
  refine eq_zero_of_fourierCoeffOn_slice_eq_zero hf.continuous hper fun k s ↦ ?_
  have hb (s : ℝ) := (hasDerivAt_fourierCoeffOn_of_cauchyRiemann hf hper hν k s).congr_deriv
    Complex.real_smul.symm
  have hμ : Continuous (fourierModeCoeff ν k) := by
    rw [show fourierModeCoeff ν k = fun s ↦ ν s + 2 * π * k from funext (fourierModeCoeff_def ν k)]
    exact hνc.add continuous_const
  suffices hz : (fun s ↦ AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k) = 0 by
    simpa using congrFun hz s
  rcases le_or_gt 0 k with hk | hk
  · -- `k ≥ 0`: the mode cannot decay at `+∞`.
    refine eq_zero_of_hasDerivAt_of_integrableOn_Ioi hμ hb (s₀ := s₂) (fun s hs ↦ ?_)
      (integrableOn_norm_fourierCoeffOn_slice_sq hf.continuous measurableSet_Ioi hi k)
    have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    rw [fourierModeCoeff_def]
    nlinarith [h₂ s hs, Real.pi_pos]
  · -- `k ≤ -1`: the mode grows exponentially at `-∞`.
    refine eq_zero_of_hasDerivAt_of_bounded_Iic hμ hb (s₀ := s₁) (δ := 2 * π - c)
      (sub_pos.2 hc) (fun s hs ↦ ?_) (C := C) fun s hs ↦
        norm_fourierCoeffOn_le zero_lt_one (fun t _ ↦ hC s hs t) k
    have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    rw [fourierModeCoeff_def]
    nlinarith [h₁ s hs, Real.pi_pos]

end Vanishing


end TauCeti
