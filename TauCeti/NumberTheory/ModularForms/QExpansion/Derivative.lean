/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.Analysis.Calculus.EulerDeriv.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Normalized derivatives of raw cusp functions

At nonnegative cusp width, the Euler derivative agrees with the native normalized
upper-half-plane derivative multiplied by the width. The basic cusp-function API
remains independent of the normalized derivative and its modular-form notation.

The first-order Serre cusp formulas `TauCeti.serreEuler`, `TauCeti.serreEuler_apply`,
`TauCeti.UpperHalfPlane.cuspFunction_serreDerivative`, and
`TauCeti.serreEuler_eventuallyEq_cuspFunction_serreDerivative` express the native
Serre step and its analytic germ in this same cusp coordinate.

For a holomorphic function periodic with positive width `h` whose cusp function is meromorphic
at zero,
`cuspFunction_normalizedDerivOfComplex_eventuallyEq` identifies the normalized derivative
with `h⁻¹ q d/dq` near the puncture, and `meromorphicAt_cuspFunction_normalizedDerivOfComplex`
preserves cusp meromorphy. The all-integer Laurent coefficient formula
`laurentQExpansion_normalizedDerivOfComplex_coeff` multiplies coefficient `n` by `n/h`;
`laurentQExpansion_normalizedDerivOfComplex_coeff_zero` is its zero-constant-term specialization.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold Topology

namespace TauCeti.UpperHalfPlane

open _root_.Complex Filter Function Real

open Derivative in
/-- At nonnegative width, the Euler derivative of a cusp pullback is the native
normalized derivative at the logarithmic lift, multiplied by the cusp width. -/
theorem eulerDeriv_cuspFunction {h : ℝ} (hh : 0 ≤ h) {F : ℍ → ℂ} {q : ℂ}
    (hF : 0 < h → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam h q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    TauCeti.eulerDeriv ((UpperHalfPlane.cuspFunction h) F) q =
      (h : ℂ) * D F (UpperHalfPlane.ofComplex
      ((Function.Periodic.invQParam h) q)) := by
  rcases hh.eq_or_lt with rfl | hpos
  · have hcusp := TauCeti.UpperHalfPlane.hasDerivAt_cuspFunction_of_mem_slitPlane hF hq hq1
    have hd := hcusp.deriv
    simp only [Complex.ofReal_zero, zero_div, zero_mul, mul_zero] at hd
    rw [TauCeti.eulerDeriv_apply, smul_eq_mul, hd, mul_zero, Complex.ofReal_zero, zero_mul]
  · have hF := hF hpos
    have hq0 : q ≠ 0 := slitPlane_ne_zero hq
    have him : 0 < ((Function.Periodic.invQParam h) q).im := by
      exact Function.Periodic.im_invQParam_pos_of_norm_lt_one hpos hq1 hq0
    have hcusp := TauCeti.UpperHalfPlane.hasDerivAt_cuspFunction_of_mem_slitPlane
      (fun _ ↦ hF) hq hq1
    rw [TauCeti.eulerDeriv_apply, smul_eq_mul, hcusp.deriv, normalizedDerivOfComplex]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    field_simp [hq0, Complex.two_pi_I_ne_zero]


end TauCeti.UpperHalfPlane

/-! ## Serre derivatives in a cusp coordinate -/

open Complex Filter Function Real UpperHalfPlane Derivative
open scoped Topology Manifold

namespace TauCeti

/-- The Serre derivative written in a cusp coordinate with Eisenstein series `e`. -/
def serreEuler (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) : ℂ :=
  TauCeti.eulerDeriv y q - k / 12 * e q * y q


/-- The Serre derivative in the Euler coordinate evaluated at a point. -/
theorem serreEuler_apply (k : ℂ) (e y : ℂ → ℂ) (q : ℂ) :
    serreEuler k e y q = TauCeti.eulerDeriv y q - k / 12 * e q * y q := (rfl)


namespace UpperHalfPlane

/-- A native Serre derivative pulls back to its Euler-coordinate expression. -/
theorem cuspFunction_serreDerivative (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ) F
      (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) q = serreEuler k
      (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction 1) F) q :=
      by
  have hq0 : q ≠ 0 := slitPlane_ne_zero hq
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0, serreEuler,
    TauCeti.UpperHalfPlane.eulerDeriv_cuspFunction one_pos.le (fun _ ↦ hF) hq hq1,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero (h := 1) hq0]
  simp only [serreDerivative, div_eq_mul_inv, Complex.ofReal_one, one_mul]

end UpperHalfPlane

/-- Near a point of the slit unit disc, `serreEuler k` applied to the width-one cusp function
of `F` agrees as a germ with the width-one cusp function of `serreDerivative k F`. -/
theorem serreEuler_eventuallyEq_cuspFunction_serreDerivative (k : ℂ) {F : ℍ → ℂ} {q : ℂ}
    (hF : AnalyticAt ℂ (F ∘ UpperHalfPlane.ofComplex) (Function.Periodic.invQParam 1 q))
    (hq : q ∈ slitPlane) (hq1 : ‖q‖ < 1) :
    serreEuler k (UpperHalfPlane.cuspFunction 1 EisensteinSeries.E2) ((UpperHalfPlane.cuspFunction
      1) F) =ᶠ[𝓝 q]
      (UpperHalfPlane.cuspFunction 1) (serreDerivative k F) := by
  have hinv := TauCeti.Periodic.analyticAt_invQParam (h := 1) hq
  filter_upwards [hinv.differentiableAt.continuousAt.tendsto.eventually
      hF.eventually_analyticAt, isOpen_slitPlane.mem_nhds hq,
    continuous_norm.continuousAt.eventually_lt continuousAt_const hq1]
    with z hFz hz hz1
  exact (TauCeti.UpperHalfPlane.cuspFunction_serreDerivative k
    ((TauCeti.UpperHalfPlane.mdifferentiableAt_ofComplex_invQParam_iff one_pos
      (slitPlane_ne_zero hz) (by simpa using hz1)).mpr hFz.differentiableAt)
    hz (by simpa using hz1)).symm

end TauCeti

/-! ## Laurent constant coefficient of a normalized derivative -/

open UpperHalfPlane MatrixGroups Filter Topology Function
open scoped Manifold ModularForm

namespace TauCeti.UpperHalfPlane

/-- In the punctured cusp coordinate of width `h`, the normalized derivative is `h⁻¹ q d/dq`. -/
theorem cuspFunction_normalizedDerivOfComplex_eventuallyEq {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) h) :
    cuspFunction h (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝[≠] 0]
      fun q ↦ (h : ℂ)⁻¹ * (q * deriv (cuspFunction h f) q) := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq hqball
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  have him : 0 < (Function.Periodic.invQParam h q).im :=
    Function.Periodic.im_invQParam_pos_of_norm_lt_one hh
      (mem_ball_zero_iff.mp hqball) hq0
  let z : ℍ := ⟨Function.Periodic.invQParam h q, him⟩
  have hz : DifferentiableAt ℂ (f ∘ ofComplex) (z : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (hf z)
  have hcusp : DifferentiableAt ℂ (cuspFunction h f)
      (Function.Periodic.qParam h z) :=
    Function.Periodic.differentiableAt_cuspFunction hh.ne' hper hz
  have hfun : f ∘ ofComplex = fun w ↦
      cuspFunction h f (Function.Periodic.qParam h w) :=
    funext fun w ↦ (Function.Periodic.eq_cuspFunction hh.ne' hper w).symm
  have hderiv : deriv (f ∘ ofComplex) (z : ℂ) =
      deriv (cuspFunction h f) (Function.Periodic.qParam h z) *
        deriv (Function.Periodic.qParam h) z := by
    rw [hfun]
    simpa [Function.comp_def, TauCeti.Periodic.deriv_qParam] using
      (hcusp.hasDerivAt.comp (z : ℂ)
        (TauCeti.Periodic.hasDerivAt_qParam h z)).deriv
  rw [UpperHalfPlane.cuspFunction_of_ne_zero hq0]
  rw [Derivative.normalizedDerivOfComplex, ofComplex_apply_of_im_pos him]
  rw [UpperHalfPlane.coe_mk] at hderiv
  rw [hderiv, TauCeti.Periodic.deriv_qParam,
    Function.Periodic.qParam_right_inv hh.ne' hq0]
  field_simp [show (h : ℂ) ≠ 0 by exact_mod_cast hh.ne']

/-- The normalized derivative of a periodic holomorphic cusp-meromorphic function is
cusp-meromorphic. -/
theorem meromorphicAt_cuspFunction_normalizedDerivOfComplex {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) h)
    (hmero : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction h (Derivative.normalizedDerivOfComplex f)) 0 := by
  exact ((analyticAt_const.meromorphicAt.mul
    (analyticAt_id.meromorphicAt.mul hmero.deriv)).congr
    (cuspFunction_normalizedDerivOfComplex_eventuallyEq hh hf hper).symm)

/-- The normalized derivative multiplies the `k`-th power of the width-`h` parameter by `k/h`.
The formula also holds at width zero, where the parameter is constant. -/
theorem normalizedDerivOfComplex_qParam_pow (h : ℝ) (k : ℕ) :
    Derivative.normalizedDerivOfComplex
        (fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ k) =
      ((k : ℂ) / h) • fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ k := by
  by_cases hh : h = 0
  · simp [hh, Function.Periodic.qParam, Derivative.normalizedDerivOfComplex_const]
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam h τ) :=
    (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe)
  rw [← Pi.pow_def, Derivative.normalizedDerivOfComplex_pow _ k hq]
  have hDq : Derivative.normalizedDerivOfComplex
      (fun τ : ℍ ↦ Function.Periodic.qParam h τ) =
      (h : ℂ)⁻¹ • fun τ : ℍ ↦ Function.Periodic.qParam h τ := by
    funext τ
    rw [Derivative.normalizedDerivOfComplex]
    have heq : ((fun z : ℍ ↦ Function.Periodic.qParam h z) ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        Function.Periodic.qParam h := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]
    rw [heq.deriv_eq, TauCeti.Periodic.deriv_qParam]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hhC]
  rw [hDq]
  ext τ
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, Pi.natCast_apply, smul_eq_mul]
  by_cases hk : k = 0
  · simp [hk]
  have hp : Function.Periodic.qParam h τ ^ (k - 1) * Function.Periodic.qParam h τ =
      Function.Periodic.qParam h τ ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]
  simp only [div_eq_mul_inv]
  calc
    _ = (k : ℂ) * (h : ℂ)⁻¹ *
        (Function.Periodic.qParam h τ ^ (k - 1) * Function.Periodic.qParam h τ) := by ring
    _ = _ := by rw [hp]

private def qParamPowMul (h : ℝ) (k : ℕ) (f : ℍ → ℂ) : ℍ → ℂ :=
  fun τ ↦ Function.Periodic.qParam h τ ^ k * f τ

private theorem qParamPowMul_def (h : ℝ) (k : ℕ) (f : ℍ → ℂ) :
    qParamPowMul h k f = fun τ : ℍ ↦ Function.Periodic.qParam h τ ^ k * f τ := rfl

private def normalizedDerivCuspModel (h : ℝ) (k : ℕ) (f : ℍ → ℂ) : ℂ → ℂ :=
  (fun _ ↦ (h : ℂ)⁻¹) * (id * deriv (cuspFunction h (qParamPowMul h k f)) -
    (fun _ ↦ (k : ℂ)) * cuspFunction h (qParamPowMul h k f))

private theorem normalizedDerivCuspModel_def (h : ℝ) (k : ℕ) (f : ℍ → ℂ) :
    normalizedDerivCuspModel h k f =
      (fun _ ↦ (h : ℂ)⁻¹) * (id * deriv (cuspFunction h (qParamPowMul h k f)) -
        (fun _ ↦ (k : ℂ)) * cuspFunction h (qParamPowMul h k f)) := rfl

private theorem analyticAt_cuspFunction_qParamPowMul_normalizedDeriv
    {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) h)
    (hmero : MeromorphicAt (cuspFunction h f) 0) (k : ℕ)
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0) :
    AnalyticAt ℂ (cuspFunction h (qParamPowMul h k
      (Derivative.normalizedDerivOfComplex f))) 0 ∧
    cuspFunction h (qParamPowMul h k (Derivative.normalizedDerivOfComplex f)) =ᶠ[𝓝 0]
      normalizedDerivCuspModel h k f := by
  let qk : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam h τ ^ k
  let g : ℍ → ℂ := qk * f
  have hgdef : qParamPowMul h k f = g := qParamPowMul_def h k f
  have hqk : MDiff qk := by
    exact ((Function.Periodic.differentiable_qParam.mdifferentiable.comp
      mdifferentiable_coe).pow k)
  have hg : MDiff g := hqk.mul hf
  have hgper : Periodic (g ∘ ofComplex) h := by
    exact TauCeti.UpperHalfPlane.periodic_qParam_pow_mul_comp_ofComplex hper k
  have hA : AnalyticAt ℂ (cuspFunction h g) 0 := by
    exact TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmero hk
  have hB : AnalyticAt ℂ (normalizedDerivCuspModel h k f) 0 := by
    rw [normalizedDerivCuspModel_def]
    exact analyticAt_const.mul ((analyticAt_id.mul hA.deriv).sub (analyticAt_const.mul hA))
  have hDg : Derivative.normalizedDerivOfComplex g =
      ((k : ℂ) / h) • g + qk * Derivative.normalizedDerivOfComplex f := by
    dsimp only [g]
    rw [Derivative.normalizedDerivOfComplex_mul qk f hqk hf,
      normalizedDerivOfComplex_qParam_pow h]
    ext τ
    simp only [qk, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsolve : qk * Derivative.normalizedDerivOfComplex f =
      Derivative.normalizedDerivOfComplex g - ((k : ℂ) / h) • g := by
    rw [hDg]
    abel
  have hDg_cusp := cuspFunction_normalizedDerivOfComplex_eventuallyEq hh hg hgper
  have hsub := UpperHalfPlane.cuspFunction_map₂_eventuallyEq (h := h)
    (fun x y : ℂ ↦ x - y) (Derivative.normalizedDerivOfComplex g)
      (fun τ ↦ ((k : ℂ) / h) * g τ)
  have hsmul := UpperHalfPlane.cuspFunction_map_eventuallyEq (h := h)
    (fun x : ℂ ↦ ((k : ℂ) / h) * x) g
  have heq : cuspFunction h (qk * Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝[≠] 0]
      normalizedDerivCuspModel h k f := by
    rw [hsolve]
    rw [normalizedDerivCuspModel_def, hgdef]
    filter_upwards [hsub, hsmul, hDg_cusp] with q h₁ h₂ h₃
    simp only [Pi.sub_def, Pi.smul_def, smul_eq_mul]
    rw [h₁, h₂, h₃]
    simp only [Pi.mul_apply, id_eq, div_eq_mul_inv]
    ring
  have hcuspB : cuspFunction h (qk * Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝 0]
      normalizedDerivCuspModel h k f :=
    TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
      heq hB.continuousAt
  simpa only [qParamPowMul_def, Pi.mul_apply] using ⟨hB.congr hcuspB.symm, hcuspB⟩

private theorem qExpansion_qParamPowMul_normalizedDeriv {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) h)
    (hmero : MeromorphicAt (cuspFunction h f) 0) (k : ℕ)
    (hk : ((-k : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction h f) 0) :
    qExpansion h (qParamPowMul h k (Derivative.normalizedDerivOfComplex f)) =
      PowerSeries.C (h : ℂ)⁻¹ *
        (PowerSeries.X * PowerSeries.derivative (qExpansion h (qParamPowMul h k f)) -
          PowerSeries.C (k : ℂ) * qExpansion h (qParamPowMul h k f)) := by
  obtain ⟨htwD, hcuspB⟩ :=
    analyticAt_cuspFunction_qParamPowMul_normalizedDeriv hh hf hper hmero k hk
  have hA : AnalyticAt ℂ (cuspFunction h (qParamPowMul h k f)) 0 :=
    TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmero hk
  rw [UpperHalfPlane.qExpansion_eq_taylorSeries htwD,
    UpperHalfPlane.qExpansion_eq_taylorSeries hA]
  rw [TauCeti.taylorSeries_congr hcuspB]
  rw [normalizedDerivCuspModel_def, TauCeti.taylorSeries_mul analyticAt_const
    ((analyticAt_id.mul hA.deriv).sub (analyticAt_const.mul hA)), TauCeti.taylorSeries_const]
  have hid : taylorSeries (id : ℂ → ℂ) 0 = PowerSeries.X := TauCeti.taylorSeries_id
  rw [TauCeti.taylorSeries_sub (analyticAt_id.mul hA.deriv)
    (analyticAt_const.mul hA), TauCeti.taylorSeries_mul analyticAt_id hA.deriv, hid,
    TauCeti.derivative_taylorSeries hA,
    TauCeti.taylorSeries_mul analyticAt_const hA, TauCeti.taylorSeries_const]

/-- The normalized derivative of a periodic holomorphic cusp-meromorphic function multiplies every
integer Laurent coefficient by its index divided by the cusp width. -/
theorem laurentQExpansion_normalizedDerivOfComplex_coeff {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) h)
    (hmero : MeromorphicAt (cuspFunction h f) 0) (n : ℤ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion h
      (Derivative.normalizedDerivOfComplex f)).coeff n =
      ((n : ℂ) / h) * (TauCeti.UpperHalfPlane.laurentQExpansion h f).coeff n := by
  obtain ⟨k, hk⟩ := TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction h f
  obtain ⟨htwD, _⟩ :=
    analyticAt_cuspFunction_qParamPowMul_normalizedDeriv hh hf hper hmero k hk
  have hqeq := qExpansion_qParamPowMul_normalizedDeriv hh hf hper hmero k hk
  have htw := TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmero hk
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hh htwD,
    TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul hh htw,
    HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with hneg
  · simp
  have hidx : ((n - -(k : ℤ)).natAbs : ℤ) = n + k := by
    rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
    omega
  simp only [qParamPowMul_def] at hqeq
  rw [hqeq, PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_X_mul_derivative,
    PowerSeries.coeff_C_mul]
  have hidxC : ((n - -(k : ℤ)).natAbs : ℂ) = (n : ℂ) + k := by
    simpa only [Int.cast_add, Int.cast_natCast] using
      congrArg (fun z : ℤ ↦ (z : ℂ)) hidx
  rw [hidxC]
  simp only [div_eq_mul_inv]
  ring

/-- The normalized derivative of a periodic holomorphic cusp-meromorphic function has zero
constant Laurent coefficient. -/
theorem laurentQExpansion_normalizedDerivOfComplex_coeff_zero {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hf : MDiff f) (hper : Periodic (f ∘ ofComplex) h)
    (hmero : MeromorphicAt (cuspFunction h f) 0) :
    (TauCeti.UpperHalfPlane.laurentQExpansion h
      (Derivative.normalizedDerivOfComplex f)).coeff 0 = 0 := by
  simpa using laurentQExpansion_normalizedDerivOfComplex_coeff hh hf hper hmero 0

end TauCeti.UpperHalfPlane
