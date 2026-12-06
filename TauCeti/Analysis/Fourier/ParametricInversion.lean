/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Continuous
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Inverse Fourier integrals of parameter-dependent symbols

On a finite-dimensional real inner product space `V`, let `Φ s` be a family of functions on `V`
with values in a complex normed space, depending on a parameter `s`. This file studies the
function of two variables

`(s, x) ↦ 𝓕⁻ (Φ s) x = ∫ 𝐞 ⟪ξ, x⟫ • Φ s ξ dξ`,

as it arises when a solution of an evolution equation is written on the Fourier side, `Φ t` being
the Fourier transform of the solution at time `t`.

* **Joint continuity** (`Real.continuousAt_fourierInv_uncurry_of_dominated`,
  `Real.continuous_fourierInv_uncurry_of_dominated`). If `Φ s ξ` is continuous in `s` for almost
  every `ξ` and dominated near each parameter by an integrable function of `ξ`, then
  `(s, x) ↦ 𝓕⁻ (Φ s) x` is continuous. The phase `𝐞 ⟪ξ, x⟫` has modulus one, so no moment of
  `Φ` is needed.
* **Joint differentiability** (`Real.differentiableAt_fourierInv_uncurry_of_dominated`). For a
  real parameter `t`, if `Φ s ξ` has derivative `Φ' s ξ` in `s`, and `‖Φ' s ξ‖` and
  `‖ξ‖ ‖Φ s ξ‖` are dominated near `t` by an integrable function, then `(t, x) ↦ 𝓕⁻ (Φ t) x` is
  differentiable at `(t, x)`, and its derivative is the inverse Fourier integral of the
  derivative of the symbol in the two variables. In the direction `(a, v)` it is
  `𝓕⁻ (ξ ↦ a • Φ' t ξ + 2πi ⟪ξ, v⟫ • Φ t ξ) x`
  (`Real.fderiv_fourierInv_uncurry_apply_of_dominated`).

The derivative in a direction is again an inverse Fourier integral of a parameter-dependent
symbol, so the two statements can be applied again to it: higher joint regularity of
`(t, x) ↦ 𝓕⁻ (Φ t) x` reduces to bounds on the symbols `a • Φ' + 2πi ⟪·, v⟫ • Φ` and their time
derivatives.

Both statements are dominated convergence (`MeasureTheory.continuousAt_of_dominated`) and
differentiation under the integral sign (`hasFDerivAt_integral_of_dominated_of_fderiv_le`) for the
integrand `𝐞 ⟪ξ, x⟫ • Φ t ξ`, whose derivative in `x` is `2πi ⟪ξ, ·⟫ 𝐞 ⟪ξ, x⟫ • Φ t ξ`
(`Real.hasDerivAt_fourierChar`). The directional derivatives are read off along the lines
`r ↦ (t + r a, x + r v)`, on which the integral is the inverse Fourier integral at `x` of the
symbols `𝐞 (r ⟪ξ, v⟫) • Φ (t + r a)` depending on the single parameter `r`
(`Real.hasDerivAt_fourierInv_of_dominated_loc_of_deriv_le`).
-/

public section

open MeasureTheory Filter Topology Complex
open scoped FourierTransform

namespace Real

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Joint continuity -/

section Continuity

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

/-- **Joint continuity of a parameter-dependent inverse Fourier integral at a point.** If `Φ s`
is a.e. strongly measurable for `s` near `s₀`, dominated there by an integrable function, and
`Φ s ξ` is continuous in `s` at `s₀` for almost every `ξ`, then `(s, x) ↦ 𝓕⁻ (Φ s) x` is
continuous at `(s₀, x₀)` for every `x₀`. -/
theorem continuousAt_fourierInv_uncurry_of_dominated {Φ : X → V → E} {b : V → ℝ} {s₀ : X}
    (hΦ : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (Φ s)) (hbd : ∀ᶠ s in 𝓝 s₀, ∀ᵐ ξ, ‖Φ s ξ‖ ≤ b ξ)
    (hb : Integrable b) (hc : ∀ᵐ ξ, ContinuousAt (Φ · ξ) s₀) (x₀ : V) :
    ContinuousAt (fun p : X × V ↦ 𝓕⁻ (Φ p.1) p.2) (s₀, x₀) := by
  simp only [fourierInv_eq]
  refine continuousAt_of_dominated (F := fun p : X × V ↦ fun ξ ↦ 𝐞 (inner ℝ ξ p.2) • Φ p.1 ξ)
    ?_ ?_ hb ?_
  · filter_upwards [continuousAt_fst.eventually hΦ] with p hp
    exact (continuous_fourierChar.comp
      (continuous_id.inner continuous_const)).aestronglyMeasurable.smul hp
  · filter_upwards [continuousAt_fst.eventually hbd] with p hp
    filter_upwards [hp] with ξ hξ
    rwa [Circle.norm_smul]
  · filter_upwards [hc] with ξ hξ
    have h : ContinuousAt (fun p : X × V ↦ Φ p.1 ξ) (s₀, x₀) :=
      ContinuousAt.comp (g := fun s ↦ Φ s ξ) (f := Prod.fst) hξ continuousAt_fst
    exact ((continuous_fourierChar.comp
      (continuous_const.inner continuous_snd)).continuousAt).smul h

/-- **Joint continuity of a parameter-dependent inverse Fourier integral.** If every `Φ s` is
a.e. strongly measurable, `Φ s ξ` is continuous in `s` for almost every `ξ`, and near every
parameter the `Φ s` are dominated by an integrable function, then `(s, x) ↦ 𝓕⁻ (Φ s) x` is
continuous. -/
theorem continuous_fourierInv_uncurry_of_dominated {Φ : X → V → E}
    (hΦ : ∀ s, AEStronglyMeasurable (Φ s))
    (hbd : ∀ s₀, ∃ b : V → ℝ, Integrable b ∧ ∀ᶠ s in 𝓝 s₀, ∀ᵐ ξ, ‖Φ s ξ‖ ≤ b ξ)
    (hc : ∀ᵐ ξ, Continuous (Φ · ξ)) :
    Continuous fun p : X × V ↦ 𝓕⁻ (Φ p.1) p.2 :=
  continuous_iff_continuousAt.2 fun ⟨s₀, x₀⟩ ↦ by
    obtain ⟨b, hb, hbd⟩ := hbd s₀
    exact continuousAt_fourierInv_uncurry_of_dominated (Eventually.of_forall hΦ) hbd hb
      (hc.mono fun ξ hξ ↦ hξ.continuousAt) x₀

end Continuity

/-! ### Joint differentiability -/

section Differentiability

open VectorFourier

/-- The derivative in `(t, x)` of the inverse Fourier integrand `𝐞 ⟪ξ, x⟫ • Φ t ξ`, without the
phase: `(a, v) ↦ a • Φ' ξ + 2πi ⟪ξ, v⟫ • Φ ξ` for the value `Φ ξ` of the symbol and its time
derivative `Φ' ξ`. The spatial part is minus Mathlib's `VectorFourier.fourierSMulRight`, which is
the spatial derivative of the Fourier integrand, whose phase has the opposite sign. -/
private noncomputable def symbolFDeriv (Φ Φ' : V → E) (ξ : V) : ℝ × V →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ V).smulRight (Φ' ξ) -
    (fourierSMulRight (innerSL ℝ) Φ ξ).comp (ContinuousLinearMap.snd ℝ ℝ V)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem fourierSMulRight_innerSL_apply (Φ : V → E) (ξ y : V) :
    fourierSMulRight (innerSL ℝ) Φ ξ y = -(2 * π * I) • (inner ℝ ξ y • Φ ξ) := by
  rw [fourierSMulRight_apply, innerSL_apply_apply]

private theorem norm_two_pi_I_mul (a : ℝ) : ‖(2 * π * I * a : ℂ)‖ = 2 * π * |a| := by
  simp [abs_of_pos pi_pos]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem symbolFDeriv_apply (Φ Φ' : V → E) (ξ : V) (y : ℝ × V) :
    symbolFDeriv Φ Φ' ξ y = y.1 • Φ' ξ + (2 * π * I * inner ℝ ξ y.2 : ℂ) • Φ ξ := by
  simp only [symbolFDeriv, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    fourierSMulRight_innerSL_apply, ← Complex.coe_smul, smul_smul, neg_mul, neg_smul,
    sub_neg_eq_add]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem norm_symbolFDeriv_le (Φ Φ' : V → E) (ξ : V) :
    ‖symbolFDeriv Φ Φ' ξ‖ ≤ ‖Φ' ξ‖ + 2 * π * (‖ξ‖ * ‖Φ ξ‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [symbolFDeriv_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, norm_two_pi_I_mul]
  have h₁ : |y.1| ≤ ‖y‖ := norm_fst_le y
  have h₂ : |inner ℝ ξ y.2| ≤ ‖ξ‖ * ‖y‖ :=
    (abs_real_inner_le_norm ξ y.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le y) (norm_nonneg ξ))
  have := pi_pos
  calc |y.1| * ‖Φ' ξ‖ + 2 * π * |inner ℝ ξ y.2| * ‖Φ ξ‖
      ≤ ‖y‖ * ‖Φ' ξ‖ + 2 * π * (‖ξ‖ * ‖y‖) * ‖Φ ξ‖ := by gcongr
    _ = (‖Φ' ξ‖ + 2 * π * (‖ξ‖ * ‖Φ ξ‖)) * ‖y‖ := by ring

private theorem aestronglyMeasurable_symbolFDeriv {Φ Φ' : V → E} (hΦ : AEStronglyMeasurable Φ)
    (hΦ' : AEStronglyMeasurable Φ') : AEStronglyMeasurable (symbolFDeriv Φ Φ') :=
  ((StrongDual.smulRightL ℝ (ℝ × V) E
    (ContinuousLinearMap.fst ℝ ℝ V)).continuous.comp_aestronglyMeasurable hΦ').sub
    (((ContinuousLinearMap.compL ℝ (ℝ × V) V E).flip
      (ContinuousLinearMap.snd ℝ ℝ V)).continuous.comp_aestronglyMeasurable
        hΦ.fourierSMulRight)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The derivative in `(t, x)` of the inverse Fourier integrand `𝐞 ⟪ξ, x⟫ • Φ t ξ`. -/
private theorem hasFDerivAt_fourierChar_smul_uncurry {Φ Φ' : ℝ → V → E} {ξ : V} {t : ℝ}
    (hd : HasDerivAt (Φ · ξ) (Φ' t ξ) t) (x : V) :
    HasFDerivAt (fun p : ℝ × V ↦ 𝐞 (inner ℝ ξ p.2) • Φ p.1 ξ)
      (symbolFDeriv (fun η ↦ 𝐞 (inner ℝ η x) • Φ t η) (fun η ↦ 𝐞 (inner ℝ η x) • Φ' t η) ξ)
      (t, x) := by
  have hL : HasFDerivAt (fun p : ℝ × V ↦ inner ℝ ξ p.2)
      ((innerSL ℝ ξ).comp (ContinuousLinearMap.snd ℝ ℝ V)) (t, x) :=
    ((innerSL ℝ ξ).comp (ContinuousLinearMap.snd ℝ ℝ V)).hasFDerivAt
  have hc := (hasDerivAt_fourierChar (inner ℝ ξ x)).hasFDerivAt.comp (t, x) hL
  have hΦ : HasFDerivAt (fun p : ℝ × V ↦ Φ p.1 ξ)
      ((ContinuousLinearMap.fst ℝ ℝ V).smulRight (Φ' t ξ)) (t, x) :=
    (HasFDerivAt.comp (g := fun s ↦ Φ s ξ) (f := Prod.fst) (t, x) hd.hasFDerivAt
      hasFDerivAt_fst).congr_fderiv (by ext <;> simp)
  simp only [Circle.smul_def]
  refine (hc.smul hΦ).congr_fderiv ?_
  ext y
  · simp [symbolFDeriv, smul_comm (_ : ℝ) (_ : ℂ)]
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply,
      add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply, symbolFDeriv, sub_apply,
      smul_apply,
      fourierSMulRight_innerSL_apply]
    simp only [← Complex.coe_smul, smul_smul, smul_eq_mul]
    rw [innerSL_apply_apply, sub_eq_add_neg, ← neg_smul]
    congr 2 <;> ring

/-- **Joint differentiability of a parameter-dependent inverse Fourier integral.** Let `Φ s` be
a.e. strongly measurable for `s` near `t`, with `Φ t` integrable, and let `Φ s ξ` have derivative
`Φ' s ξ` in `s`, with `Φ' t` a.e. strongly measurable. If for `s` in a neighbourhood `S` of `t`
both `‖Φ' s ξ‖` and `‖ξ‖ ‖Φ s ξ‖` are dominated by an integrable function, then
`(s, x) ↦ 𝓕⁻ (Φ s) x` is differentiable at `(t, x)`. Its directional derivatives are
`Real.fderiv_fourierInv_uncurry_apply_of_dominated`. -/
theorem differentiableAt_fourierInv_uncurry_of_dominated {Φ Φ' : ℝ → V → E} {b : V → ℝ} {t : ℝ}
    {S : Set ℝ} (hS : S ∈ 𝓝 t) (hΦ : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (Φ s))
    (hΦt : Integrable (Φ t)) (hΦ' : AEStronglyMeasurable (Φ' t))
    (hbd' : ∀ᵐ ξ, ∀ s ∈ S, ‖Φ' s ξ‖ ≤ b ξ) (hbd : ∀ᵐ ξ, ∀ s ∈ S, ‖ξ‖ * ‖Φ s ξ‖ ≤ b ξ)
    (hb : Integrable b) (hd : ∀ᵐ ξ, ∀ s ∈ S, HasDerivAt (Φ · ξ) (Φ' s ξ) s) (x : V) :
    DifferentiableAt ℝ (fun p : ℝ × V ↦ 𝓕⁻ (Φ p.1) p.2) (t, x) := by
  have hc (x : V) : Continuous fun ξ : V ↦ 𝐞 (inner ℝ ξ x) :=
    continuous_fourierChar.comp (continuous_id.inner continuous_const)
  simp only [fourierInv_eq]
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun p ξ ↦ symbolFDeriv (fun η ↦ 𝐞 (inner ℝ η p.2) • Φ p.1 η)
      (fun η ↦ 𝐞 (inner ℝ η p.2) • Φ' p.1 η) ξ)
    (bound := fun ξ ↦ (1 + 2 * π) * b ξ) (prod_mem_nhds hS Filter.univ_mem) ?_ ?_ ?_ ?_
    (hb.const_mul _) ?_).differentiableAt
  · filter_upwards [continuousAt_fst.eventually hΦ] with p hp
    exact (hc p.2).aestronglyMeasurable.smul hp
  · exact hΦt.mono ((hc x).aestronglyMeasurable.smul hΦt.1) (ae_of_all _ fun ξ ↦ by simp)
  · exact aestronglyMeasurable_symbolFDeriv ((hc x).aestronglyMeasurable.smul hΦt.1)
      ((hc x).aestronglyMeasurable.smul hΦ')
  · filter_upwards [hbd', hbd] with ξ h₁ h₂ p hp
    refine (norm_symbolFDeriv_le _ _ ξ).trans ?_
    simp only [Circle.norm_smul]
    have := h₁ p.1 hp.1
    have := h₂ p.1 hp.1
    nlinarith [pi_pos]
  · filter_upwards [hd] with ξ hξ p hp
    exact hasFDerivAt_fourierChar_smul_uncurry (hξ p.1 hp.1) p.2

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The derivative in `r` of the symbol `𝐞 (r ⟪ξ, v⟫) • Φ (t + r a) ξ` of the inverse Fourier
integral along the line `r ↦ (t + r a, x + r v)`. -/
private theorem hasDerivAt_fourierChar_mul_smul {Φ Φ' : ℝ → V → E} {ξ : V} {t r : ℝ}
    (y : ℝ × V) (hd : HasDerivAt (Φ · ξ) (Φ' (t + r * y.1) ξ) (t + r * y.1)) :
    HasDerivAt (fun r : ℝ ↦ 𝐞 (r * inner ℝ ξ y.2) • Φ (t + r * y.1) ξ)
      (𝐞 (r * inner ℝ ξ y.2) • symbolFDeriv (Φ (t + r * y.1)) (Φ' (t + r * y.1)) ξ y) r := by
  have hlin : HasDerivAt (fun r : ℝ ↦ t + r * y.1) y.1 r := by
    simpa using ((hasDerivAt_id r).mul_const y.1).const_add t
  have hΦ : HasDerivAt (fun r ↦ Φ (t + r * y.1) ξ) (y.1 • Φ' (t + r * y.1) ξ) r :=
    HasDerivAt.scomp (g₁ := fun s ↦ Φ s ξ) (h := fun r ↦ t + r * y.1) r hd hlin
  have hph : HasDerivAt (fun r : ℝ ↦ (𝐞 (r * inner ℝ ξ y.2) : ℂ))
      (2 * π * I * 𝐞 (r * inner ℝ ξ y.2) * inner ℝ ξ y.2) r :=
    (HasDerivAt.scomp (g₁ := fun u ↦ (𝐞 u : ℂ)) (h := fun r ↦ r * inner ℝ ξ y.2) r
      (hasDerivAt_fourierChar (r * inner ℝ ξ y.2))
      (hasDerivAt_mul_const (inner ℝ ξ y.2))).congr_deriv (by rw [Complex.real_smul]; ring)
  simp only [Circle.smul_def, symbolFDeriv_apply]
  refine (hph.smul hΦ).congr_deriv ?_
  rw [smul_add, smul_smul]
  congr 2
  ring

/-- The derivative of a parameter-dependent inverse Fourier integral along the line through
`(t, x)` in the direction `y`. -/
private theorem hasDerivAt_fourierInv_along_line {Φ Φ' : ℝ → V → E} {b : V → ℝ} {t : ℝ}
    {S : Set ℝ} (hS : S ∈ 𝓝 t) (hΦ : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (Φ s))
    (hΦt : Integrable (Φ t)) (hΦ' : AEStronglyMeasurable (Φ' t))
    (hbd' : ∀ᵐ ξ, ∀ s ∈ S, ‖Φ' s ξ‖ ≤ b ξ) (hbd : ∀ᵐ ξ, ∀ s ∈ S, ‖ξ‖ * ‖Φ s ξ‖ ≤ b ξ)
    (hb : Integrable b) (hd : ∀ᵐ ξ, ∀ s ∈ S, HasDerivAt (Φ · ξ) (Φ' s ξ) s) (x : V)
    (y : ℝ × V) :
    HasDerivAt (fun r : ℝ ↦ 𝓕⁻ (Φ (t + r * y.1)) (x + r • y.2))
      (𝓕⁻ (fun ξ ↦ y.1 • Φ' t ξ + (2 * π * I * inner ℝ ξ y.2 : ℂ) • Φ t ξ) x) 0 := by
  -- On the line, the integral is the inverse Fourier integral at `x` of the symbols
  -- `G r = 𝐞 (r ⟪·, y.2⟫) • Φ (t + r y.1)`, which depend on the single parameter `r`.
  set G : ℝ → V → E := fun r ξ ↦ 𝐞 (r * inner ℝ ξ y.2) • Φ (t + r * y.1) ξ with hG
  set G' : ℝ → V → E := fun r ξ ↦
    𝐞 (r * inner ℝ ξ y.2) • symbolFDeriv (Φ (t + r * y.1)) (Φ' (t + r * y.1)) ξ y with hG'
  have hline : Tendsto (fun r : ℝ ↦ t + r * y.1) (𝓝 0) (𝓝 t) := by
    have h : Continuous fun r : ℝ ↦ t + r * y.1 := by fun_prop
    simpa using h.tendsto 0
  have hc (a : ℝ) : Continuous fun ξ : V ↦ 𝐞 (a * inner ℝ ξ y.2) :=
    continuous_fourierChar.comp (continuous_const.mul (continuous_id.inner continuous_const))
  have hm : AEStronglyMeasurable
      (fun ξ ↦ y.1 • Φ' t ξ + (2 * π * I * inner ℝ ξ y.2 : ℂ) • Φ t ξ) := by
    refine (hΦ'.const_smul y.1).add ?_
    exact AEStronglyMeasurable.smul (Continuous.aestronglyMeasurable (by fun_prop)) hΦt.1
  have h := hasDerivAt_fourierInv_of_dominated_loc_of_deriv_le (G := G) (G' := G')
    (b := fun ξ ↦ ((1 + 2 * π) * ‖y‖) * b ξ) (hline hS)
    ((hline.eventually hΦ).mono fun r hr ↦ (hc r).aestronglyMeasurable.smul hr)
    (hΦt.mono ((hc 0).aestronglyMeasurable.smul (by simpa using hΦt.1))
      (ae_of_all _ fun ξ ↦ by simp [hG]))
    ((hc 0).aestronglyMeasurable.smul (by simpa [symbolFDeriv_apply] using hm))
    ?_ (hb.const_mul _) ?_ x
  · convert h using 1
    · funext r
      simp only [hG, fourierInv_eq]
      congr 1 with ξ
      rw [inner_add_right, real_inner_smul_right, AddChar.map_add_eq_mul, mul_smul]
    · simp [hG', fourierInv_eq, symbolFDeriv_apply]
  · filter_upwards [hbd', hbd] with ξ h₁ h₂ r hr
    rw [hG', Circle.norm_smul]
    have := pi_pos
    calc ‖symbolFDeriv (Φ (t + r * y.1)) (Φ' (t + r * y.1)) ξ y‖
        ≤ ‖symbolFDeriv (Φ (t + r * y.1)) (Φ' (t + r * y.1)) ξ‖ * ‖y‖ :=
          (symbolFDeriv _ _ ξ).le_opNorm y
      _ ≤ (‖Φ' (t + r * y.1) ξ‖ + 2 * π * (‖ξ‖ * ‖Φ (t + r * y.1) ξ‖)) * ‖y‖ := by
          gcongr
          exact norm_symbolFDeriv_le _ _ ξ
      _ ≤ (b ξ + 2 * π * b ξ) * ‖y‖ := by
          gcongr
          · exact h₁ _ hr
          · exact h₂ _ hr
      _ = (1 + 2 * π) * ‖y‖ * b ξ := by ring
  · filter_upwards [hd] with ξ hξ r hr
    exact hasDerivAt_fourierChar_mul_smul y (hξ _ hr)

/-- **The directional derivatives of a parameter-dependent inverse Fourier integral.** Under the
hypotheses of `Real.differentiableAt_fourierInv_uncurry_of_dominated`, the derivative of
`(s, x) ↦ 𝓕⁻ (Φ s) x` at `(t, x)` in the direction `(a, v)` is the inverse Fourier integral
`𝓕⁻ (ξ ↦ a • Φ' t ξ + 2πi ⟪ξ, v⟫ • Φ t ξ) x`. -/
theorem fderiv_fourierInv_uncurry_apply_of_dominated {Φ Φ' : ℝ → V → E} {b : V → ℝ} {t : ℝ}
    {S : Set ℝ} (hS : S ∈ 𝓝 t) (hΦ : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (Φ s))
    (hΦt : Integrable (Φ t)) (hΦ' : AEStronglyMeasurable (Φ' t))
    (hbd' : ∀ᵐ ξ, ∀ s ∈ S, ‖Φ' s ξ‖ ≤ b ξ) (hbd : ∀ᵐ ξ, ∀ s ∈ S, ‖ξ‖ * ‖Φ s ξ‖ ≤ b ξ)
    (hb : Integrable b) (hd : ∀ᵐ ξ, ∀ s ∈ S, HasDerivAt (Φ · ξ) (Φ' s ξ) s) (x : V)
    (y : ℝ × V) :
    fderiv ℝ (fun p : ℝ × V ↦ 𝓕⁻ (Φ p.1) p.2) (t, x) y =
      𝓕⁻ (fun ξ ↦ y.1 • Φ' t ξ + (2 * π * I * inner ℝ ξ y.2 : ℂ) • Φ t ξ) x := by
  have hD := (differentiableAt_fourierInv_uncurry_of_dominated hS hΦ hΦt hΦ' hbd' hbd hb hd
    x).hasFDerivAt
  have hl : HasDerivAt (fun r : ℝ ↦ (t, x) + r • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add (t, x)
  have h₁ := (hD.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
  refine h₁.unique ?_
  convert hasDerivAt_fourierInv_along_line hS hΦ hΦt hΦ' hbd' hbd hb hd x y using 1
  funext r
  simp

end Differentiability

end Real
