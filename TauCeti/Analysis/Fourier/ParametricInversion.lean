/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.ContinuousFamily
import TauCeti.Analysis.Fourier.Continuous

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
* **Joint differentiability** (`Real.hasFDerivAt_fourierInv_uncurry_of_dominated`). For a real
  parameter `t`, if `Φ s ξ` has derivative `Φ' s ξ` in `s`, and `‖Φ' s ξ‖` and `‖ξ‖ ‖Φ s ξ‖` are
  dominated near `t` by an integrable function, then `(t, x) ↦ 𝓕⁻ (Φ t) x` is differentiable at
  `(t, x)`, and its derivative is the inverse Fourier integral of the derivative of the symbol in
  the two variables. In the direction `(a, v)` it is `𝓕⁻ (ξ ↦ a • Φ' t ξ + 2πi ⟪ξ, v⟫ • Φ t ξ) x`
  (`Real.fderiv_fourierInv_uncurry_apply_of_dominated`).
* **Rapidly decreasing families** (`TauCeti.IsRapidlyDecreasingFamily`). A jointly continuous
  family of symbols whose moments of every order are dominated, near every time, by integrable
  functions. Their inverse Fourier integrals are jointly continuous
  (`TauCeti.IsRapidlyDecreasingFamily.continuous_fourierInv`); when the time derivative is again
  such a family they are differentiable
  (`TauCeti.IsRapidlyDecreasingFamily.differentiable_fourierInv`), and the symbols of the
  directional derivatives form such a family too
  (`TauCeti.IsRapidlyDecreasingFamily.directional`). The class is closed under sums and under
  multiplication by continuous symbols of polynomial growth, and contains every continuous family
  of Schwartz functions (`TauCeti.isRapidlyDecreasingFamily_schwartzMap`).

The derivative in a direction is again an inverse Fourier integral of a parameter-dependent
symbol, so the two statements can be applied again to it: higher joint regularity of
`(t, x) ↦ 𝓕⁻ (Φ t) x` reduces to bounds on the symbols `a • Φ' + 2πi ⟪·, v⟫ • Φ` and their time
derivatives. If `Φ` and its time derivatives up to the required order are rapidly decreasing
families, these bounds hold (`TauCeti.IsRapidlyDecreasingFamily.directional`).

Both statements are dominated convergence (`MeasureTheory.continuousAt_of_dominated`) and
differentiation under the integral sign (`hasFDerivAt_integral_of_dominated_of_fderiv_le`) for the
integrand `𝐞 ⟪ξ, x⟫ • Φ t ξ`, whose derivative in `x` is `2πi ⟪ξ, ·⟫ 𝐞 ⟪ξ, x⟫ • Φ t ξ`
(`Real.hasDerivAt_fourierChar`). The directional derivatives are read off from the integral of
these derivatives with `ContinuousLinearMap.integral_apply`.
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
    exact (continuous_fourierChar_inner_right p.2).aestronglyMeasurable.smul hp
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
/-- The unfolding of `symbolFDeriv`, in the form in which the derivatives below are stated. -/
private theorem symbolFDeriv_def (Φ Φ' : V → E) :
    symbolFDeriv Φ Φ' = fun ξ ↦ (ContinuousLinearMap.fst ℝ ℝ V).smulRight (Φ' ξ) -
      (fourierSMulRight (innerSL ℝ) Φ ξ).comp (ContinuousLinearMap.snd ℝ ℝ V) :=
  rfl

private theorem norm_two_pi_I_mul (a : ℝ) : ‖(2 * π * I * a : ℂ)‖ = 2 * π * |a| := by
  simp [abs_of_pos pi_pos]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem symbolFDeriv_apply (Φ Φ' : V → E) (ξ : V) (y : ℝ × V) :
    symbolFDeriv Φ Φ' ξ y = y.1 • Φ' ξ + (2 * π * I * inner ℝ ξ y.2 : ℂ) • Φ ξ := by
  simp only [symbolFDeriv, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    fourierSMulRight_apply, innerSL_apply_apply ℝ, ← Complex.coe_smul, smul_smul, neg_mul, neg_smul,
    sub_neg_eq_add]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem norm_symbolFDeriv_le (Φ Φ' : V → E) (ξ : V) :
    ‖symbolFDeriv Φ Φ' ξ‖ ≤ ‖Φ' ξ‖ + 2 * π * (‖ξ‖ * ‖Φ ξ‖) := by
  rw [symbolFDeriv]
  refine (norm_sub_le (E := ℝ × V →L[ℝ] E) _ _).trans (add_le_add ?_ ?_)
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ V)
  · refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ V))).trans ?_
    refine (norm_fourierSMulRight_le (innerSL ℝ) Φ ξ).trans ?_
    have := pi_pos
    calc 2 * π * ‖innerSL ℝ (E := V)‖ * ‖ξ‖ * ‖Φ ξ‖ ≤ 2 * π * 1 * ‖ξ‖ * ‖Φ ξ‖ := by
          gcongr
          exact norm_innerSL_le ℝ
      _ = 2 * π * (‖ξ‖ * ‖Φ ξ‖) := by ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The domination of `‖Φ'‖` and `‖ξ‖ ‖Φ‖` by `b` gives the domination of the derivative symbol by
`(1 + 2π) b`. -/
private theorem norm_symbolFDeriv_le_of_le {Φ Φ' : V → E} {ξ : V} {b : ℝ} (h₁ : ‖Φ' ξ‖ ≤ b)
    (h₂ : ‖ξ‖ * ‖Φ ξ‖ ≤ b) : ‖symbolFDeriv Φ Φ' ξ‖ ≤ (1 + 2 * π) * b := by
  refine (norm_symbolFDeriv_le Φ Φ' ξ).trans ?_
  nlinarith [pi_pos]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The derivative symbol is linear in the symbol, so multiplying by the phase commutes with it. -/
private theorem symbolFDeriv_fourierChar_smul (Φ Φ' : V → E) (x ξ : V) :
    symbolFDeriv (fun η ↦ 𝐞 (inner ℝ η x) • Φ η) (fun η ↦ 𝐞 (inner ℝ η x) • Φ' η) ξ =
      𝐞 (inner ℝ ξ x) • symbolFDeriv Φ Φ' ξ := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp only [symbolFDeriv_apply, Circle.smul_def, FunLike.coe_smul, Pi.smul_apply,
    smul_add]
  rw [smul_comm y.1, smul_comm (2 * π * I * inner ℝ ξ y.2 : ℂ)]

private theorem aestronglyMeasurable_symbolFDeriv {Φ Φ' : V → E} (hΦ : AEStronglyMeasurable Φ)
    (hΦ' : AEStronglyMeasurable Φ') : AEStronglyMeasurable (symbolFDeriv Φ Φ') :=
  ((StrongDual.smulRightL ℝ (ℝ × V) E
    (ContinuousLinearMap.fst ℝ ℝ V)).continuous.comp_aestronglyMeasurable hΦ').sub
    (((ContinuousLinearMap.compL ℝ (ℝ × V) V E).flip
      (ContinuousLinearMap.snd ℝ ℝ V)).continuous.comp_aestronglyMeasurable
        hΦ.fourierSMulRight)

/-- `ContinuousLinearMap.integral_apply` for a family dominated by an integrable function. It is
stated over an abstract domain `H`: for `H = ℝ × V`, elaborating `Integrable` directly at the type
`ℝ × V →L[ℝ] E` fails to find its `ContinuousENorm` instance. -/
private theorem integral_apply_of_norm_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : V → H →L[ℝ] E} {b : V → ℝ} (hb : Integrable b) (hφ : AEStronglyMeasurable φ)
    (h : ∀ᵐ ξ, ‖φ ξ‖ ≤ b ξ) (y : H) : (∫ ξ, φ ξ) y = ∫ ξ, φ ξ y :=
  ContinuousLinearMap.integral_apply (hb.mono' hφ h) y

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
  refine (hc.smul hΦ).congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  rw [symbolFDeriv_apply]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply ℝ, Complex.real_smul,
    smul_smul]
  -- Both sides are now `𝐞 • y.1 • Φ' + c • Φ`, with the two scalars `c` equal up to `ring`.
  rw [smul_comm y.1]
  congr 2
  ring

/-- **Joint differentiability of a parameter-dependent inverse Fourier integral.** Let `Φ s` be
a.e. strongly measurable for `s` near `t`, with `Φ t` integrable, and let `Φ s ξ` have derivative
`Φ' s ξ` in `s`, with `Φ' t` a.e. strongly measurable. If for `s` in a neighbourhood `S` of `t`
both `‖Φ' s ξ‖` and `‖ξ‖ ‖Φ s ξ‖` are dominated by an integrable function, then
`(s, x) ↦ 𝓕⁻ (Φ s) x` has at `(t, x)` the derivative `(a, v) ↦ 𝓕⁻ (a • Φ' t - L v) x`, where
`L v ξ = -2πi ⟪ξ, v⟫ • Φ t ξ` is Mathlib's `VectorFourier.fourierSMulRight`. In a direction this is
`Real.fderiv_fourierInv_uncurry_apply_of_dominated`. -/
theorem hasFDerivAt_fourierInv_uncurry_of_dominated {Φ Φ' : ℝ → V → E} {b : V → ℝ} {t : ℝ}
    {S : Set ℝ} (hS : S ∈ 𝓝 t) (hΦ : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (Φ s))
    (hΦt : Integrable (Φ t)) (hΦ' : AEStronglyMeasurable (Φ' t))
    (hbd' : ∀ᵐ ξ, ∀ s ∈ S, ‖Φ' s ξ‖ ≤ b ξ) (hbd : ∀ᵐ ξ, ∀ s ∈ S, ‖ξ‖ * ‖Φ s ξ‖ ≤ b ξ)
    (hb : Integrable b) (hd : ∀ᵐ ξ, ∀ s ∈ S, HasDerivAt (Φ · ξ) (Φ' s ξ) s) (x : V) :
    HasFDerivAt (fun p : ℝ × V ↦ 𝓕⁻ (Φ p.1) p.2)
      (𝓕⁻ (fun ξ ↦ (ContinuousLinearMap.fst ℝ ℝ V).smulRight (Φ' t ξ) -
        (fourierSMulRight (innerSL ℝ) (Φ t) ξ).comp (ContinuousLinearMap.snd ℝ ℝ V)) x)
      (t, x) := by
  rw [← symbolFDeriv_def]
  simp only [fourierInv_eq]
  have hc := continuous_fourierChar_inner_right (V := V)
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun p ξ ↦ symbolFDeriv (fun η ↦ 𝐞 (inner ℝ η p.2) • Φ p.1 η)
      (fun η ↦ 𝐞 (inner ℝ η p.2) • Φ' p.1 η) ξ)
    (bound := fun ξ ↦ (1 + 2 * π) * b ξ) (prod_mem_nhds hS Filter.univ_mem) ?_ ?_ ?_ ?_
    (hb.const_mul _) ?_).congr_fderiv
    (integral_congr_ae (ae_of_all _ fun ξ ↦ symbolFDeriv_fourierChar_smul _ _ x ξ))
  · filter_upwards [continuousAt_fst.eventually hΦ] with p hp
    exact (hc p.2).aestronglyMeasurable.smul hp
  · exact hΦt.fourierChar_smul (by fun_prop)
  · exact aestronglyMeasurable_symbolFDeriv ((hc x).aestronglyMeasurable.smul hΦt.1)
      ((hc x).aestronglyMeasurable.smul hΦ')
  · filter_upwards [hbd', hbd] with ξ h₁ h₂ p hp
    refine norm_symbolFDeriv_le_of_le ?_ ?_
    · simpa only [Circle.norm_smul] using h₁ p.1 hp.1
    · simpa only [Circle.norm_smul] using h₂ p.1 hp.1
  · filter_upwards [hd] with ξ hξ p hp
    exact hasFDerivAt_fourierChar_smul_uncurry (hξ p.1 hp.1) p.2

/-- **Joint differentiability of a parameter-dependent inverse Fourier integral.** Under the
hypotheses of `Real.hasFDerivAt_fourierInv_uncurry_of_dominated`, `(s, x) ↦ 𝓕⁻ (Φ s) x` is
differentiable at `(t, x)`. -/
theorem differentiableAt_fourierInv_uncurry_of_dominated {Φ Φ' : ℝ → V → E} {b : V → ℝ} {t : ℝ}
    {S : Set ℝ} (hS : S ∈ 𝓝 t) (hΦ : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (Φ s))
    (hΦt : Integrable (Φ t)) (hΦ' : AEStronglyMeasurable (Φ' t))
    (hbd' : ∀ᵐ ξ, ∀ s ∈ S, ‖Φ' s ξ‖ ≤ b ξ) (hbd : ∀ᵐ ξ, ∀ s ∈ S, ‖ξ‖ * ‖Φ s ξ‖ ≤ b ξ)
    (hb : Integrable b) (hd : ∀ᵐ ξ, ∀ s ∈ S, HasDerivAt (Φ · ξ) (Φ' s ξ) s) (x : V) :
    DifferentiableAt ℝ (fun p : ℝ × V ↦ 𝓕⁻ (Φ p.1) p.2) (t, x) :=
  (hasFDerivAt_fourierInv_uncurry_of_dominated hS hΦ hΦt hΦ' hbd' hbd hb hd x).differentiableAt

/-- **The directional derivatives of a parameter-dependent inverse Fourier integral.** Under the
hypotheses of `Real.hasFDerivAt_fourierInv_uncurry_of_dominated`, the derivative of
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
  rw [(hasFDerivAt_fourierInv_uncurry_of_dominated hS hΦ hΦt hΦ' hbd' hbd hb hd x).fderiv]
  rw [← symbolFDeriv_def]
  have ht := mem_of_mem_nhds hS
  rw [fourierInv_eq, integral_apply_of_norm_le
    (φ := fun ξ ↦ 𝐞 (inner ℝ ξ x) • symbolFDeriv (Φ t) (Φ' t) ξ) (hb.const_mul (1 + 2 * π))
    ((continuous_fourierChar_inner_right x).aestronglyMeasurable.smul
      (aestronglyMeasurable_symbolFDeriv hΦt.1 hΦ')) ?_, fourierInv_eq]
  · simp [symbolFDeriv_apply, Circle.smul_def]
  · filter_upwards [hbd', hbd] with ξ h₁ h₂
    rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
    exact norm_symbolFDeriv_le_of_le (h₁ t ht) (h₂ t ht)

end Differentiability

end Real

/-! ### Rapidly decreasing families of symbols -/

namespace TauCeti

open Real

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A family of symbols `Φ t` on `V`, depending on a real time `t`, is *rapidly decreasing* if it
is jointly continuous in `(t, ξ)` and, near every time, its moments `‖ξ‖ⁿ ‖Φ s ξ‖` of every order
are dominated by an integrable function of `ξ`. -/
structure IsRapidlyDecreasingFamily (Φ : ℝ → V → E) : Prop where
  /-- The family is jointly continuous in time and frequency. -/
  continuous : Continuous (Function.uncurry Φ)
  /-- Near every time, the moments of every order are dominated by an integrable function. -/
  exists_integrable_bound (t : ℝ) (n : ℕ) :
    ∃ b : V → ℝ, Integrable b ∧ ∀ᶠ s in 𝓝 t, ∀ ξ, ‖ξ‖ ^ n * ‖Φ s ξ‖ ≤ b ξ

namespace IsRapidlyDecreasingFamily

variable {Φ Φ' Ψ : ℝ → V → E}

omit [NormedSpace ℂ E] in
theorem aestronglyMeasurable (hΦ : IsRapidlyDecreasingFamily Φ) (t : ℝ) :
    AEStronglyMeasurable (Φ t) :=
  (hΦ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

omit [NormedSpace ℂ E] in
/-- The bound of order `0`: near every time, the family itself is dominated by an integrable
function. -/
theorem exists_integrable_bound_norm (hΦ : IsRapidlyDecreasingFamily Φ) (t : ℝ) :
    ∃ b : V → ℝ, Integrable b ∧ ∀ᶠ s in 𝓝 t, ∀ ξ, ‖Φ s ξ‖ ≤ b ξ := by
  simpa only [pow_zero, one_mul] using hΦ.exists_integrable_bound t 0

omit [NormedSpace ℂ E] in
theorem integrable (hΦ : IsRapidlyDecreasingFamily Φ) (t : ℝ) : Integrable (Φ t) := by
  obtain ⟨b, hb, hbd⟩ := hΦ.exists_integrable_bound_norm t
  exact hb.mono' (hΦ.aestronglyMeasurable t) (ae_of_all _ hbd.self_of_nhds)

omit [NormedSpace ℂ E] in
theorem add (hΦ : IsRapidlyDecreasingFamily Φ) (hΨ : IsRapidlyDecreasingFamily Ψ) :
    IsRapidlyDecreasingFamily fun t ξ ↦ Φ t ξ + Ψ t ξ := by
  refine ⟨hΦ.continuous.add hΨ.continuous, fun t n ↦ ?_⟩
  obtain ⟨b₁, hb₁, h₁⟩ := hΦ.exists_integrable_bound t n
  obtain ⟨b₂, hb₂, h₂⟩ := hΨ.exists_integrable_bound t n
  refine ⟨b₁ + b₂, hb₁.add hb₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂ ξ
  calc ‖ξ‖ ^ n * ‖Φ s ξ + Ψ s ξ‖ ≤ ‖ξ‖ ^ n * ‖Φ s ξ‖ + ‖ξ‖ ^ n * ‖Ψ s ξ‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ b₁ ξ + b₂ ξ := add_le_add (hs₁ ξ) (hs₂ ξ)

/-- Multiplication by a continuous symbol of polynomial growth `‖m ξ‖ ≤ K (1 + ‖ξ‖)ᵏ` keeps a
family rapidly decreasing. -/
theorem smul_left (hΦ : IsRapidlyDecreasingFamily Φ) {m : V → ℂ} (hm : Continuous m) {K : ℝ}
    {k : ℕ} (hmK : ∀ ξ, ‖m ξ‖ ≤ K * (1 + ‖ξ‖) ^ k) :
    IsRapidlyDecreasingFamily fun t ξ ↦ m ξ • Φ t ξ := by
  refine ⟨(hm.comp continuous_snd).smul hΦ.continuous, fun t n ↦ ?_⟩
  obtain ⟨b₁, hb₁, h₁⟩ := hΦ.exists_integrable_bound t n
  obtain ⟨b₂, hb₂, h₂⟩ := hΦ.exists_integrable_bound t (n + k)
  set C := max K 0 * 2 ^ (k - 1)
  have hC : 0 ≤ C := by positivity
  refine ⟨fun ξ ↦ C * (b₁ ξ + b₂ ξ), (hb₁.add hb₂).const_mul _, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂ ξ
  have hm' : ‖m ξ‖ ≤ C * (1 + ‖ξ‖ ^ k) := calc
    ‖m ξ‖ ≤ max K 0 * (1 + ‖ξ‖) ^ k :=
      (hmK ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    _ ≤ max K 0 * (2 ^ (k - 1) * (1 ^ k + ‖ξ‖ ^ k)) :=
      mul_le_mul_of_nonneg_left (add_pow_le zero_le_one (norm_nonneg ξ) k) (le_max_right _ _)
    _ = C * (1 + ‖ξ‖ ^ k) := by rw [one_pow, mul_assoc]
  rw [norm_smul]
  calc ‖ξ‖ ^ n * (‖m ξ‖ * ‖Φ s ξ‖) ≤ ‖ξ‖ ^ n * (C * (1 + ‖ξ‖ ^ k) * ‖Φ s ξ‖) := by gcongr
    _ = C * (‖ξ‖ ^ n * ‖Φ s ξ‖ + ‖ξ‖ ^ (n + k) * ‖Φ s ξ‖) := by ring
    _ ≤ C * (b₁ ξ + b₂ ξ) := mul_le_mul_of_nonneg_left (add_le_add (hs₁ ξ) (hs₂ ξ)) hC

/-- The symbols `y.1 • Φ' + 2πi ⟪ξ, y.2⟫ • Φ` of the directional derivatives of
`(t, x) ↦ 𝓕⁻ (Φ t) x`, for a family `Φ` with time derivative `Φ'`, form a rapidly decreasing
family. -/
theorem directional (hΦ : IsRapidlyDecreasingFamily Φ) (hΦ' : IsRapidlyDecreasingFamily Φ')
    (y : ℝ × V) : IsRapidlyDecreasingFamily
      fun t ξ ↦ y.1 • Φ' t ξ + (2 * π * I * inner ℝ ξ y.2 : ℂ) • Φ t ξ := by
  refine (hΦ'.smul_left (m := fun _ ↦ (y.1 : ℂ)) continuous_const (K := ‖(y.1 : ℂ)‖) (k := 0)
    (fun ξ ↦ by simp)).add (hΦ.smul_left (by fun_prop) (K := 2 * π * ‖y.2‖) (k := 1) fun ξ ↦ ?_)
  rw [norm_two_pi_I_mul, pow_one]
  have := abs_real_inner_le_norm ξ y.2
  have := pi_pos
  nlinarith [norm_nonneg ξ, norm_nonneg y.2]

omit [NormedSpace ℂ E] in
/-- At every time, the bounds of order `0` for the time derivative `Φ'` and of order `1` for `Φ`
dominate the hypotheses of `Real.hasFDerivAt_fourierInv_uncurry_of_dominated`. -/
private theorem exists_dominated (hΦ : IsRapidlyDecreasingFamily Φ)
    (hΦ' : IsRapidlyDecreasingFamily Φ') (t : ℝ) :
    ∃ S ∈ 𝓝 t, ∃ b : V → ℝ, Integrable b ∧ (∀ ξ, ∀ s ∈ S, ‖Φ' s ξ‖ ≤ b ξ) ∧
      ∀ ξ, ∀ s ∈ S, ‖ξ‖ * ‖Φ s ξ‖ ≤ b ξ := by
  obtain ⟨b₀, hb₀, h₀⟩ := hΦ'.exists_integrable_bound_norm t
  obtain ⟨b₁, hb₁, h₁⟩ := hΦ.exists_integrable_bound t 1
  refine ⟨_, h₀.and h₁, b₀ + b₁, hb₀.add hb₁, fun ξ s hs ↦ ?_, fun ξ s hs ↦ ?_⟩ <;>
  · have h₀ := hs.1 ξ
    have h₁ := hs.2 ξ
    rw [pow_one] at h₁
    have := mul_nonneg (norm_nonneg ξ) (norm_nonneg (Φ s ξ))
    have := norm_nonneg (Φ' s ξ)
    simp only [Pi.add_apply]
    linarith

/-- **Joint continuity.** The inverse Fourier integrals `(t, x) ↦ 𝓕⁻ (Φ t) x` of a rapidly
decreasing family are jointly continuous. -/
theorem continuous_fourierInv (hΦ : IsRapidlyDecreasingFamily Φ) :
    Continuous fun p : ℝ × V ↦ 𝓕⁻ (Φ p.1) p.2 :=
  continuous_fourierInv_uncurry_of_dominated hΦ.aestronglyMeasurable
    (fun s₀ ↦ (hΦ.exists_integrable_bound_norm s₀).imp fun _ ⟨hb, hbd⟩ ↦
      ⟨hb, hbd.mono fun _ hs ↦ ae_of_all _ hs⟩)
    (ae_of_all _ fun _ ↦ hΦ.continuous.comp (continuous_id.prodMk continuous_const))

/-- **Joint differentiability.** If a rapidly decreasing family has a rapidly decreasing time
derivative, its inverse Fourier integrals `(t, x) ↦ 𝓕⁻ (Φ t) x` are differentiable. -/
theorem differentiable_fourierInv (hΦ : IsRapidlyDecreasingFamily Φ)
    (hΦ' : IsRapidlyDecreasingFamily Φ') (hd : ∀ t ξ, HasDerivAt (Φ · ξ) (Φ' t ξ) t) :
    Differentiable ℝ fun p : ℝ × V ↦ 𝓕⁻ (Φ p.1) p.2 := by
  rintro ⟨t, x⟩
  obtain ⟨S, hS, b, hb, hb', hbd⟩ := exists_dominated hΦ hΦ' t
  exact differentiableAt_fourierInv_uncurry_of_dominated hS
    (Eventually.of_forall hΦ.aestronglyMeasurable) (hΦ.integrable t) (hΦ'.aestronglyMeasurable t)
    (ae_of_all _ hb') (ae_of_all _ hbd) hb (ae_of_all _ fun ξ s _ ↦ hd s ξ) x

/-- **The directional derivatives.** If a rapidly decreasing family has a rapidly decreasing time
derivative `Φ'`, the derivative of `(t, x) ↦ 𝓕⁻ (Φ t) x` at `p` in the direction `y` is the
inverse Fourier integral of the symbol `y.1 • Φ' + 2πi ⟪ξ, y.2⟫ • Φ` of
`TauCeti.IsRapidlyDecreasingFamily.directional`. -/
theorem fderiv_fourierInv_apply (hΦ : IsRapidlyDecreasingFamily Φ)
    (hΦ' : IsRapidlyDecreasingFamily Φ') (hd : ∀ t ξ, HasDerivAt (Φ · ξ) (Φ' t ξ) t)
    (p y : ℝ × V) :
    fderiv ℝ (fun p : ℝ × V ↦ 𝓕⁻ (Φ p.1) p.2) p y =
      𝓕⁻ (fun ξ ↦ y.1 • Φ' p.1 ξ + (2 * π * I * inner ℝ ξ y.2 : ℂ) • Φ p.1 ξ) p.2 := by
  obtain ⟨S, hS, b, hb, hb', hbd⟩ := exists_dominated hΦ hΦ' p.1
  exact fderiv_fourierInv_uncurry_apply_of_dominated hS
    (Eventually.of_forall hΦ.aestronglyMeasurable) (hΦ.integrable p.1)
    (hΦ'.aestronglyMeasurable p.1) (ae_of_all _ hb') (ae_of_all _ hbd) hb
    (ae_of_all _ fun ξ s _ ↦ hd s ξ) p.2 y

end IsRapidlyDecreasingFamily

open scoped SchwartzMap in
/-- A family of Schwartz functions that is continuous into the Schwartz space is rapidly
decreasing. -/
theorem isRapidlyDecreasingFamily_schwartzMap {G : ℝ → 𝓢(V, E)} (hG : Continuous G) :
    IsRapidlyDecreasingFamily fun t ξ ↦ G t ξ := by
  refine ⟨continuous_eval.comp (hG.prodMap continuous_id), fun t n ↦ ?_⟩
  obtain ⟨C, -, hC⟩ := (isCompact_closedBall t 1).exists_pow_mul_norm_le_of_continuousOn
    hG.continuousOn n (volume : Measure V).integrablePower
  exact ⟨_, (Measure.integrable_pow_neg_integrablePower volume).const_mul C,
    Filter.mem_of_superset (Metric.closedBall_mem_nhds t one_pos) fun s hs ξ ↦ hC s hs ξ⟩

end TauCeti
