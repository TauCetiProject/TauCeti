/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.PositiveDefinite.FourierAtom
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Fourier inversion for measures with integrable characteristic function

A finite Borel measure whose characteristic function `φ = charFun μ` is integrable is absolutely
continuous with respect to Lebesgue measure, with a bounded continuous density obtained by
Fourier inversion of `φ`. On the real line the density is

`f(x) = (2π)⁻¹ * Re ∫ t, exp (-i t x) * φ(t) dt`,

recorded here as `MeasureTheory.Measure.charFunDensity μ`. This is the classical inversion
theorem used to produce densities of laws that are specified through their characteristic
function, such as the stable laws.

Read backwards, inversion produces probability measures with prescribed characteristic functions:
a smooth, compactly supported, even real function `ψ` with `ψ 0 = 0` is the Fourier transform of a
real integrable function `g` of integral `0`. If `ψ ≠ 0`, then `Z = ∫ |g| > 0`, and the probability
measures `P` and `Q` with densities `(|g| + g) / Z` and `|g| / Z` satisfy
`φ_P(2πq) - φ_Q(2πq) = ψ(q) / Z` for their characteristic functions. If `ψ = 0`, then `g = 0` and
there are no such densities; the identity holds with `P = Q`, for any probability measure `P` and
any `Z > 0`.

On a finite-dimensional real inner-product space `V` the density is stated in Mathlib's
`2π` Fourier convention: it is the real part of the inverse Fourier transform of
`v ↦ φ((-2π) • v)`. The proof combines the `L¹` case of Bochner's theorem
(`TauCeti.integral_fourierAtom_withDensity_re_fourierInv`), applied to this positive-definite
integrable function, with uniqueness of measures with a given characteristic function.

On `ℝ` the density is nonnegative, continuous and bounded by `(2π)⁻¹ * ∫ ‖φ‖` for every
measure. Without integrability of `φ` the defining integral diverges and the density is zero, and
it is also zero for a measure that is not finite, whose characteristic function vanishes
(`MeasureTheory.Measure.charFunDensity_of_not_isFiniteMeasure`).

## Main declarations

* `MeasureTheory.Measure.eq_withDensity_re_fourierInv_charFun`: a finite measure with integrable
  characteristic function has density `(𝓕⁻ (φ ∘ ((-2π) • ·))).re`.
* `TauCeti.exists_integral_smul_fourierAtom_eq_of_even`: a smooth, compactly supported, even real
  function is the Fourier transform of a continuous integrable real function.
* `TauCeti.exists_isProbabilityMeasure_charFun_sub_eq`: such a function vanishing at `0` is, up to
  a positive factor, the difference `φ_P(2π ·) - φ_Q(2π ·)` of the characteristic functions of two
  probability measures.
* `MeasureTheory.Measure.charFunDensity`: the inversion density of a measure on `ℝ`.
* `MeasureTheory.Measure.eq_withDensity_charFunDensity`: **the inversion theorem** on `ℝ`.
* `MeasureTheory.Measure.charFunDensity_nonneg`, `MeasureTheory.Measure.continuous_charFunDensity`
  and `MeasureTheory.Measure.charFunDensity_le`: nonnegativity, continuity and the uniform bound.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.,
  Wiley (1971), Section XV.3, Theorem 3.
-/

public section

noncomputable section

open Complex
open scoped ComplexOrder ContDiff FourierTransform Real

namespace MeasureTheory.Measure

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Fourier inversion for measures.** A finite measure on a finite-dimensional real
inner-product space whose characteristic function `φ` is integrable has density
`(𝓕⁻ (v ↦ φ((-2π) • v))).re` with respect to Lebesgue measure. -/
theorem eq_withDensity_re_fourierInv_charFun {μ : Measure V} [IsFiniteMeasure μ]
    (h : Integrable (charFun μ)) :
    μ = volume.withDensity fun x ↦
      ENNReal.ofReal (𝓕⁻ (fun v ↦ charFun μ ((-2 * π) • v)) x).re := by
  set F : V → ℂ := fun v ↦ charFun μ ((-2 * π) • v)
  have hF (v : V) : ∫ q, TauCeti.fourierAtom v q ∂μ = F v :=
    TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul v
  have hpd : Matrix.PosSemidef fun a b : V ↦ F (a - b) :=
    TauCeti.posSemidef_charFun_neg_two_pi_smul_sub
  have hint : Integrable F := h.comp_smul TauCeti.neg_two_pi_ne_zero
  have hcont : Continuous F :=
    TauCeti.continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul _)
  have := isFiniteMeasure_withDensity_ofReal
    (TauCeti.integrable_fourierInv_of_posSemidef F hpd hint hcont).re.hasFiniteIntegral
  refine TauCeti.Measure.ext_of_forall_integral_fourierAtom_eq fun v ↦ ?_
  rw [TauCeti.integral_fourierAtom_withDensity_re_fourierInv F hpd hint hcont v, hF]

/-- **Even smooth bumps are Fourier transforms of real functions.** A smooth, compactly supported,
even real function `ψ` on a finite-dimensional real inner-product space is the Fourier transform
`ξ ↦ ∫ x, g x • exp (-2πi⟪x, ξ⟫)` of a continuous integrable real function `g`. -/
theorem _root_.TauCeti.exists_integral_smul_fourierAtom_eq_of_even {ψ : V → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (heven : ∀ v, ψ (-v) = ψ v) :
    ∃ g : V → ℝ, Integrable g ∧ Continuous g ∧
      ∀ ξ, ∫ x, g x • TauCeti.fourierAtom ξ x = ψ ξ := by
  set Φ : V → ℂ := fun v ↦ (ψ v : ℂ)
  set F : SchwartzMap V ℂ := (hψc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hψ)
  -- The Schwartz map stores ofReal ∘ ψ as its underlying function, definitionally Φ.
  have hF : ⇑F = Φ := rfl
  have hFinv : ⇑(𝓕⁻ F : SchwartzMap V ℂ) = 𝓕⁻ Φ := by
    rw [SchwartzMap.fourierInv_coe, hF]
  have hreal (x : V) : 𝓕⁻ Φ x = ((𝓕⁻ Φ x).re : ℂ) :=
    TauCeti.fourierInv_eq_re_of_map_neg_eq_conj Φ (fun v ↦ by simp [Φ, heven]) x
  have hinv : 𝓕 (𝓕⁻ Φ) = Φ := by
    have h := congrArg (⇑) (FourierInvPair.fourier_fourierInv_eq (F := SchwartzMap V ℂ) F)
    rwa [SchwartzMap.fourier_coe, hFinv, hF] at h
  refine ⟨fun x ↦ (𝓕⁻ Φ x).re, ?_, ?_, fun ξ ↦ ?_⟩
  · have h := ((𝓕⁻ F : SchwartzMap V ℂ).integrable (μ := volume)).re
    rwa [hFinv] at h
  · exact Complex.continuous_re.comp (hFinv ▸ (𝓕⁻ F : SchwartzMap V ℂ).continuous)
  refine Eq.trans ?_ (congrFun hinv ξ)
  rw [TauCeti.fourier_eq_integral_fourierAtom_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by simp only [← hreal, Complex.real_smul, mul_comm])

end InnerProductSpace

section Difference

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- **Even smooth bumps vanishing at `0` are, up to a positive factor, differences of
characteristic functions.** For a smooth, compactly supported, even real function `ψ` on a real
inner-product space with `ψ 0 = 0`, there are probability measures `P`, `Q` and a constant `Z > 0`
such that
`charFun P ((2π) • q) - charFun Q ((2π) • q) = ψ q / Z` for every `q`.

The construction follows Sriperumbudur–Gretton–Fukumizu–Schölkopf–Lanckriet,
*Hilbert space embeddings and metrics on probability measures* (2010).
Adapted from B. Braams, `lean-CKSD`,
`CKSD/Geometry/Kernels/Spectral.lean`
(`exists_probabilityMeasures_charFun_sub_eq_of_even_bump`),
<https://github.com/bjbraams/lean-CKSD>. -/
theorem _root_.TauCeti.exists_isProbabilityMeasure_charFun_sub_eq {ψ : V → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (heven : ∀ v, ψ (-v) = ψ v)
    (h0 : ψ 0 = 0) :
    ∃ (P Q : Measure V) (Z : ℝ), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ 0 < Z ∧
      ∀ q, charFun P ((2 * π) • q) - charFun Q ((2 * π) • q) = ψ q / Z := by
  have htriv (hψ0 : ∀ q, ψ q = 0) : ∃ (P Q : Measure V) (Z : ℝ), IsProbabilityMeasure P ∧
      IsProbabilityMeasure Q ∧ 0 < Z ∧
        ∀ q, charFun P ((2 * π) • q) - charFun Q ((2 * π) • q) = ψ q / Z :=
    ⟨dirac 0, dirac 0, 1, inferInstance, inferInstance, one_pos, fun q ↦ by simp [hψ0]⟩
  rcases hψc.eq_zero_or_finiteDimensional (𝕜 := ℝ) hψ.continuous with hψ0 | _
  · exact htriv (congrFun hψ0)
  obtain ⟨g, hg, hgc, htrans⟩ := TauCeti.exists_integral_smul_fourierAtom_eq_of_even hψ hψc heven
  by_cases hg0 : ∀ x, g x = 0
  · exact htriv fun q ↦ by simpa [hg0, eq_comm] using htrans q
  push Not at hg0
  obtain ⟨x₀, hx₀⟩ := hg0
  set Z := ∫ x, |g x|
  have hZ : 0 < Z := integral_pos_of_integrable_nonneg_ne_zero hgc.abs hg.abs
    (fun _ ↦ abs_nonneg _) (abs_ne_zero.2 hx₀)
  have hg1 : ∫ x, g x = 0 := by
    have h := htrans 0
    simp only [TauCeti.fourierAtom_zero_left, Complex.real_smul, mul_one, h0,
      integral_complex_ofReal] at h
    exact_mod_cast h
  -- Characteristic functions of measures with densities, at `2π • q`.
  have hchar {ρ : V → ℝ} (hρ : Continuous ρ) (hρ0 : 0 ≤ ρ) (q : V) :
      charFun (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) ((2 * π) • q) =
        ∫ x, ρ x • TauCeti.fourierAtom (-q) x := by
    rw [← TauCeti.MeasureTheory.integral_withDensity_ofReal hρ.aemeasurable (.of_forall hρ0),
      TauCeti.integral_fourierAtom_eq_charFun_neg_two_pi_smul, smul_neg, ← neg_smul, neg_mul,
      neg_neg]
  have hbdd {ρ : V → ℝ} (hρ : Integrable ρ) (q : V) :
      Integrable fun x ↦ ρ x • TauCeti.fourierAtom (-q) x :=
    hρ.smul_bdd 1 (TauCeti.continuous_fourierAtom _).aestronglyMeasurable
      (.of_forall fun x ↦ (TauCeti.norm_fourierAtom _ _).le)
  have hp0 : 0 ≤ fun x ↦ (|g x| + g x) / Z :=
    fun x ↦ div_nonneg (neg_le_iff_add_nonneg'.1 (neg_abs_le (g x))) hZ.le
  have hr0 : 0 ≤ fun x ↦ |g x| / Z := fun x ↦ div_nonneg (abs_nonneg _) hZ.le
  refine ⟨_, _, Z, TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal (μ := volume)
    (.of_forall hp0) ?_, TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (μ := volume) (.of_forall hr0) ?_, hZ, fun q ↦ ?_⟩
  · rw [integral_div, integral_add hg.abs hg, hg1, add_zero, div_self hZ.ne']
  · rw [integral_div, div_self hZ.ne']
  rw [hchar (ρ := fun x ↦ (|g x| + g x) / Z) (by fun_prop) hp0,
    hchar (ρ := fun x ↦ |g x| / Z) (by fun_prop) hr0,
    ← integral_sub (hbdd (ρ := fun x ↦ (|g x| + g x) / Z) ((hg.abs.add hg).div_const Z) q)
      (hbdd (ρ := fun x ↦ |g x| / Z) (hg.abs.div_const Z) q)]
  have hpr (x : V) : ((|g x| + g x) / Z : ℝ) • TauCeti.fourierAtom (-q) x -
      (|g x| / Z : ℝ) • TauCeti.fourierAtom (-q) x =
        Z⁻¹ • (g x • TauCeti.fourierAtom (-q) x) := by
    rw [← sub_smul, smul_smul, div_sub_div_same, add_sub_cancel_left, div_eq_inv_mul]
  simp_rw [hpr]
  rw [integral_smul, htrans, heven, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]

end Difference

/-! ### The real line -/

/-- The **inversion density** of a measure `μ` on `ℝ` with characteristic function `φ`:
`x ↦ (2π)⁻¹ * Re ∫ t, exp (-i t x) * φ(t) dt`. When `μ` is finite and `φ` is integrable this is
a density of `μ` (`eq_withDensity_charFunDensity`). When `φ` is not integrable the integral
diverges and the function vanishes (`charFunDensity_of_not_integrable`); it also vanishes when `μ`
is not finite (`charFunDensity_of_not_isFiniteMeasure`). For every `μ` it is nonnegative,
continuous and bounded by `(2π)⁻¹ * ∫ ‖φ‖`. -/
def charFunDensity (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (2 * π)⁻¹ * (∫ t : ℝ, cexp (-(t * x * I)) * charFun μ t).re

theorem charFunDensity_def (μ : Measure ℝ) (x : ℝ) :
    charFunDensity μ x = (2 * π)⁻¹ * (∫ t : ℝ, cexp (-(t * x * I)) * charFun μ t).re := by
  rw [charFunDensity]

/-- A family's inversion density is measurable at a measurable sample point whenever its
characteristic function is jointly measurable in the parameter and frequency. No finiteness
or integrability assumption is needed for the totalized inversion integral. -/
@[fun_prop]
theorem measurable_charFunDensity {α : Type*} [MeasurableSpace α] {μ : α → Measure ℝ}
    {x : α → ℝ} (hμ : Measurable fun p : α × ℝ ↦ charFun (μ p.1) p.2)
    (hx : Measurable x) : Measurable fun a ↦ (μ a).charFunDensity (x a) := by
  have hi : Measurable fun p : α × ℝ ↦
      cexp (-(p.2 * x p.1 * I)) * charFun (μ p.1) p.2 := by
    fun_prop
  simpa only [charFunDensity_def, Function.comp_apply] using
    (Complex.measurable_re.comp
      (hi.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable).const_mul
        (2 * π)⁻¹

variable {μ : Measure ℝ}

/-- The Fourier phase `exp (-i t x)` does not change the modulus of the characteristic function. -/
theorem norm_cexp_mul_charFun (x t : ℝ) :
    ‖cexp (-(t * x * I)) * charFun μ t‖ = ‖charFun μ t‖ := by
  rw [norm_mul, Complex.norm_exp]
  simp

/-- The integrand of `charFunDensity μ x` is integrable exactly when the characteristic function
is. -/
theorem integrable_cexp_mul_charFun_iff (x : ℝ) :
    Integrable (fun t : ℝ ↦ cexp (-(t * x * I)) * charFun μ t) ↔ Integrable (charFun μ) :=
  integrable_congr' ((by fun_prop : Continuous fun t : ℝ ↦ cexp (-(t * x * I))).mul
    TauCeti.continuous_charFun_of_opensMeasurableSpace).aestronglyMeasurable
    TauCeti.continuous_charFun_of_opensMeasurableSpace.aestronglyMeasurable
    (ae_of_all _ (norm_cexp_mul_charFun x))

/-- Without integrability of the characteristic function, the inversion density vanishes. -/
theorem charFunDensity_of_not_integrable (h : ¬ Integrable (charFun μ))
    (x : ℝ) : charFunDensity μ x = 0 := by
  rw [charFunDensity_def, integral_undef ((integrable_cexp_mul_charFun_iff x).not.mpr h)]
  simp

/-- The inversion density of a measure that is not finite vanishes, since its characteristic
function does. -/
@[simp]
theorem charFunDensity_of_not_isFiniteMeasure (hμ : ¬ IsFiniteMeasure μ) : charFunDensity μ = 0 :=
  funext fun x ↦ by simp [charFunDensity_def, TauCeti.charFun_of_not_isFiniteMeasure hμ]

/-- The inversion density is the real part of the inverse Fourier transform, in Mathlib's `2π`
convention, of `v ↦ φ((-2π) • v)`: substitute `t = -2πv`. -/
theorem charFunDensity_eq_re_fourierInv (μ : Measure ℝ) (x : ℝ) :
    charFunDensity μ x = (𝓕⁻ (fun v : ℝ ↦ charFun μ ((-2 * π) • v)) x).re := by
  have h := integral_comp_mul_left (fun t : ℝ ↦ cexp (-(t * x * I)) * charFun μ t) (-2 * π)
  rw [abs_inv, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos] at h
  rw [charFunDensity_def, Real.fourierInv_eq', ← smul_eq_mul, ← Complex.smul_re, ← h]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  push_cast
  ring_nf

/-- The inversion density of a measure is nonnegative everywhere. -/
theorem charFunDensity_nonneg (x : ℝ) : 0 ≤ charFunDensity μ x := by
  rw [charFunDensity_eq_re_fourierInv]
  exact TauCeti.fourierInv_re_nonneg_of_posSemidef _
    TauCeti.posSemidef_charFun_neg_two_pi_smul_sub
    (TauCeti.continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul _)) x

/-- The inversion density of a measure is continuous. -/
theorem continuous_charFunDensity : Continuous (charFunDensity μ) := by
  by_cases h : Integrable (charFun μ)
  · rw [funext (charFunDensity_eq_re_fourierInv μ)]
    exact continuous_re.comp (h.comp_smul TauCeti.neg_two_pi_ne_zero).continuous_fourierInv
  · rw [funext (charFunDensity_of_not_integrable h)]
    exact continuous_const

/-- The inversion density is bounded by `(2π)⁻¹` times the `L¹` norm of the characteristic
function. -/
theorem charFunDensity_le (μ : Measure ℝ) (x : ℝ) :
    charFunDensity μ x ≤ (2 * π)⁻¹ * ∫ t, ‖charFun μ t‖ := by
  rw [charFunDensity_def]
  gcongr
  calc (∫ t : ℝ, cexp (-(t * x * I)) * charFun μ t).re
      ≤ ‖∫ t : ℝ, cexp (-(t * x * I)) * charFun μ t‖ := re_le_norm _
    _ ≤ ∫ t : ℝ, ‖cexp (-(t * x * I)) * charFun μ t‖ := norm_integral_le_integral_norm _
    _ = ∫ t, ‖charFun μ t‖ := by simp_rw [norm_cexp_mul_charFun]

/-- The distance between the inversion densities of two measures with integrable characteristic
functions is at most `(2π)⁻¹` times the `L¹` distance between their characteristic functions. -/
theorem abs_charFunDensity_sub_le {μ' : Measure ℝ} (hμ : Integrable (charFun μ))
    (hμ' : Integrable (charFun μ')) (x : ℝ) :
    |charFunDensity μ x - charFunDensity μ' x| ≤
      (2 * π)⁻¹ * ∫ t, ‖charFun μ t - charFun μ' t‖ := by
  have hM := (integrable_cexp_mul_charFun_iff (μ := μ) x).2 hμ
  have hM' := (integrable_cexp_mul_charFun_iff (μ := μ') x).2 hμ'
  rw [charFunDensity_def, charFunDensity_def, ← mul_sub, ← Complex.sub_re, ← integral_sub hM hM',
    abs_mul, abs_of_pos (by positivity)]
  gcongr
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (.of_forall fun t ↦ ?_)))
  simp only
  rw [← mul_sub, norm_mul]
  simp [Complex.norm_exp]

/-- **The inversion theorem.** A finite measure on `ℝ` with integrable characteristic function
`φ` has the bounded continuous density `x ↦ (2π)⁻¹ * Re ∫ t, exp (-i t x) * φ(t) dt` with respect
to Lebesgue measure. -/
theorem eq_withDensity_charFunDensity [IsFiniteMeasure μ] (h : Integrable (charFun μ)) :
    μ = volume.withDensity fun x ↦ ENNReal.ofReal (charFunDensity μ x) := by
  simp_rw [charFunDensity_eq_re_fourierInv]
  exact eq_withDensity_re_fourierInv_charFun h

end MeasureTheory.Measure
