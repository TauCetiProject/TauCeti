/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Fourier inversion for measures with integrable characteristic function

A finite Borel measure whose characteristic function `φ = charFun μ` is integrable is absolutely
continuous with respect to Lebesgue measure, with a bounded continuous density obtained by
Fourier inversion of `φ`. On the real line the density is

`f(x) = (2π)⁻¹ * Re ∫ t, exp (-i t x) * φ(t) dt`,

recorded here as `MeasureTheory.Measure.charFunDensity μ`. This is the classical inversion
theorem used to produce densities of laws that are specified through their characteristic
function, such as the stable laws.

On a finite-dimensional real inner-product space `V` the density is stated in Mathlib's
`2π` Fourier convention: it is the real part of the inverse Fourier transform of
`v ↦ φ((-2π) • v)`. The proof combines the `L¹` case of Bochner's theorem
(`TauCeti.integral_fourierAtom_withDensity_re_fourierInv`), applied to this positive-definite
integrable function, with uniqueness of measures with a given characteristic function.

On `ℝ` the density is nonnegative, continuous and bounded by `(2π)⁻¹ * ∫ ‖φ‖` for every
measure. Without integrability of `φ` the defining integral diverges and the density is zero, and
it is also zero for a measure that is not finite, whose characteristic function vanishes
(`MeasureTheory.Measure.charFunDensity_of_not_isFiniteMeasure`). It also vanishes for a point mass
(`MeasureTheory.Measure.charFunDensity_dirac`).

## Main declarations

* `MeasureTheory.Measure.eq_withDensity_re_fourierInv_charFun`: a finite measure with integrable
  characteristic function has density `(𝓕⁻ (φ ∘ ((-2π) • ·))).re`.
* `MeasureTheory.Measure.charFunDensity`: the inversion density of a measure on `ℝ`.
* `MeasureTheory.Measure.eq_withDensity_charFunDensity`: **the inversion theorem** on `ℝ`.
* `MeasureTheory.Measure.charFunDensity_eq_of_eq_withDensity`: it is the only continuous
  nonnegative density.
* `MeasureTheory.Measure.measureReal_eq_setIntegral_charFunDensity` and
  `MeasureTheory.Measure.abs_measureReal_Icc_sub_integral_charFunDensity_le`: the mass of a set as
  an integral of the inversion density, and the comparison of the masses of an interval with the
  integral of another inversion density.
* `MeasureTheory.Measure.charFunDensity_of_not_absolutelyContinuous`: the inversion density of a
  measure that is not absolutely continuous with respect to Lebesgue measure is zero.
* `MeasureTheory.Measure.charFunDensity_map_add_const`: translating a measure translates its
  inversion density.
* `MeasureTheory.Measure.charFunDensity_nonneg`, `MeasureTheory.Measure.continuous_charFunDensity`
  and `MeasureTheory.Measure.charFunDensity_le`: nonnegativity, continuity and the uniform bound.
* `MeasureTheory.Measure.tendsto_charFunDensity_cocompact` and
  `MeasureTheory.Measure.uniformContinuous_charFunDensity`: the inversion density tends to `0` at
  infinity and is uniformly continuous.
* `MeasureTheory.Measure.iSup_charFunDensity_pos`: the largest value of the inversion density is
  positive, for a nonzero finite measure with integrable characteristic function.
* `MeasureTheory.Measure.charFunDensity_map_affine`: the inversion density of an affine image.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.,
  Wiley (1971), Section XV.3, Theorem 3.
-/

public section

noncomputable section

open Complex Filter
open scoped ComplexOrder FourierTransform Real Topology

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
    (TauCeti.integrable_fourierInv_of_posSemidef F hpd hcont).re.hasFiniteIntegral
  refine TauCeti.Measure.ext_of_forall_integral_fourierAtom_eq fun v ↦ ?_
  rw [TauCeti.integral_fourierAtom_withDensity_re_fourierInv F hpd hint hcont v, hF]

end InnerProductSpace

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

/-- Translating a measure translates its inversion density. No finiteness or integrability
assumption is needed. -/
theorem charFunDensity_map_add_const (μ : Measure ℝ) (a x : ℝ) :
    charFunDensity (μ.map (· + a)) x = charFunDensity μ (x - a) := by
  simp_rw [charFunDensity_def, charFun_map_add_const]
  congr 3 with t
  rw [mul_left_comm, ← Complex.exp_add, mul_comm (charFun μ t)]
  congr 2
  simp
  ring

/-- The inversion density of a point mass vanishes: its characteristic function has modulus `1`. -/
@[simp]
theorem charFunDensity_dirac (c : ℝ) : charFunDensity (dirac c) = 0 := by
  refine funext (charFunDensity_of_not_integrable fun h ↦ ?_)
  have hnorm : (fun t ↦ ‖charFun (dirac c) t‖) = fun _ ↦ 1 := funext fun t ↦ by
    simp only [charFun_dirac, Complex.norm_exp_ofReal_mul_I]
  have h1 := h.norm
  rw [hnorm, integrable_const_iff] at h1
  simp [isFiniteMeasure_iff] at h1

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

/-- **Riemann–Lebesgue.** The inversion density of a measure tends to `0` at infinity. -/
theorem tendsto_charFunDensity_cocompact :
    Tendsto (charFunDensity μ) (cocompact ℝ) (𝓝 0) := by
  simp_rw [funext (charFunDensity_eq_re_fourierInv μ), Real.fourierInv_eq_fourier_neg]
  exact (continuous_re.tendsto' 0 0 zero_re).comp ((Real.zero_at_infty_fourier _).comp
    (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact)

/-- The inversion density of a measure is uniformly continuous. -/
theorem uniformContinuous_charFunDensity : UniformContinuous (charFunDensity μ) :=
  continuous_charFunDensity.uniformContinuous_of_tendsto_cocompact tendsto_charFunDensity_cocompact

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

/-- The inversion density of a measure is bounded above. -/
theorem bddAbove_range_charFunDensity (μ : Measure ℝ) : BddAbove (Set.range (charFunDensity μ)) :=
  ⟨_, Set.forall_mem_range.2 (charFunDensity_le μ)⟩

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

/-- If a finite measure with integrable characteristic function has a continuous nonnegative
density `f`, then its inversion density is `f`. -/
theorem charFunDensity_eq_of_eq_withDensity [IsFiniteMeasure μ] (h : Integrable (charFun μ))
    {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : 0 ≤ f)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) : charFunDensity μ = f :=
  continuous_eq_of_withDensity_ofReal_eq continuous_charFunDensity hf
    (fun x ↦ charFunDensity_nonneg x) hf₀ ((eq_withDensity_charFunDensity h).symm.trans hμ)

/-- The largest value of the inversion density of a nonzero finite measure with integrable
characteristic function is positive. Without integrability the inversion density is `0`. -/
theorem iSup_charFunDensity_pos [IsFiniteMeasure μ] [NeZero μ] (h : Integrable (charFun μ)) :
    0 < ⨆ x, charFunDensity μ x := by
  by_contra! hle
  refine NeZero.ne μ ?_
  rw [eq_withDensity_charFunDensity h]
  simp [ENNReal.ofReal_of_nonpos ((le_ciSup (bddAbove_range_charFunDensity μ) _).trans hle)]

/-- The mass of a set under a finite measure with integrable characteristic function is the integral
of the inversion density over the set. The set need not be measurable. -/
theorem measureReal_eq_setIntegral_charFunDensity [IsFiniteMeasure μ] (h : Integrable (charFun μ))
    (s : Set ℝ) : μ.real s = ∫ x in s, charFunDensity μ x := by
  conv_lhs => rw [eq_withDensity_charFunDensity h]
  rw [withDensity_real_apply', integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ charFunDensity_nonneg) continuous_charFunDensity.aestronglyMeasurable]

/-- The mass of `[u, v]` under a finite measure with integrable characteristic function differs
from the integral of another inversion density over `[u, v]` by at most `v - u` times `(2π)⁻¹` times
the `L¹` distance between the characteristic functions. -/
theorem abs_measureReal_Icc_sub_integral_charFunDensity_le [IsFiniteMeasure μ] {μ' : Measure ℝ}
    (hμ : Integrable (charFun μ)) (hμ' : Integrable (charFun μ')) {u v : ℝ} (huv : u ≤ v) :
    |μ.real (Set.Icc u v) - ∫ x in u..v, charFunDensity μ' x| ≤
      (2 * π)⁻¹ * (∫ t, ‖charFun μ t - charFun μ' t‖) * (v - u) := by
  rw [measureReal_eq_setIntegral_charFunDensity hμ,
    TauCeti.intervalIntegral.integral_Icc_eq_intervalIntegral huv,
    ← intervalIntegral.integral_sub (continuous_charFunDensity.intervalIntegrable _ _)
      (continuous_charFunDensity.intervalIntegrable _ _), ← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.2 huv)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦
    abs_charFunDensity_sub_le hμ hμ' x

/-- The inversion density of a measure that is not absolutely continuous with respect to Lebesgue
measure vanishes. If the measure is finite, its characteristic function is not integrable, since
otherwise the inversion theorem would give it a density; if it is not finite, its characteristic
function and its inversion density are zero by convention. -/
@[simp]
theorem charFunDensity_of_not_absolutelyContinuous (hμ : ¬ μ ≪ volume) : charFunDensity μ = 0 := by
  by_cases hfin : IsFiniteMeasure μ
  · refine funext (charFunDensity_of_not_integrable fun h ↦ hμ ?_)
    rw [eq_withDensity_charFunDensity h]
    exact withDensity_absolutelyContinuous _ _
  · exact charFunDensity_of_not_isFiniteMeasure hfin

/-- **Affine change of variables.** The inversion density of the image of `μ` under `x ↦ a + b * x`
is `|b|⁻¹ * f((x - a) / b)`, where `f` is the inversion density of `μ`. No finiteness or
integrability is needed. For `b = 0` the image is a multiple of a point mass, and both sides are
`0`. -/
theorem charFunDensity_map_affine (μ : Measure ℝ) (a b x : ℝ) :
    (μ.map fun y ↦ a + b * y).charFunDensity x = |b|⁻¹ * μ.charFunDensity ((x - a) / b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · rcases eq_or_ne μ 0 with rfl | hμ
    · simp [charFunDensity_def]
    · have hsing : ¬ (μ.map fun y ↦ a + 0 * y) ≪ volume := fun h ↦ by
        simpa [Measure.map_const, hμ] using h (measure_singleton a)
      rw [charFunDensity_of_not_absolutelyContinuous hsing]
      simp
  have hmap : (μ.map fun y ↦ a + b * y) = (μ.map (b * ·)).map (a + ·) :=
    (map_map (measurable_const_add a) (measurable_const_mul b)).symm
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb
  have hint (t : ℝ) : cexp (-(t * x * I)) * charFun (μ.map fun y ↦ a + b * y) t =
      cexp (-((b * t : ℝ) * ((x - a) / b : ℝ) * I)) * charFun μ (b * t) := by
    rw [hmap, charFun_map_const_add, charFun_map_mul, mul_left_comm, mul_comm (charFun μ _),
      ← Complex.exp_add]
    congr 2
    simp
    field_simp
    ring
  have h := integral_comp_mul_left
    (fun t : ℝ ↦ cexp (-(t * ((x - a) / b : ℝ) * I)) * charFun μ t) b
  rw [charFunDensity_def, charFunDensity_def, integral_congr_ae (ae_of_all _ hint), h,
    Complex.smul_re, abs_inv, smul_eq_mul, mul_left_comm]

end MeasureTheory.Measure
