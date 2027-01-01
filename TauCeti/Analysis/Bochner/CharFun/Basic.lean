/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.Function.L1Space.CenteredMoment
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Integral.Bochner.Domination

/-!
# Characteristic functions: kernel integrability, linearity, vanishing and continuity

The complex exponential kernel of a characteristic function is integrable against every finite
measure (`TauCeti.integrable_exp_inner_mul_I`, and `TauCeti.integrable_exp_mul_mul_I` for the kernel
`exp (t x i)` on the real line), and its conjugate is the kernel at the opposite
frequency (`TauCeti.conj_exp_inner_mul_I`), so a kernel times the conjugate of another is the
kernel at the difference of the frequencies (`TauCeti.exp_mul_conj_exp_inner`). The
characteristic function of a measure that is not finite is zero
(`TauCeti.charFun_of_not_isFiniteMeasure`). The value at `0` has modulus one exactly for a
probability measure (`MeasureTheory.Measure.norm_charFun_zero_eq_one_iff`, on an inner product
space). The characteristic function is linear in the measure:
it scales with the measure (`TauCeti.charFun_smul_measure`,
`TauCeti.charFun_smul_nnreal_measure`) and is additive on finite measures
(`TauCeti.charFun_add_measure`), so the characteristic function of a mixture is the mixture of
the characteristic functions. The characteristic function of a convolution `μ ∗ ν` is the product
of the characteristic functions, for arbitrary measures `μ` and `ν`
(`MeasureTheory.Measure.charFun_conv`). On a real inner product space whose open sets are
measurable (`[OpensMeasurableSpace E]`), the characteristic function of every measure is
continuous (`TauCeti.continuous_charFun_of_opensMeasurableSpace`), so the product of one
characteristic function with the conjugate of another, and the squared distance between two
characteristic functions, are integrable against every finite measure
(`TauCeti.integrable_charFun_mul_conj_charFun`, `TauCeti.integrable_norm_charFun_sub_sq`), and a
characteristic function `φ` is integrable against a locally finite measure as soon as
`t ↦ ‖t‖ * ‖φ t‖` is (`MeasureTheory.Integrable.integrable_charFun_of_norm_mul`).
There, the integral of `cos ⟪x, t⟫` against a finite measure is the real part of its
characteristic function at `t` (`TauCeti.integral_cos_inner_eq_re_charFun`). On the real line,
this reads `∫ x, cos (t * x) ∂μ = Re (charFun μ t)` (`TauCeti.integral_cos_mul_eq_re_charFun`,
with the integrability `TauCeti.integrable_cos_mul`), equivalently
`μ(ℝ) - Re (charFun μ t) = ∫ (1 - cos (t x)) dμ` (`TauCeti.measureReal_univ_sub_re_charFun`), an
integral that is nonnegative for every measure
(`MeasureTheory.Measure.integral_one_sub_cos_mul_nonneg`). The integral of the sine is the
imaginary part (`TauCeti.integral_sin_inner_eq_im_charFun`,
`TauCeti.integral_sin_mul_eq_im_charFun`), and the integral of `cos (t * (x - v))` is the real
part of the characteristic function at `t` after rotation by the phase `-t * v`
(`TauCeti.integral_cos_mul_sub_eq_re_exp_mul_charFun`).
For a finite measure `μ` the kernel `(x, y) ↦ ∫ cos ⟪ω, x - y⟫ dμ(ω)` is continuous
(`TauCeti.continuous_integral_cos_inner_sub`). For any measure `μ` it is Lipschitz if `‖ω‖` is
integrable (`MeasureTheory.Integrable.abs_integral_cos_inner_sub_sub_le`).
Multiplying the characteristic function of a measure on `ℝ` by the phase `exp (-(t * m) i)` gives
that of its translate by `-m`
(`MeasureTheory.Measure.charFun_mul_exp_neg_eq_charFun_map_add_const`).
Since `cos x ≥ 1 - x ^ 2 / 2`, a measure carried by `[-a, a]` has
`(1 - (t * a) ^ 2 / 2) * μ(ℝ) ≤ Re (charFun μ t)` (`TauCeti.one_sub_sq_div_two_mul_le_re_charFun`).
These facts support integral manipulations in characteristic-function formulas and
positive-definiteness proofs. Since the characteristic function of a nonzero finite measure on
`ℝ` does not vanish near the origin, such a measure is not invariant under a nontrivial
translation (`MeasureTheory.Measure.eq_of_map_add_const_eq`). If a finite measure `P` dominates a
measure `ν`, then `‖charFun P t‖ ≤ P(E) - ν(E) + ‖charFun ν t‖`
(`MeasureTheory.Measure.norm_charFun_le_of_le`).
-/

public section

open MeasureTheory BoundedContinuousFunction RealInnerProductSpace Complex
open scoped ComplexConjugate ENNReal NNReal

namespace TauCeti

section Inner

variable {E : Type*} [Inner ℝ E] [MeasurableSpace E] {μ : Measure E}

/-- The characteristic function of a measure that is not finite is zero, the value Mathlib's
Bochner integral gives a non-integrable function. -/
@[simp]
theorem charFun_of_not_isFiniteMeasure (hμ : ¬ IsFiniteMeasure μ) : charFun μ = 0 := by
  refine funext fun t => integral_undef fun h => hμ ?_
  have h1 : Integrable (fun _ : E => (1 : ℝ)) μ := by
    simpa [Complex.norm_exp_ofReal_mul_I] using h.norm
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h1

/-- The characteristic function is homogeneous in the measure: scaling the measure by
`c : ℝ≥0∞` scales its characteristic function by `c.toReal`. -/
@[simp]
theorem charFun_smul_measure (c : ℝ≥0∞) (t : E) : charFun (c • μ) t = c.toReal * charFun μ t := by
  simp [charFun_apply, Complex.real_smul]

/-- The characteristic function is homogeneous in the measure: scaling the measure by
`c : ℝ≥0` scales its characteristic function by `c`. -/
@[simp]
theorem charFun_smul_nnreal_measure (c : ℝ≥0) (t : E) :
    charFun (c • μ) t = (c : ℝ) * charFun μ t := by
  simp [charFun_apply, NNReal.smul_def, Complex.real_smul]

/-- If a finite measure `P` dominates a measure `ν`, then the characteristic function of `P` is
bounded by the mass of `P - ν` plus the modulus of the characteristic function of `ν`:
`‖charFun P t‖ ≤ P(E) - ν(E) + ‖charFun ν t‖`. -/
theorem _root_.MeasureTheory.Measure.norm_charFun_le_of_le {P ν : Measure E} [IsFiniteMeasure P]
    (hle : ν ≤ P) (t : E) :
    ‖charFun P t‖ ≤ P.real Set.univ - ν.real Set.univ + ‖charFun ν t‖ := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le P hle
  have hP : P - ν + ν = P := Measure.sub_add_cancel_of_le hle
  -- If the kernel is not measurable for `P`, then `charFun P t` is the junk value `0`.
  by_cases hk : AEStronglyMeasurable (fun x ↦ cexp (inner ℝ x t * I)) P
  swap
  · rw [charFun_apply, integral_undef fun h ↦ hk h.1, norm_zero]
    have : ν.real Set.univ ≤ P.real Set.univ :=
      ENNReal.toReal_mono (measure_ne_top P _) (hle Set.univ)
    rw [← sub_nonneg] at this
    positivity
  have hint : Integrable (fun x ↦ cexp (inner ℝ x t * I)) P :=
    .of_bound hk 1 (.of_forall fun x ↦ (norm_exp_ofReal_mul_I _).le)
  have hadd : charFun P t = charFun (P - ν) t + charFun ν t := by
    conv_lhs => rw [← hP]
    simp only [charFun_apply]
    exact integral_add_measure (hint.mono_measure Measure.sub_le) (hint.mono_measure hle)
  have hsub : ‖charFun (P - ν) t‖ ≤ (P - ν).real Set.univ := by
    rw [charFun_apply]
    simpa using norm_integral_le_of_norm_le_const (μ := P - ν) (C := 1)
      (.of_forall fun x ↦ (norm_exp_ofReal_mul_I _).le)
  have hmass : P.real Set.univ = (P - ν).real Set.univ + ν.real Set.univ := by
    conv_lhs => rw [← hP]
    exact measureReal_add_apply
  calc ‖charFun P t‖ ≤ (P - ν).real Set.univ + ‖charFun ν t‖ := by
        rw [hadd]
        exact (norm_add_le _ _).trans (by gcongr)
    _ = P.real Set.univ - ν.real Set.univ + ‖charFun ν t‖ := by rw [hmass, add_sub_cancel_right]

end Inner

section InnerProductSpace

/-- The conjugate of the plane wave `x ↦ exp(i⟪x, t⟫)` is the plane wave with frequency `-t`. -/
theorem conj_exp_inner_mul_I {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x t : E) : conj (exp ((⟪x, t⟫ : ℂ) * I)) = exp ((⟪x, -t⟫ : ℂ) * I) := by
  simp [← exp_conj]

/-- The product of the plane wave with frequency `a` and the conjugate of the plane wave with
frequency `b` is the plane wave with frequency `a - b`. -/
theorem exp_mul_conj_exp_inner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x a b : E) :
    exp ((⟪x, a⟫ : ℂ) * I) * conj (exp ((⟪x, b⟫ : ℂ) * I)) = exp ((⟪x, a - b⟫ : ℂ) * I) := by
  simp [conj_exp_inner_mul_I, ← exp_add, sub_eq_add_neg, inner_add_right, add_mul]

/-- The characteristic function of a measure has modulus one at `0` exactly when the measure is a
probability measure. -/
theorem _root_.MeasureTheory.Measure.norm_charFun_zero_eq_one_iff {E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E) :
    ‖charFun μ 0‖ = 1 ↔ IsProbabilityMeasure μ := by
  rw [charFun_zero, norm_real, Real.norm_of_nonneg measureReal_nonneg,
    isProbabilityMeasure_iff_real]

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

/-- The characteristic function of every measure on a real inner product space with
`[OpensMeasurableSpace E]` is continuous. This weakens Mathlib's `MeasureTheory.continuous_charFun`,
which asks for a finite measure on a normed, second-countable Borel space: here the space need only
be seminormed with measurable open sets, and the measure need not be finite (if it is not, its
characteristic function is zero). -/
@[fun_prop]
theorem continuous_charFun_of_opensMeasurableSpace : Continuous (charFun μ) := by
  by_cases hμ : IsFiniteMeasure μ
  · simp_rw [funext charFun_apply]
    refine continuous_of_dominated (bound := fun _ ↦ 1)
      (fun t ↦ ?_) (fun t ↦ ?_) (integrable_const 1) (ae_of_all _ fun x ↦ ?_)
    · exact (by fun_prop : Continuous fun x : E ↦
        Complex.exp (inner ℝ x t * Complex.I)).aestronglyMeasurable
    · exact ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le
    · fun_prop
  · rw [charFun_of_not_isFiniteMeasure hμ]
    exact continuous_zero

/-- A characteristic function `φ` is integrable against a locally finite measure `ρ` as soon as
`t ↦ ‖t‖ * ‖φ t‖` is: it is continuous, so integrable near the origin. The measure `μ` with
characteristic function `φ` need not be finite. -/
theorem _root_.MeasureTheory.Integrable.integrable_charFun_of_norm_mul {ρ : Measure E}
    [IsLocallyFiniteMeasure ρ] (h : Integrable (fun t ↦ ‖t‖ * ‖charFun μ t‖) ρ) :
    Integrable (charFun μ) ρ :=
  have hφ : Continuous (charFun μ) := continuous_charFun_of_opensMeasurableSpace
  (hφ.locallyIntegrable 0).integrable_of_integrable_dist_mul_norm hφ.aestronglyMeasurable
    (by simpa using h)

/-- The product of a characteristic function with the conjugate of another is integrable against
every finite measure: it is continuous and bounded by `μ(E) ν(E)`. Neither `μ` nor `ν` needs to
be finite. -/
theorem integrable_charFun_mul_conj_charFun (μ ν ρ : Measure E) [IsFiniteMeasure ρ] :
    Integrable (fun t ↦ charFun μ t * conj (charFun ν t)) ρ := by
  refine (integrable_const (μ.real Set.univ * ν.real Set.univ)).mono'
    (continuous_charFun_of_opensMeasurableSpace.mul
      (continuous_conj.comp continuous_charFun_of_opensMeasurableSpace)).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (norm_charFun_le t) (norm_charFun_le t) (norm_nonneg _) measureReal_nonneg

/-- The squared distance between two characteristic functions is integrable against every finite
measure: it is continuous and bounded by `(μ(E) + ν(E))²`. Neither `μ` nor `ν` needs to be
finite. -/
theorem integrable_norm_charFun_sub_sq (μ ν ρ : Measure E) [IsFiniteMeasure ρ] :
    Integrable (fun t ↦ ‖charFun μ t - charFun ν t‖ ^ 2) ρ := by
  refine (integrable_const ((μ.real Set.univ + ν.real Set.univ) ^ 2)).mono'
    ((continuous_charFun_of_opensMeasurableSpace.sub
      continuous_charFun_of_opensMeasurableSpace).norm.pow 2).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (norm_charFun_le t) (norm_charFun_le t))) 2

variable [IsFiniteMeasure μ]

/-- The characteristic-function kernel is integrable against every finite measure. -/
theorem integrable_exp_inner_mul_I (a : E) :
    Integrable (fun y => exp (⟪y, a⟫ * I)) μ :=
  ((innerProbChar a).integrable μ).congr (.of_forall (innerProbChar_apply a))

omit [IsFiniteMeasure μ] in
/-- The characteristic function of a convolution is the product of the characteristic functions,
for arbitrary measures. Mathlib's `MeasureTheory.charFun_conv` asks for two finite measures on a
normed, second-countable Borel space; here the space need only be seminormed, with measurable
addition and measurable open sets. If one of the measures is not finite, both sides are zero. -/
@[simp]
protected theorem _root_.MeasureTheory.Measure.charFun_conv [MeasurableAdd₂ E] (μ ν : Measure E)
    (t : E) : charFun (μ ∗ ν) t = charFun μ t * charFun ν t := by
  by_cases hν : SFinite ν
  swap
  · have hν' : ¬ IsFiniteMeasure ν := fun _ ↦ hν inferInstance
    simp [Measure.conv_eq_zero_of_not_sfinite_right μ hν, charFun_of_not_isFiniteMeasure hν']
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := hfin
    simp only [charFun_apply]
    rw [integral_conv (integrable_exp_inner_mul_I t)]
    simp only [inner_add_left, ofReal_add, add_mul, Complex.exp_add, integral_const_mul,
      integral_mul_const]
  rcases eq_or_ne μ 0 with rfl | hμ₀
  · simp
  rcases eq_or_ne ν 0 with rfl | hν₀
  · simp
  -- Both measures are nonzero and one of them is infinite, so the convolution is infinite.
  have hconv : ¬ IsFiniteMeasure (μ ∗ ν) := by
    rw [not_and_or, not_isFiniteMeasure_iff, not_isFiniteMeasure_iff] at hfin
    rw [not_isFiniteMeasure_iff, Measure.conv_apply_univ]
    rcases hfin with h | h
    · rw [h, ENNReal.top_mul (Measure.measure_univ_ne_zero.2 hν₀)]
    · rw [h, ENNReal.mul_top (Measure.measure_univ_ne_zero.2 hμ₀)]
  rw [charFun_of_not_isFiniteMeasure hconv]
  rcases not_and_or.1 hfin with h | h <;> simp [charFun_of_not_isFiniteMeasure h]

/-- The characteristic function is additive in the measure: the characteristic function of the
sum of two finite measures is the sum of their characteristic functions. -/
@[simp]
theorem charFun_add_measure (ν : Measure E) [IsFiniteMeasure ν] (t : E) :
    charFun (μ + ν) t = charFun μ t + charFun ν t := by
  simp only [charFun_apply]
  exact integral_add_measure (integrable_exp_inner_mul_I t) (integrable_exp_inner_mul_I t)

/-- The integral of `cos ⟪x, t⟫` against a finite measure `μ` is the real part of the
characteristic function of `μ` at `t`. -/
theorem integral_cos_inner_eq_re_charFun (t : E) :
    ∫ x, Real.cos ⟪x, t⟫ ∂μ = (charFun μ t).re := by
  have hre := integral_re (integrable_exp_inner_mul_I (μ := μ) t)
  simp only [RCLike.re_to_complex, exp_ofReal_mul_I_re] at hre
  rw [charFun_apply, hre]

/-- The cosine of a real inner product is integrable against any finite measure. -/
theorem integrable_cos_inner (t : E) : Integrable (fun x ↦ Real.cos ⟪x, t⟫) μ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)

/-- The deficit of the real part from the total mass is the integral of one minus cosine. -/
theorem measureReal_univ_sub_re_charFun_eq_integral_one_sub_cos_inner (t : E) :
    μ.real Set.univ - (charFun μ t).re = ∫ x, (1 - Real.cos ⟪x, t⟫) ∂μ := by
  rw [integral_sub (integrable_const _) (integrable_cos_inner _), integral_cos_inner_eq_re_charFun,
    integral_const, smul_eq_mul, mul_one]

/-- The integral of `sin ⟪x, t⟫` against a finite measure `μ` is the imaginary part of the
characteristic function of `μ` at `t`. -/
theorem integral_sin_inner_eq_im_charFun (t : E) :
    ∫ x, Real.sin ⟪x, t⟫ ∂μ = (charFun μ t).im := by
  have him := integral_im (integrable_exp_inner_mul_I (μ := μ) t)
  simp only [RCLike.im_to_complex, exp_ofReal_mul_I_im] at him
  rw [charFun_apply, him]
/-- The kernel `(x, y) ↦ ∫ cos ⟪ω, x - y⟫ dμ(ω)` of a finite measure `μ` is continuous. -/
theorem continuous_integral_cos_inner_sub :
    Continuous fun p : E × E ↦ ∫ ω, Real.cos ⟪ω, p.1 - p.2⟫ ∂μ := by
  simp only [integral_cos_inner_eq_re_charFun]
  exact continuous_re.comp
    (continuous_charFun_of_opensMeasurableSpace.comp (continuous_fst.sub continuous_snd))

omit [IsFiniteMeasure μ] in
/-- If `‖ω‖` is integrable for the measure `μ`, the kernel `(x, y) ↦ ∫ cos ⟪ω, x - y⟫ dμ(ω)` varies
by at most `∫ ‖ω‖ dμ` times the displacement of its two arguments. The measure need not be finite:
if the cosine is not integrable for one pair of points, it is so for none, and the kernel is `0`. -/
theorem _root_.MeasureTheory.Integrable.abs_integral_cos_inner_sub_sub_le
    (hμ : Integrable (fun ω ↦ ‖ω‖) μ) (x y x' y' : E) :
    |∫ ω, Real.cos ⟪ω, x - y⟫ ∂μ - ∫ ω, Real.cos ⟪ω, x' - y'⟫ ∂μ| ≤
      (∫ ω, ‖ω‖ ∂μ) * (‖x - x'‖ + ‖y - y'‖) := by
  have hm (u : E) : AEStronglyMeasurable (fun ω ↦ Real.cos ⟪ω, u⟫) μ :=
    (Real.continuous_cos.comp
      (continuous_id.inner continuous_const)).measurable.aestronglyMeasurable
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  refine (hm _).norm_integral_sub_integral_le_of_norm_sub_le (hm _) (hμ.mul_const _)
    (.of_forall fun ω ↦ (Real.abs_cos_sub_cos_le _ _).trans ?_)
  rw [← inner_sub_right, sub_sub_sub_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))

end InnerProductSpace

section Real

/-- Multiplying the characteristic function of a measure `μ` on `ℝ` by the phase `exp (-(t * m) i)`
gives the characteristic function of the translate of `μ` by `-m`. -/
theorem _root_.MeasureTheory.Measure.charFun_mul_exp_neg_eq_charFun_map_add_const (μ : Measure ℝ)
    (m t : ℝ) : charFun μ t * cexp (-(t * m) * I) = charFun (μ.map (· + -m)) t := by
  rw [charFun_map_add_const]
  simp

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- `w ↦ cos (u * w)` is integrable for every finite measure on `ℝ`. -/
theorem integrable_cos_mul (u : ℝ) : Integrable (fun w ↦ Real.cos (u * w)) μ :=
  by simpa [mul_comm] using integrable_cos_inner (μ := μ) u

omit [IsFiniteMeasure μ] in
/-- For every measure `μ` on `ℝ`, `0 ≤ ∫ (1 - cos (t x)) dμ`. -/
theorem _root_.MeasureTheory.Measure.integral_one_sub_cos_mul_nonneg (μ : Measure ℝ) (t : ℝ) :
    0 ≤ ∫ x, (1 - Real.cos (t * x)) ∂μ :=
  integral_nonneg fun x ↦ sub_nonneg.2 (Real.cos_le_one (t * x))

/-- The characteristic-function kernel `x ↦ exp (t x i)` on `ℝ` is integrable against every finite
measure: the real-line form of `TauCeti.integrable_exp_inner_mul_I`. -/
theorem integrable_exp_mul_mul_I (t : ℝ) : Integrable (fun x : ℝ ↦ cexp (t * x * I)) μ := by
  simpa [mul_comm] using integrable_exp_inner_mul_I (μ := μ) t

omit [IsFiniteMeasure μ] in
/-- Multiplication by the characteristic-function kernel preserves integrability of a real
weight against any measure. -/
theorem integrable_exp_mul_mul_I_mul {w : ℝ → ℝ} (hw : Integrable w μ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ cexp (t * x * I) * w x) μ :=
  hw.ofReal.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x ↦ by
    rw [← ofReal_mul, norm_exp_ofReal_mul_I])

/-- The integral of `cos (t * x)` against a finite measure `μ` on `ℝ` is the real part of the
characteristic function of `μ` at `t`. -/
theorem integral_cos_mul_eq_re_charFun (t : ℝ) : ∫ x, Real.cos (t * x) ∂μ = (charFun μ t).re := by
  simpa [mul_comm] using integral_cos_inner_eq_re_charFun (μ := μ) t

/-- The integral of `sin (t * x)` against a finite measure `μ` on `ℝ` is the imaginary part of the
characteristic function of `μ` at `t`. -/
theorem integral_sin_mul_eq_im_charFun (t : ℝ) : ∫ x, Real.sin (t * x) ∂μ = (charFun μ t).im := by
  simpa [mul_comm] using integral_sin_inner_eq_im_charFun (μ := μ) t

/-- The integral of `cos (t * (x - v))` against a finite measure `μ` on `ℝ` is the real part of
the characteristic function of `μ` at `t` after rotation by the phase `-t * v`. -/
theorem integral_cos_mul_sub_eq_re_exp_mul_charFun (v t : ℝ) :
    ∫ x, Real.cos (t * (x - v)) ∂μ = (cexp (↑(-(t * v)) * I) * charFun μ t).re := by
  -- Translating `μ` by `-v` rotates its characteristic function by the phase `-t * v`
  -- (Mathlib's `MeasureTheory.charFun_map_add_const`).
  have hmap : ∫ x, Real.cos (t * (x - v)) ∂μ = ∫ y, Real.cos (t * y) ∂(μ.map (· + -v)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp [sub_eq_add_neg]
  rw [hmap, integral_cos_mul_eq_re_charFun t, charFun_map_add_const]
  simp [mul_comm]

/-- For a finite measure `μ` on `ℝ`, `μ(ℝ) - Re (charFun μ t) = ∫ (1 - cos (t x)) dμ`. -/
theorem measureReal_univ_sub_re_charFun (t : ℝ) :
    μ.real Set.univ - (charFun μ t).re = ∫ x, (1 - Real.cos (t * x)) ∂μ := by
  simpa [mul_comm] using
    measureReal_univ_sub_re_charFun_eq_integral_one_sub_cos_inner (μ := μ) t

omit [IsFiniteMeasure μ] in
/-- A measure `μ` on `ℝ` carried by `[-a, a]` has
`(1 - (t * a) ^ 2 / 2) * μ(ℝ) ≤ Re (charFun μ t)`, since `cos x ≥ 1 - x ^ 2 / 2`. For an infinite
measure both sides are `0`. -/
theorem one_sub_sq_div_two_mul_le_re_charFun {a : ℝ} (h : ∀ᵐ x ∂μ, |x| ≤ a) (t : ℝ) :
    (1 - (t * a) ^ 2 / 2) * μ.real Set.univ ≤ (charFun μ t).re := by
  by_cases hμ : IsFiniteMeasure μ
  swap
  · simp [charFun_of_not_isFiniteMeasure hμ, measureReal_def, not_isFiniteMeasure_iff.1 hμ]
  rw [← integral_cos_mul_eq_re_charFun, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (integrable_const _) (Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ fun x ↦ by simpa using Real.abs_cos_le_one (t * x))) ?_
  filter_upwards [h] with x hx
  have hxa : x ^ 2 ≤ a ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have htx : (t * x) ^ 2 ≤ (t * a) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left hxa (sq_nonneg t)
  linarith [Real.one_sub_sq_div_two_le_cos (x := t * x)]

end Real

/-- **No nonzero finite measure on `ℝ` is invariant under a nontrivial translation**: if the
translates of `μ` by `b` and by `b'` agree, then `b = b'`. -/
theorem _root_.MeasureTheory.Measure.eq_of_map_add_const_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NeZero μ] {b b' : ℝ} (h : μ.map (· + b) = μ.map (· + b')) : b = b' := by
  -- The phases `exp (i b t)` and `exp (i b' t)` agree where `charFun μ` does not vanish.
  obtain ⟨δ, hδ, hδne⟩ := Metric.eventually_nhds_iff.1
    ((continuous_charFun_of_opensMeasurableSpace (μ := μ)).continuousAt.eventually_ne
      (by simp [charFun_zero, measureReal_univ_ne_zero] : charFun μ 0 ≠ 0))
  by_contra hbb
  set β := b - b'
  set t := δ / (2 * (|β| * δ + 1)) with ht
  have ht0 : 0 < t := by positivity
  have htδ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg β) hδ.le) hδ.le]
  have hβt : |β * t| < 2 * Real.pi := by
    have : |β| * t < 1 := by
      rw [ht, mul_div_assoc', div_lt_one (by positivity)]
      nlinarith [mul_nonneg (abs_nonneg β) hδ.le]
    rw [abs_mul, abs_of_pos ht0]
    linarith [Real.two_le_pi]
  have hexp : cexp (↑(b * t) * I) = cexp (↑(b' * t) * I) := by
    have := congrArg (fun ν ↦ charFun ν t) h
    simp only [charFun_map_add_const] at this
    simpa [mul_comm] using mul_left_cancel₀ (hδne htδ) this
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hk' : β * t = k * (2 * Real.pi) := by
    have : b * t = b' * t + k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
    linarith [sub_mul b b' t]
  have hk0 : k = 0 := by
    rw [hk', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hβt
    have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hk0, Int.cast_zero, zero_mul] at hk'
  exact hbb (sub_eq_zero.1 ((mul_eq_zero.1 hk').resolve_right ht0.ne'))

end TauCeti
