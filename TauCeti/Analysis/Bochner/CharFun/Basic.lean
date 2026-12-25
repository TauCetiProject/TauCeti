/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Characteristic functions: kernel integrability, linearity, vanishing and continuity

The complex exponential kernel of a characteristic function is integrable against every finite
measure (`TauCeti.integrable_exp_inner_mul_I`), and its conjugate is the kernel at the opposite
frequency (`TauCeti.conj_exp_inner_mul_I`), so a kernel times the conjugate of another is the
kernel at the difference of the frequencies (`TauCeti.exp_mul_conj_exp_inner`). The
characteristic function of a measure that is not finite is zero
(`TauCeti.charFun_of_not_isFiniteMeasure`). The characteristic function is linear in the measure:
it scales with the measure (`TauCeti.charFun_smul_measure`,
`TauCeti.charFun_smul_nnreal_measure`) and is additive on finite measures
(`TauCeti.charFun_add_measure`), so the characteristic function of a mixture is the mixture of
the characteristic functions. On a real inner product space whose open sets are measurable
(`[OpensMeasurableSpace E]`), the characteristic function of every measure is continuous
(`TauCeti.continuous_charFun_of_opensMeasurableSpace`), so the product of one characteristic
function with the conjugate of another, and the squared distance between two characteristic
functions, are integrable against every finite measure
(`TauCeti.integrable_charFun_mul_conj_charFun`, `TauCeti.integrable_norm_charFun_sub_sq`).
There, the integral of `cos ⟪x, t⟫` against a finite measure is the real part of its
characteristic function at `t` (`TauCeti.integral_cos_inner_eq_re_charFun`). On the real line,
this reads `∫ x, cos (t * x) ∂μ = Re (charFun μ t)` (`TauCeti.integral_cos_mul_eq_re_charFun`),
and the integral of `cos (t * (x - v))` is the real part of the characteristic function at `t`
after rotation by the phase `-t * v` (`TauCeti.integral_cos_mul_sub_eq_re_exp_mul_charFun`).
Since `cos x ≥ 1 - x ^ 2 / 2`, a measure carried by `[-a, a]` has
`(1 - (t * a) ^ 2 / 2) * μ(ℝ) ≤ Re (charFun μ t)` (`TauCeti.one_sub_sq_div_two_mul_le_re_charFun`).
These facts support integral manipulations in characteristic-function formulas and
positive-definiteness proofs. Since the characteristic function of a nonzero finite measure on
`ℝ` does not vanish near the origin, such a measure is not invariant under a nontrivial
translation (`MeasureTheory.Measure.eq_of_map_add_const_eq`). For finite measures `Λ`, `μ`
and `ν` on a second-countable real inner product space, Fubini's theorem turns the kernel
`charFun Λ (x - y)` integrated against `μ ⊗ ν` into the `Λ`-integral of `φ_μ · conj φ_ν`
(`TauCeti.integral_charFun_sub_prod`), so the energy of `μ - ν` for the real kernel
`Re (charFun Λ (x - y))` is the `Λ`-integral of `‖φ_μ - φ_ν‖²`
(`TauCeti.integral_norm_charFun_sub_sq_eq`). On a complete normed space, zero energy at a
nonzero scale determines the measure when `Λ` has full support
(`MeasureTheory.Measure.ext_of_integral_norm_charFun_sub_sq_eq_zero`). If a finite measure `P`
dominates a measure `ν`, then `‖charFun P t‖ ≤ P(E) - ν(E) + ‖charFun ν t‖`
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

end InnerProductSpace

section Real

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The integral of `cos (t * x)` against a finite measure `μ` on `ℝ` is the real part of the
characteristic function of `μ` at `t`. -/
theorem integral_cos_mul_eq_re_charFun (t : ℝ) : ∫ x, Real.cos (t * x) ∂μ = (charFun μ t).re := by
  simpa [mul_comm] using integral_cos_inner_eq_re_charFun (μ := μ) t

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

/-- The characteristic function of the law of `x - y` under `μ ⊗ ν` is
`charFun μ t * conj (charFun ν t)`. For `ν = μ` it is the squared modulus of `charFun μ t`. -/
theorem charFun_map_sub_prod {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub₂ E]
    (μ ν : Measure E) [SFinite μ] [SFinite ν] (t : E) :
    charFun ((μ.prod ν).map fun p ↦ p.1 - p.2) t = charFun μ t * conj (charFun ν t) := by
  rw [← charFun_neg, charFun_apply,
    integral_map measurable_sub.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
  simp_rw [charFun_apply, ← integral_prod_mul, inner_sub_left, inner_neg_right, ← exp_add]
  congr 1 with p
  push_cast
  ring_nf

section Energy

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- The kernel `(x, y) ↦ charFun Λ (x - y)` of a finite measure `Λ` is integrable against every
finite measure on `E × E`: it is continuous and bounded by `Λ(E)`. -/
theorem integrable_charFun_sub (Λ : Measure E) (ρ : Measure (E × E)) [IsFiniteMeasure ρ] :
    Integrable (fun z : E × E ↦ charFun Λ (z.1 - z.2)) ρ :=
  (integrable_const (Λ.real Set.univ)).mono'
    (continuous_charFun_of_opensMeasurableSpace.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun _ ↦ norm_charFun_le _)

/-- **The characteristic-function kernel against a product measure.** For finite measures `Λ`,
`μ` and `ν`, the kernel `charFun Λ (x - y)` integrated against `μ ⊗ ν` is the `Λ`-integral of
`φ_μ · conj φ_ν`, where `φ_μ` and `φ_ν` are the characteristic functions of `μ` and `ν`.

This identity and the energy formula below are adapted from B. Braams, `lean-CKSD`,
`CKSD/Geometry/Kernels/Spectral.lean`
(`integral_spectralKernel_prod`),
<https://github.com/bjbraams/lean-CKSD>. -/
theorem integral_charFun_sub_prod (Λ μ ν : Measure E) [IsFiniteMeasure Λ] [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    ∫ z, charFun Λ (z.1 - z.2) ∂μ.prod ν = ∫ ξ, charFun μ ξ * conj (charFun ν ξ) ∂Λ := by
  let ρ := (μ.prod ν).map fun p ↦ p.1 - p.2
  have hflip : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    simp [real_inner_comm]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ E)
    Real.continuous_probChar (by simpa using (continuous_inner (𝕜 := ℝ) (E := E)).neg)
    (integrable_const (μ := Λ) (1 : ℂ)) (integrable_const (μ := ρ) (1 : ℂ))
  rw [hflip] at h
  have hswap : ∫ t, charFun Λ t ∂ρ = ∫ ξ, charFun ρ ξ ∂Λ := by
    simpa [VectorFourier.fourierIntegral_probChar, charFun_apply] using h
  rw [← integral_map measurable_sub.aemeasurable
    continuous_charFun_of_opensMeasurableSpace.aestronglyMeasurable, hswap]
  simp_rw [ρ, charFun_map_sub_prod]

/-- **Kernel energy of a difference of measures.** For finite measures `Λ`, `μ` and `ν`, the
`Λ`-integral of `‖φ_μ - φ_ν‖²` is the double integral of the real kernel
`Re (charFun Λ (x - y))` against `(μ - ν) ⊗ (μ - ν)`, written out as
`∫ k d(μ ⊗ μ) + ∫ k d(ν ⊗ ν) - 2 ∫ k d(μ ⊗ ν)`. In particular this energy is nonnegative. -/
theorem integral_norm_charFun_sub_sq_eq (Λ μ ν : Measure E) [IsFiniteMeasure Λ]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∫ ξ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2 ∂Λ =
      (∫ z, (charFun Λ (z.1 - z.2)).re ∂μ.prod μ) + (∫ z, (charFun Λ (z.1 - z.2)).re ∂ν.prod ν) -
        2 * ∫ z, (charFun Λ (z.1 - z.2)).re ∂μ.prod ν := by
  have hre (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      ∫ z, (charFun Λ (z.1 - z.2)).re ∂α.prod β =
        ∫ ξ, (charFun α ξ * conj (charFun β ξ)).re ∂Λ := by
    have h₁ := integral_re (integrable_charFun_sub Λ (α.prod β))
    have h₂ := integral_re (integrable_charFun_mul_conj_charFun α β Λ)
    simp only [RCLike.re_to_complex] at h₁ h₂
    rw [h₁, h₂, integral_charFun_sub_prod]
  have hi (α β : Measure E) :
      Integrable (fun ξ ↦ (charFun α ξ * conj (charFun β ξ)).re) Λ :=
    (integrable_charFun_mul_conj_charFun α β Λ).re
  rw [hre, hre, hre, ← integral_add (hi μ μ) (hi ν ν), ← integral_const_mul, ← integral_sub]
  · refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_re, conj_re, conj_im,
      sub_re, sub_im]
    ring
  · exact (hi μ μ).add (hi ν ν)
  · exact (hi μ ν).const_mul 2

end Energy

end TauCeti

/-- Finite measures agree if the squared distance between their characteristic functions
at a nonzero scale integrates to zero against a finite measure of full support. -/
theorem MeasureTheory.Measure.ext_of_integral_norm_charFun_sub_sq_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ ν Λ : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure Λ]
    [Λ.IsOpenPosMeasure] {r : ℝ} (hr : r ≠ 0)
    (h : ∫ ξ, ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2 ∂Λ = 0) : μ = ν := by
  have hint := (TauCeti.integrable_norm_charFun_sub_sq μ ν (Λ.map (r • ·))).comp_measurable
    (measurable_const_smul r)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).1 h
  have heq : (fun ξ : E ↦ charFun μ (r • ξ)) = fun ξ ↦ charFun ν (r • ξ) :=
    Measure.eq_of_ae_eq (hae.mono fun ξ hξ ↦ by simpa [sub_eq_zero] using hξ)
      (by fun_prop) (by fun_prop)
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  simpa [smul_inv_smul₀ hr] using congrFun heq (r⁻¹ • t)
