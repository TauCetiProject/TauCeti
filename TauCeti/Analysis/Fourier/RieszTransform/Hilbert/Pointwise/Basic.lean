/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The pointwise Hilbert transform on the line

The Hilbert transform of a function `f : ℝ → E` at a point `x` is the principal value

`H f (x) = π⁻¹ p.v. ∫ f(y) / (x - y) dy = lim_{ε → 0⁺} π⁻¹ ∫_{|x - y| > ε} f(y) / (x - y) dy`.

This file defines

* `TauCeti.hilbertTruncated f ε x`, the truncated integral `π⁻¹ ∫_{|x - y| > ε} f(y) / (x - y) dy`;
* `TauCeti.HasHilbertTransformAt f L x`, the statement that the truncated integrals at `x` tend
  to `L` as `ε → 0⁺`;
* `TauCeti.hilbertTransform f x`, the principal value where it exists and `0` where it does not;
* `TauCeti.maximalHilbertTransform f x = sup_{ε > 0} ‖H^{(ε)} f (x)‖`, valued in `[0, ∞]`.

The kernel is `1 / (π (x - y))`, for which the symbol of `H` is `-i sign ξ` with Mathlib's
Fourier transform. The truncated integrals are Bochner integrals, so they are `0` where the
integrand is not integrable; for `f ∈ Lᵖ` with `1 ≤ p < ∞` this never happens
(`TauCeti.integrableOn_inv_sub_smul_of_memLp`): on `{y | ε < |x - y|}` the kernel lies in the
conjugate Lebesgue space, and Hölder's inequality applies. Pointwise values of the principal
value are stated through `TauCeti.HasHilbertTransformAt`. Since the maximal truncation takes
values in `[0, ∞]`, it dominates the principal value at every point
(`TauCeti.enorm_hilbertTransform_le_maximalHilbertTransform`).

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Definition 5.1.1, Remark 5.1.2 and Definition 5.1.10.
* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, §1.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → E} {L M : E} {ε x : ℝ}

/-! ### Definitions and characteristic lemmas -/

/-- **The truncated Hilbert transform** `H^{(ε)} f (x) = π⁻¹ ∫_{|x - y| > ε} f(y) / (x - y) dy`.
For `f ∈ Lᵖ`, `1 ≤ p < ∞`, and `ε > 0` the integral converges absolutely
(`TauCeti.integrableOn_inv_sub_smul_of_memLp`); where the integrand is not integrable the
Bochner integral, and so the truncation, is `0`. -/
def hilbertTruncated (f : ℝ → E) (ε x : ℝ) : E :=
  Real.pi⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y

theorem hilbertTruncated_def (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated f ε x = Real.pi⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y :=
  (rfl)

/-- The principal value of the Hilbert transform of `f` at `x` exists and equals `L`: the
truncated integrals `hilbertTruncated f ε x` tend to `L` as `ε → 0⁺`. -/
def HasHilbertTransformAt (f : ℝ → E) (L : E) (x : ℝ) : Prop :=
  Tendsto (fun ε ↦ hilbertTruncated f ε x) (𝓝[>] 0) (𝓝 L)

theorem hasHilbertTransformAt_iff_tendsto :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε ↦ hilbertTruncated f ε x) (𝓝[>] 0) (𝓝 L) :=
  Iff.rfl

/-- The principal value of the Hilbert transform is unique. -/
theorem HasHilbertTransformAt.unique (hL : HasHilbertTransformAt f L x)
    (hM : HasHilbertTransformAt f M x) : L = M :=
  tendsto_nhds_unique hL hM

open Classical in
/-- **The Hilbert transform** `H f (x)`: the principal value of
`π⁻¹ ∫ f(y) / (x - y) dy` where it exists, and `0` where it does not. Pointwise values are
stated with `TauCeti.HasHilbertTransformAt`. -/
def hilbertTransform (f : ℝ → E) (x : ℝ) : E :=
  if h : ∃ L, HasHilbertTransformAt f L x then h.choose else 0

/-- Where the principal value exists, `TauCeti.hilbertTransform` is its value. -/
theorem HasHilbertTransformAt.hilbertTransform_eq (h : HasHilbertTransformAt f L x) :
    hilbertTransform f x = L := by
  have hex : ∃ L, HasHilbertTransformAt f L x := ⟨L, h⟩
  rw [hilbertTransform, dite_eq_left hex]
  exact hex.choose_spec.unique h

/-- Where the principal value does not exist, `TauCeti.hilbertTransform` is `0`. -/
theorem hilbertTransform_of_not_exists (h : ¬∃ L, HasHilbertTransformAt f L x) :
    hilbertTransform f x = 0 := by
  rw [hilbertTransform, dite_eq_right h]

theorem hasHilbertTransformAt_hilbertTransform_iff :
    HasHilbertTransformAt f (hilbertTransform f x) x ↔ ∃ L, HasHilbertTransformAt f L x :=
  ⟨fun h ↦ ⟨_, h⟩, fun ⟨_, h⟩ ↦ h.hilbertTransform_eq ▸ h⟩

/-- **The maximal Hilbert transform** `H^* f (x) = sup_{ε > 0} ‖H^{(ε)} f (x)‖`, with values in
`[0, ∞]`. -/
def maximalHilbertTransform (f : ℝ → E) (x : ℝ) : ℝ≥0∞ :=
  ⨆ ε > (0 : ℝ), ‖hilbertTruncated f ε x‖ₑ

theorem maximalHilbertTransform_def (f : ℝ → E) (x : ℝ) :
    maximalHilbertTransform f x = ⨆ ε > (0 : ℝ), ‖hilbertTruncated f ε x‖ₑ :=
  (rfl)

theorem enorm_hilbertTruncated_le_maximalHilbertTransform (hε : 0 < ε) :
    ‖hilbertTruncated f ε x‖ₑ ≤ maximalHilbertTransform f x :=
  le_iSup₂ (f := fun ε (_ : 0 < ε) ↦ ‖hilbertTruncated f ε x‖ₑ) ε hε

theorem maximalHilbertTransform_le_iff {c : ℝ≥0∞} :
    maximalHilbertTransform f x ≤ c ↔ ∀ ε > 0, ‖hilbertTruncated f ε x‖ₑ ≤ c :=
  iSup₂_le_iff

/-- The maximal truncation dominates the principal value wherever it exists. -/
theorem HasHilbertTransformAt.enorm_le_maximalHilbertTransform
    (h : HasHilbertTransformAt f L x) : ‖L‖ₑ ≤ maximalHilbertTransform f x :=
  le_of_tendsto h.eNorm (eventually_nhdsWithin_of_forall fun _ hε ↦
    enorm_hilbertTruncated_le_maximalHilbertTransform hε)

/-- The maximal truncation dominates the Hilbert transform at every point: where the principal
value does not exist, the Hilbert transform is `0`. -/
theorem enorm_hilbertTransform_le_maximalHilbertTransform (f : ℝ → E) (x : ℝ) :
    ‖hilbertTransform f x‖ₑ ≤ maximalHilbertTransform f x := by
  by_cases h : ∃ L, HasHilbertTransformAt f L x
  · exact (hasHilbertTransformAt_hilbertTransform_iff.2 h).enorm_le_maximalHilbertTransform
  · simp [hilbertTransform_of_not_exists h]

/-! ### Linearity -/

@[simp]
theorem hilbertTruncated_neg (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated (-f) ε x = -hilbertTruncated f ε x := by
  simp only [hilbertTruncated_def, Pi.neg_apply, smul_neg, integral_neg]

theorem HasHilbertTransformAt.neg (h : HasHilbertTransformAt f L x) :
    HasHilbertTransformAt (-f) (-L) x := by
  simpa only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_neg] using
    (hasHilbertTransformAt_iff_tendsto.1 h).neg

@[simp]
theorem hilbertTransform_neg (f : ℝ → E) (x : ℝ) :
    hilbertTransform (-f) x = -hilbertTransform f x := by
  by_cases h : ∃ L, HasHilbertTransformAt f L x
  · exact (hasHilbertTransformAt_hilbertTransform_iff.2 h).neg.hilbertTransform_eq
  · have h' : ¬∃ L, HasHilbertTransformAt (-f) L x := fun ⟨L, hL⟩ ↦
      h ⟨-L, by simpa only [neg_neg] using hL.neg⟩
    rw [hilbertTransform_of_not_exists h, hilbertTransform_of_not_exists h', neg_zero]

section Smul

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

@[simp]
theorem hilbertTruncated_const_smul (c : 𝕜) (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated (c • f) ε x = c • hilbertTruncated f ε x := by
  simp only [hilbertTruncated_def, Pi.smul_apply, smul_comm _ c, integral_smul]

theorem HasHilbertTransformAt.const_smul (h : HasHilbertTransformAt f L x) (c : 𝕜) :
    HasHilbertTransformAt (c • f) (c • L) x := by
  simpa only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_const_smul] using
    (hasHilbertTransformAt_iff_tendsto.1 h).const_smul c

@[simp]
theorem hilbertTransform_const_smul (c : 𝕜) (f : ℝ → E) (x : ℝ) :
    hilbertTransform (c • f) x = c • hilbertTransform f x := by
  by_cases h : ∃ L, HasHilbertTransformAt f L x
  · exact ((hasHilbertTransformAt_hilbertTransform_iff.2 h).const_smul c).hilbertTransform_eq
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : HasHilbertTransformAt ((0 : 𝕜) • f) 0 x := by
      simp only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_const_smul]
      simp only [zero_smul]
      exact tendsto_const_nhds
    rw [h0.hilbertTransform_eq, zero_smul]
  · have h' : ¬∃ L, HasHilbertTransformAt (c • f) L x := fun ⟨L, hL⟩ ↦
      h ⟨c⁻¹ • L, by simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hL.const_smul c⁻¹⟩
    rw [hilbertTransform_of_not_exists h, hilbertTransform_of_not_exists h', smul_zero]

end Smul

/-- The truncated Hilbert transform is additive on functions whose truncated integrals at `x`
converge absolutely. -/
theorem hilbertTruncated_add
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : IntegrableOn (fun y ↦ (x - y)⁻¹ • g y) {y : ℝ | ε < |x - y|}) :
    hilbertTruncated (f + g) ε x = hilbertTruncated f ε x + hilbertTruncated g ε x := by
  simp only [hilbertTruncated_def, Pi.add_apply, smul_add, integral_add hf hg]

/-- The principal value is additive on functions whose truncated integrals at `x` converge
absolutely for all small `ε > 0`. -/
theorem HasHilbertTransformAt.add (hfL : HasHilbertTransformAt f L x)
    (hgM : HasHilbertTransformAt g M x)
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • g y) {y : ℝ | ε < |x - y|}) :
    HasHilbertTransformAt (f + g) (L + M) x := by
  refine (Tendsto.add hfL hgM).congr' ?_
  filter_upwards [hf, hg] with ε hfε hgε
  exact (hilbertTruncated_add hfε hgε).symm

/-- The principal value is subtractive on functions whose truncated integrals at `x` converge
absolutely for all small `ε > 0`. -/
theorem HasHilbertTransformAt.sub (hfL : HasHilbertTransformAt f L x)
    (hgM : HasHilbertTransformAt g M x)
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • g y) {y : ℝ | ε < |x - y|}) :
    HasHilbertTransformAt (f - g) (L - M) x := by
  simpa only [sub_eq_add_neg] using hfL.add hgM.neg hf
    (hg.mono fun _ h ↦ by simp only [Pi.neg_apply, smul_neg]; exact h.neg)

/-! ### Absolute convergence of the truncations on `Lᵖ` -/

/-- The truncated Hilbert kernel `1_{ε < |t|} t⁻¹` lies in `L^q` for every `1 < q ≤ ∞`. -/
theorem memLp_indicator_inv_of_one_lt (hε : 0 < ε) {q : ℝ≥0∞} (hq : 1 < q) :
    MemLp ({t : ℝ | ε < |t|}.indicator fun t ↦ t⁻¹) q := by
  have hS : MeasurableSet {t : ℝ | ε < |t|} := measurableSet_lt measurable_const (by fun_prop)
  have hk : AEStronglyMeasurable ({t : ℝ | ε < |t|}.indicator fun t ↦ t⁻¹) volume :=
    (measurable_inv.indicator hS).aestronglyMeasurable
  rcases eq_or_ne q ∞ with rfl | hq_top
  · refine memLp_top_of_bound hk ε⁻¹ (.of_forall fun t ↦ ?_)
    by_cases ht : ε < |t|
    · rw [indicator_of_mem ht, norm_inv, Real.norm_eq_abs]
      exact inv_anti₀ hε ht.le
    · rw [indicator_of_notMem ht, norm_zero]
      positivity
  set s := q.toReal
  have hs : 1 < s := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).2 hq
  refine (integrable_norm_rpow_iff hk (zero_lt_one.trans hq).ne' hq_top).1 ?_
  refine Integrable.mono' (((integrable_one_add_norm (E := ℝ) (μ := volume) (r := s)
    (by simpa using hs)).const_mul ((1 + ε⁻¹) ^ s)))
    (hk.norm.aemeasurable.pow_const s).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases ht : ε < |t|
  · have ht0 : 0 < |t| := hε.trans ht
    have hkey : |t|⁻¹ ≤ (1 + ε⁻¹) * (1 + |t|)⁻¹ := by
      have heq : |t|⁻¹ = (|t|⁻¹ + 1) * (1 + |t|)⁻¹ := by
        field_simp
      rw [heq, add_comm (1 : ℝ) ε⁻¹]
      gcongr
    rw [indicator_of_mem ht, norm_inv, Real.norm_eq_abs, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
  · rw [indicator_of_notMem ht, norm_zero, Real.zero_rpow (by positivity)]
    positivity

/-- **Absolute convergence of the truncations.** For `f ∈ Lᵖ`, `1 ≤ p < ∞`, every `x` and every
`ε > 0`, the integrand `(x - y)⁻¹ f(y)` of the truncated Hilbert transform is integrable on
`{y | ε < |x - y|}`: there the kernel lies in the conjugate Lebesgue space. -/
theorem integrableOn_inv_sub_smul_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (x : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} := by
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp
  have hq : 1 < p.conjExponent := by
    rw [ENNReal.conjExponent]
    exact ENNReal.lt_add_right ENNReal.one_ne_top
      (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top hp'))
  have hconv := ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (memLp_indicator_inv_of_one_lt hε hq) hf x
  have hS : MeasurableSet {y : ℝ | ε < |x - y|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← integrable_indicator_iff hS]
  refine (hconv.integrable.comp_sub_left x).congr (.of_forall fun y ↦ ?_)
  by_cases hy : ε < |x - y|
  · simp [indicator_of_mem, hy]
  · simp [indicator_of_notMem, hy]

end TauCeti
