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
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.SpecialFunctions.Integrability.Inv
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.OddSymmetric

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
integrand is not integrable; for `f ∈ Lᵖ` with `1 ≤ p < ∞` and `ε > 0` this never happens
(`TauCeti.integrableOn_inv_sub_smul_of_memLp`): on `{y | ε < |x - y|}` the kernel lies in the
conjugate Lebesgue space (`TauCeti.memLp_indicator_inv_of_one_lt`), and Hölder's inequality
applies. All four objects depend only on the almost-everywhere class of `f`
(`TauCeti.hilbertTruncated_congr_ae` and its consequences). Pointwise values of the principal
value are stated through `TauCeti.HasHilbertTransformAt`. Since the maximal truncation takes
values in `[0, ∞]`, it dominates the principal value at every point
(`TauCeti.enorm_hilbertTransform_le_maximalHilbertTransform`).

The substitution `y = x - t` centres the truncation at `x`
(`TauCeti.hilbertTruncated_eq_integral_hilbertKernel`). Where the truncations converge absolutely,
the principal value commutes with continuous linear maps
(`TauCeti.HasHilbertTransformAt.continuousLinearMap_comp`). For real or complex scalar functions it
commutes with complex conjugation everywhere, since the kernel is real
(`TauCeti.hilbertTransform_conj`), and the maximal transform is unchanged by it
(`TauCeti.maximalHilbertTransform_conj`). Existence transfers from a function
agreeing on a punctured neighbourhood of `x` whose truncations converge absolutely for all
sufficiently small positive cutoffs (`Filter.EventuallyEq.exists_hasHilbertTransformAt`).

For `0 ≤ ε`, folding the truncated integral along `y = x ∓ t` writes it as an integral of the
odd difference of `f` around `x`:

`H^{(ε)} f (x) = π⁻¹ ∫_ε^∞ (f(x - t) - f(x + t)) / t dt`

(`TauCeti.hilbertTruncated_eq_integral_Ioi`). When this odd difference, divided by `t`, is
integrable on `(0, ∞)`, the principal value exists and is the same integral from `0`
(`TauCeti.hasHilbertTransformAt_of_integrableOn_Ioi`).

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Definition 5.1.1, Remark 5.1.2, Definition 5.1.10 and §5.1.1.
* F. W. King, *Hilbert Transforms*, Volume 1, Cambridge University Press, 2009, §1.2.
* B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>, commit `33d8c89`), file
  `SFIT/Hilbert/Basic/PrincipalValue.lean`: the form of the truncation `hilbertTruncated` is that
  of its definition, and it also proves the linearity of the truncations and principal values.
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
  tendsto_nhds_unique (hasHilbertTransformAt_iff_tendsto.1 hL)
    (hasHilbertTransformAt_iff_tendsto.1 hM)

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
theorem hilbertTransform_eq_zero_of_not_exists (h : ¬∃ L, HasHilbertTransformAt f L x) :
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

theorem maximalHilbertTransform_le_iff {c : ℝ≥0∞} :
    maximalHilbertTransform f x ≤ c ↔ ∀ ε > 0, ‖hilbertTruncated f ε x‖ₑ ≤ c :=
  iSup₂_le_iff

/-! ### Centring the truncated integrand -/

private theorem measurableSet_lt_abs_sub (ε x : ℝ) : MeasurableSet {y : ℝ | ε < |x - y|} :=
  measurableSet_lt measurable_const (by fun_prop)

/-- The substitution `y = x - t` centres the truncated Hilbert integrand at `x`. -/
private theorem indicator_inv_sub_smul_eq :
    ({y : ℝ | ε < |x - y|}.indicator fun y ↦ (x - y)⁻¹ • f y) =
      fun y ↦ {t : ℝ | ε < |t|}.indicator (fun t ↦ t⁻¹ • f (x - t)) (x - y) := by
  ext y
  simp only [indicator_apply, mem_ofPred_eq, sub_sub_cancel]

private theorem integrableOn_inv_sub_smul_iff :
    IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} ↔
      Integrable ({t : ℝ | ε < |t|}.indicator fun t ↦ t⁻¹ • f (x - t)) := by
  rw [← integrable_indicator_iff (measurableSet_lt_abs_sub ε x), indicator_inv_sub_smul_eq,
    integrable_comp_sub_left]

private theorem setIntegral_inv_sub_smul_eq_integral_indicator :
    ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y =
      ∫ t, ({t : ℝ | ε < |t|}.indicator fun t ↦ t⁻¹ • f (x - t)) t := by
  rw [← integral_indicator (measurableSet_lt_abs_sub ε x), indicator_inv_sub_smul_eq,
    integral_sub_left_eq_self]

/-- The truncated integral at `x` converges absolutely if and only if the centred integrand
`f (x - t) / (π t)` is integrable on `{t | ε < |t|}`. -/
theorem integrableOn_inv_sub_smul_iff_integrableOn_hilbertKernel :
    IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} ↔
      IntegrableOn (fun t ↦ (Real.pi * t)⁻¹ • f (x - t)) {t : ℝ | ε < |t|} := by
  simp only [integrableOn_inv_sub_smul_iff, mul_inv, mul_smul]
  rw [integrable_indicator_iff (measurableSet_lt measurable_const (by fun_prop))]
  exact (integrable_smul_iff (inv_ne_zero Real.pi_ne_zero) _).symm

/-- **The centred truncation**: `H^{(ε)} f (x) = ∫_{ε < |t|} f (x - t) / (π t) dt`. -/
theorem hilbertTruncated_eq_integral_hilbertKernel (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated f ε x = ∫ t in {t : ℝ | ε < |t|}, (Real.pi * t)⁻¹ • f (x - t) := by
  rw [hilbertTruncated_def, setIntegral_inv_sub_smul_eq_integral_indicator,
    integral_indicator (measurableSet_lt measurable_const (by fun_prop)), ← integral_smul]
  simp only [mul_inv, mul_smul]

/-! ### The maximal truncation dominates every truncation -/

/-- Every truncation is dominated by the maximal truncation. For `ε ≤ 0` the truncation is the
integral over the whole line: either it converges absolutely, and is then the limit of the
truncations as `ε → 0⁺`, or it is the Bochner junk value `0`. -/
theorem enorm_hilbertTruncated_le_maximalHilbertTransform (f : ℝ → E) (ε x : ℝ) :
    ‖hilbertTruncated f ε x‖ₑ ≤ maximalHilbertTransform f x := by
  have hle : ∀ δ > 0, ‖hilbertTruncated f δ x‖ₑ ≤ maximalHilbertTransform f x := fun δ hδ ↦
    le_iSup₂ (f := fun δ (_ : 0 < δ) ↦ ‖hilbertTruncated f δ x‖ₑ) δ hδ
  rcases lt_or_ge 0 ε with hε | hε
  · exact hle ε hε
  by_cases hint : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}
  · have hcov : AECover (volume.restrict {y : ℝ | ε < |x - y|}) (𝓝[>] 0)
        fun δ ↦ {y : ℝ | δ < |x - y|} := by
      refine ⟨ae_restrict_of_ae ?_, fun δ ↦ measurableSet_lt_abs_sub δ x⟩
      filter_upwards [(countable_singleton x).ae_notMem volume] with y (hy : y ≠ x)
      exact nhdsWithin_le_nhds (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hy.symm)))
    have key : Tendsto (fun δ ↦ hilbertTruncated f δ x) (𝓝[>] 0)
        (𝓝 (hilbertTruncated f ε x)) := by
      rw [hilbertTruncated_def f ε x]
      refine ((hcov.integral_tendsto_of_countably_generated hint).const_smul Real.pi⁻¹).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hsub : {y : ℝ | δ < |x - y|} ⊆ {y : ℝ | ε < |x - y|} := fun y (hy : δ < |x - y|) ↦
        (hε.trans_lt hδ).trans hy
      rw [hilbertTruncated_def, Measure.restrict_restrict (measurableSet_lt_abs_sub δ x),
        inter_eq_left.2 hsub]
    exact le_of_tendsto key.eNorm (eventually_nhdsWithin_of_forall hle)
  · rw [hilbertTruncated_def, integral_undef hint, smul_zero, eNorm_zero]
    exact zero_le

/-- The maximal truncation dominates the principal value wherever it exists. -/
theorem HasHilbertTransformAt.enorm_le_maximalHilbertTransform
    (h : HasHilbertTransformAt f L x) : ‖L‖ₑ ≤ maximalHilbertTransform f x :=
  le_of_tendsto (hasHilbertTransformAt_iff_tendsto.1 h).eNorm
    (.of_forall fun ε ↦ enorm_hilbertTruncated_le_maximalHilbertTransform f ε x)

/-- The maximal truncation dominates the Hilbert transform at every point: where the principal
value does not exist, the Hilbert transform is `0`. -/
theorem enorm_hilbertTransform_le_maximalHilbertTransform (f : ℝ → E) (x : ℝ) :
    ‖hilbertTransform f x‖ₑ ≤ maximalHilbertTransform f x := by
  by_cases h : ∃ L, HasHilbertTransformAt f L x
  · exact (hasHilbertTransformAt_hilbertTransform_iff.2 h).enorm_le_maximalHilbertTransform
  · simp [hilbertTransform_eq_zero_of_not_exists h]

/-! ### Almost-everywhere congruence -/

/-- The truncated Hilbert transform depends only on the almost-everywhere class of `f`. -/
theorem hilbertTruncated_congr_ae (h : f =ᵐ[volume] g) (ε x : ℝ) :
    hilbertTruncated f ε x = hilbertTruncated g ε x := by
  rw [hilbertTruncated_def, hilbertTruncated_def,
    setIntegral_congr_ae (measurableSet_lt_abs_sub ε x) (h.mono fun y hy _ ↦ by rw [hy])]

theorem hasHilbertTransformAt_congr_ae (h : f =ᵐ[volume] g) :
    HasHilbertTransformAt f L x ↔ HasHilbertTransformAt g L x := by
  simp only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_congr_ae h]

theorem hilbertTransform_congr_ae (h : f =ᵐ[volume] g) (x : ℝ) :
    hilbertTransform f x = hilbertTransform g x := by
  by_cases hf : ∃ L, HasHilbertTransformAt f L x
  · exact ((hasHilbertTransformAt_congr_ae h).1
      (hasHilbertTransformAt_hilbertTransform_iff.2 hf)).hilbertTransform_eq.symm
  · have hg : ¬∃ L, HasHilbertTransformAt g L x := fun ⟨L, hL⟩ ↦
      hf ⟨L, (hasHilbertTransformAt_congr_ae h).2 hL⟩
    rw [hilbertTransform_eq_zero_of_not_exists hf, hilbertTransform_eq_zero_of_not_exists hg]

theorem maximalHilbertTransform_congr_ae (h : f =ᵐ[volume] g) (x : ℝ) :
    maximalHilbertTransform f x = maximalHilbertTransform g x := by
  simp only [maximalHilbertTransform_def, hilbertTruncated_congr_ae h]

/-! ### Constant functions -/

/-- The truncated Hilbert transform of a constant function is `0`. For a nonzero constant the
truncated integral does not converge absolutely, and this is the value of the Bochner integral of a
function that is not integrable. -/
@[simp]
theorem hilbertTruncated_const (c : E) (ε x : ℝ) : hilbertTruncated (fun _ ↦ c) ε x = 0 := by
  rw [hilbertTruncated_eq_integral_hilbertKernel]
  refine setIntegral_eq_zero_of_odd ?_ (.of_forall fun t ↦ ?_)
  · ext t
    rw [Set.mem_neg, mem_ofPred_eq, mem_ofPred_eq, abs_neg]
  · rw [mul_neg, inv_neg, neg_smul]

/-- A constant function has Hilbert principal value zero at every point. -/
theorem hasHilbertTransformAt_const (c : E) (x : ℝ) :
    HasHilbertTransformAt (fun _ ↦ c) 0 x := by
  simpa only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_const] using tendsto_const_nhds

/-- The Hilbert transform of a constant function vanishes. -/
@[simp]
theorem hilbertTransform_const (c : E) (x : ℝ) : hilbertTransform (fun _ ↦ c) x = 0 :=
  (hasHilbertTransformAt_const c x).hilbertTransform_eq

/-- The maximal Hilbert transform of a constant function vanishes. -/
@[simp]
theorem maximalHilbertTransform_const (c : E) (x : ℝ) :
    maximalHilbertTransform (fun _ ↦ c) x = 0 := by
  simp [maximalHilbertTransform_def]

/-! ### Linearity -/

@[simp]
theorem hilbertTruncated_zero (ε x : ℝ) : hilbertTruncated (0 : ℝ → E) ε x = 0 := by
  simp only [hilbertTruncated_def, Pi.zero_apply, smul_zero, integral_zero]

theorem hasHilbertTransformAt_zero (x : ℝ) : HasHilbertTransformAt (0 : ℝ → E) 0 x := by
  simpa only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_zero] using tendsto_const_nhds

@[simp]
theorem hilbertTransform_zero (x : ℝ) : hilbertTransform (0 : ℝ → E) x = 0 :=
  (hasHilbertTransformAt_zero x).hilbertTransform_eq

@[simp]
theorem maximalHilbertTransform_zero (x : ℝ) : maximalHilbertTransform (0 : ℝ → E) x = 0 := by
  simp [maximalHilbertTransform_def]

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
    rw [hilbertTransform_eq_zero_of_not_exists h, hilbertTransform_eq_zero_of_not_exists h',
      neg_zero]

@[simp]
theorem maximalHilbertTransform_neg (f : ℝ → E) (x : ℝ) :
    maximalHilbertTransform (-f) x = maximalHilbertTransform f x := by
  simp only [maximalHilbertTransform_def, hilbertTruncated_neg, eNorm_neg]

section Smul

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [DistribMulAction 𝕜 E] [NormSMulClass 𝕜 E]

@[simp]
theorem hilbertTruncated_const_smul (c : 𝕜) (f : ℝ → E) (ε x : ℝ) :
    hilbertTruncated (c • f) ε x = c • hilbertTruncated f ε x := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- `0 • v = 0`, since `‖0 • v‖ = 0`.
    have h0 (v : E) : (0 : 𝕜) • v = 0 := norm_eq_zero.1 (by rw [norm_smul, norm_zero, zero_mul])
    simp only [hilbertTruncated_def, Pi.smul_apply, h0, smul_zero, integral_zero]
  -- `c • ·` is additive and bounded with bounded inverse, hence an `ℝ`-linear homeomorphism.
  have hcont (a : 𝕜) : Continuous (a • · : E → E) :=
    AddMonoidHomClass.continuous_of_bound (DistribSMul.toAddMonoidHom E a) ‖a‖
      fun v ↦ (norm_smul a v).le
  let e := (DistribMulAction.toAddEquiv E (Units.mk0 c hc)).toRealLinearEquiv (hcont c)
    (hcont c⁻¹)
  have he (v : E) : c • v = e v := rfl
  simp only [hilbertTruncated_def, Pi.smul_apply, he, ← map_smul, e.integral_comp_comm]

theorem HasHilbertTransformAt.const_smul (h : HasHilbertTransformAt f L x) (c : 𝕜) :
    HasHilbertTransformAt (c • f) (c • L) x := by
  -- `c • ·` is additive and bounded, hence continuous.
  have : ContinuousConstSMul 𝕜 E := ⟨fun a ↦
    AddMonoidHomClass.continuous_of_bound (DistribSMul.toAddMonoidHom E a) ‖a‖
      fun v ↦ (norm_smul a v).le⟩
  simpa only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_const_smul] using
    (hasHilbertTransformAt_iff_tendsto.1 h).const_smul c

@[simp]
theorem hilbertTransform_const_smul (c : 𝕜) (f : ℝ → E) (x : ℝ) :
    hilbertTransform (c • f) x = c • hilbertTransform f x := by
  by_cases h : ∃ L, HasHilbertTransformAt f L x
  · exact ((hasHilbertTransformAt_hilbertTransform_iff.2 h).const_smul c).hilbertTransform_eq
  rcases eq_or_ne c 0 with rfl | hc
  · -- `0 • v = 0`, since `‖0 • v‖ = 0`.
    have h0 (v : E) : (0 : 𝕜) • v = 0 := norm_eq_zero.1 (by rw [norm_smul, norm_zero, zero_mul])
    rw [show (0 : 𝕜) • f = 0 from funext fun y ↦ h0 (f y), h0, hilbertTransform_zero]
  · have h' : ¬∃ L, HasHilbertTransformAt (c • f) L x := fun ⟨L, hL⟩ ↦
      h ⟨c⁻¹ • L, by simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hL.const_smul c⁻¹⟩
    rw [hilbertTransform_eq_zero_of_not_exists h, hilbertTransform_eq_zero_of_not_exists h',
      smul_zero]

@[simp]
theorem maximalHilbertTransform_const_smul (c : 𝕜) (f : ℝ → E) (x : ℝ) :
    maximalHilbertTransform (c • f) x = ‖c‖ₑ * maximalHilbertTransform f x := by
  simp only [maximalHilbertTransform_def, hilbertTruncated_const_smul, eNorm_smul,
    ENNReal.mul_iSup]

end Smul

section Conj

open scoped ComplexConjugate

variable {𝕜 : Type*} [RCLike 𝕜] {φ : ℝ → 𝕜} {c : 𝕜}

/-- The truncated Hilbert transform commutes with complex conjugation, since its kernel is
real. -/
@[simp]
theorem hilbertTruncated_conj (φ : ℝ → 𝕜) (ε x : ℝ) :
    hilbertTruncated (fun y ↦ conj (φ y)) ε x = conj (hilbertTruncated φ ε x) := by
  simp only [hilbertTruncated_def, RCLike.conj_smul, ← integral_conj]

/-- If the principal value of `φ` at `x` is `c`, that of its complex conjugate is `conj c`. -/
theorem HasHilbertTransformAt.conj (h : HasHilbertTransformAt φ c x) :
    HasHilbertTransformAt (fun y ↦ conj (φ y)) (conj c) x := by
  simpa only [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_conj, Function.comp_def] using
    (RCLike.continuous_conj.tendsto c).comp (hasHilbertTransformAt_iff_tendsto.1 h)

/-- The principal value commutes with complex conjugation, at every point. -/
@[simp]
theorem hilbertTransform_conj (φ : ℝ → 𝕜) (x : ℝ) :
    hilbertTransform (fun y ↦ conj (φ y)) x = conj (hilbertTransform φ x) := by
  by_cases h : ∃ c, HasHilbertTransformAt φ c x
  · exact (hasHilbertTransformAt_hilbertTransform_iff.2 h).conj.hilbertTransform_eq
  · have h' : ¬∃ c, HasHilbertTransformAt (fun y ↦ conj (φ y)) c x := fun ⟨c, hc⟩ ↦
      h ⟨conj c, by simpa only [RCLike.conj_conj] using hc.conj⟩
    rw [hilbertTransform_eq_zero_of_not_exists h, hilbertTransform_eq_zero_of_not_exists h',
      map_zero]

/-- The maximal Hilbert transform is invariant under complex conjugation, at every point. -/
@[simp]
theorem maximalHilbertTransform_conj (φ : ℝ → 𝕜) (x : ℝ) :
    maximalHilbertTransform (fun y ↦ conj (φ y)) x = maximalHilbertTransform φ x := by
  simp only [maximalHilbertTransform_def, hilbertTruncated_conj, RCLike.eNorm_conj]

end Conj

/-- In a space that is not complete every Bochner integral is `0`, and so is every principal
value. -/
theorem hasHilbertTransformAt_zero_of_not_completeSpace (hE : ¬CompleteSpace E)
    (f : ℝ → E) (x : ℝ) : HasHilbertTransformAt f 0 x := by
  simp [hasHilbertTransformAt_iff_tendsto, hilbertTruncated_def,
    integral_of_not_completeSpace hE]

/-- The truncated Hilbert transform is additive on functions whose truncated integrals at `x`
converge absolutely. -/
theorem hilbertTruncated_add
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : IntegrableOn (fun y ↦ (x - y)⁻¹ • g y) {y : ℝ | ε < |x - y|}) :
    hilbertTruncated (f + g) ε x = hilbertTruncated f ε x + hilbertTruncated g ε x := by
  simp only [hilbertTruncated_def, Pi.add_apply, smul_add, integral_add hf hg]

/-- The truncated Hilbert transform is subtractive on functions whose truncated integrals at `x`
converge absolutely. -/
theorem hilbertTruncated_sub
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : IntegrableOn (fun y ↦ (x - y)⁻¹ • g y) {y : ℝ | ε < |x - y|}) :
    hilbertTruncated (f - g) ε x = hilbertTruncated f ε x - hilbertTruncated g ε x := by
  simp only [hilbertTruncated_def, Pi.sub_apply, smul_sub, integral_sub hf hg]

/-- The principal value is additive on functions whose truncated integrals at `x` converge
absolutely for all small `ε > 0`. -/
theorem HasHilbertTransformAt.add (hfL : HasHilbertTransformAt f L x)
    (hgM : HasHilbertTransformAt g M x)
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • g y) {y : ℝ | ε < |x - y|}) :
    HasHilbertTransformAt (f + g) (L + M) x := by
  rw [hasHilbertTransformAt_iff_tendsto] at hfL hgM ⊢
  refine (hfL.add hgM).congr' ?_
  filter_upwards [hf, hg] with ε hfε hgε
  exact (hilbertTruncated_add hfε hgε).symm

/-- The principal value is subtractive on functions whose truncated integrals at `x` converge
absolutely for all small `ε > 0`. -/
theorem HasHilbertTransformAt.sub (hfL : HasHilbertTransformAt f L x)
    (hgM : HasHilbertTransformAt g M x)
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • g y) {y : ℝ | ε < |x - y|}) :
    HasHilbertTransformAt (f - g) (L - M) x := by
  rw [hasHilbertTransformAt_iff_tendsto] at hfL hgM ⊢
  refine (hfL.sub hgM).congr' ?_
  filter_upwards [hf, hg] with ε hfε hgε
  exact (hilbertTruncated_sub hfε hgε).symm

/-- The maximal truncation is subadditive on functions whose truncated integrals at `x` converge
absolutely for all `ε > 0`. -/
theorem maximalHilbertTransform_add_le
    (hf : ∀ ε > 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : ∀ ε > 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • g y) {y : ℝ | ε < |x - y|}) :
    maximalHilbertTransform (f + g) x ≤
      maximalHilbertTransform f x + maximalHilbertTransform g x := by
  refine maximalHilbertTransform_le_iff.2 fun ε hε ↦ ?_
  rw [hilbertTruncated_add (hf ε hε) (hg ε hε)]
  exact (eNorm_add_le _ _).trans (add_le_add
    (enorm_hilbertTruncated_le_maximalHilbertTransform f ε x)
    (enorm_hilbertTruncated_le_maximalHilbertTransform g ε x))

/-- If `f` and `g` agree on a punctured neighbourhood of `x`, the principal
value of `g` at `x` exists and the truncated integrals of `g` at `x` converge absolutely for all
small `ε > 0`, then the principal value of `f` at `x` exists. Nothing is assumed on `f` away from
`x`: where its truncated integrals do not converge absolutely, they are `0`. -/
theorem _root_.Filter.EventuallyEq.exists_hasHilbertTransformAt (hfg : f =ᶠ[𝓝[≠] x] g)
    (hg : ∃ L, HasHilbertTransformAt g L x)
    (hgi : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • g y) {y : ℝ | ε < |x - y|}) :
    ∃ L, HasHilbertTransformAt f L x := by
  by_cases hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}
  · obtain ⟨L, hL⟩ := hg
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hfg)
    -- `f - g` vanishes off the centre near `x`, so its truncations are constant for small `ε`.
    have hsub : HasHilbertTransformAt (f - g) (hilbertTruncated (f - g) (δ / 2) x) x := by
      refine hasHilbertTransformAt_iff_tendsto.2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ε hε
      rw [hilbertTruncated_def, hilbertTruncated_def]
      refine congrArg _ (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_lt_abs_sub ε x) (fun y hy ↦ hε.2.trans hy) fun y hy ↦ ?_).symm
      have hy' : dist y x < δ := by
        rw [dist_comm, Real.dist_eq]
        exact (not_lt.1 hy.2).trans_lt (half_lt_self hδ)
      have hyx : y ≠ x := (sub_ne_zero.mp (abs_pos.mp (hε.1.trans hy.1))).symm
      rw [Pi.sub_apply, hball hy' hyx, sub_self, smul_zero]
    refine ⟨_, sub_add_cancel f g ▸ hsub.add hL ?_ hgi⟩
    filter_upwards [hf, hgi] with ε hfε hgε
    simpa only [Pi.sub_apply, Pi.sub_def, smul_sub] using hfε.sub hgε
  · -- One divergent truncation makes all truncations at smaller `ε` divergent.
    refine ⟨0, hasHilbertTransformAt_iff_tendsto.2 (tendsto_const_nhds.congr' ?_)⟩
    obtain ⟨ε₀, hε₀, hpos⟩ :=
      ((not_eventually.1 hf).and_eventually (self_mem_nhdsWithin (a := (0 : ℝ)))).exists
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    rw [hilbertTruncated_def, integral_undef fun h ↦ hε₀ (IntegrableOn.mono_set h fun y hy ↦
      hε.2.trans hy), smul_zero]

/-! ### Continuous linear maps -/

section ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- The truncated Hilbert transform commutes with a continuous linear map, on functions whose
truncated integral at `x` converges absolutely. -/
theorem hilbertTruncated_continuousLinearMap_comp (A : E →L[ℝ] F)
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    hilbertTruncated (fun y ↦ A (f y)) ε x = A (hilbertTruncated f ε x) := by
  simp only [hilbertTruncated_def, map_smul, ← A.integral_comp_comm hf]

/-- The principal value commutes with a continuous linear map, on functions whose truncated
integrals at `x` converge absolutely for all small `ε > 0`. -/
theorem HasHilbertTransformAt.continuousLinearMap_comp (h : HasHilbertTransformAt f L x)
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (A : E →L[ℝ] F) : HasHilbertTransformAt (fun y ↦ A (f y)) (A L) x := by
  rw [hasHilbertTransformAt_iff_tendsto] at h ⊢
  refine ((A.continuous.tendsto L).comp h).congr' ?_
  filter_upwards [hf] with ε hfε
  exact (hilbertTruncated_continuousLinearMap_comp A hfε).symm

end ContinuousLinearMap

/-! ### Integrability and convergence on truncation sets -/

/-- The integrals of an integrable function over the Hilbert truncation sets tend to its
integral over the line. -/
theorem _root_.MeasureTheory.Integrable.tendsto_integral_hilbertTruncation
    (hf : Integrable f) (x : ℝ) :
    Tendsto (fun ε ↦ ∫ y in {y : ℝ | ε < |x - y|}, f y) (𝓝[>] 0) (𝓝 (∫ y, f y)) := by
  have hlim := (integrableOn_univ.mpr hf).tendsto_integral_sdiff_closedBall_nhdsGT
    (measure_singleton x)
  have hset (ε : ℝ) : univ \ Metric.closedBall x ε = {y : ℝ | ε < |x - y|} := by
    ext y
    simp [Real.dist_eq, abs_sub_comm y x]
  simp only [hset, setIntegral_univ] at hlim
  exact hlim

/-- The Hilbert kernel preserves integrability on a positive truncation set. -/
theorem _root_.MeasureTheory.IntegrableOn.inv_sub_smul_of_pos {ε : ℝ}
    (hf : IntegrableOn f {y : ℝ | ε < |x - y|}) (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} := by
  have hS : MeasurableSet {y : ℝ | ε < |x - y|} := measurableSet_lt measurable_const (by fun_prop)
  -- On the truncation set the kernel `(x - y)⁻¹` is bounded by `ε⁻¹`.
  exact hf.bdd_smul ε⁻¹ (by fun_prop : Measurable fun y : ℝ ↦ (x - y)⁻¹).aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun y (hy : ε < |x - y|) ↦ by
        rw [norm_inv, Real.norm_eq_abs]
        exact inv_anti₀ hε hy.le)

/-! ### Absolute convergence of the truncations on `Lᵖ` -/

/-- **Absolute convergence of the truncations.** For `f ∈ Lᵖ`, `1 ≤ p < ∞`, every `x` and every
`ε > 0`, the integrand `(x - y)⁻¹ f(y)` of the truncated Hilbert transform is integrable on
`{y | ε < |x - y|}`: there the kernel lies in the conjugate Lebesgue space. -/
theorem integrableOn_inv_sub_smul_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (x : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} := by
  have : p.HolderConjugate p.conjExponent := ENNReal.HolderConjugate.conjExponent hp
  have hq : 1 < p.conjExponent := (ENNReal.HolderConjugate.lt_top_iff_one_lt p _).1 hp'.lt_top
  have hconv := ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (memLp_indicator_inv_of_one_lt hε hq) hf x
  refine integrableOn_inv_sub_smul_iff.2 (hconv.integrable.congr (.of_forall fun t ↦ ?_))
  simp [indicator_apply, ite_smul]

/-- For `f ∈ Lᵖ`, `1 ≤ p < ∞`, the truncated integrals at `x` converge absolutely for all small
`ε > 0`. -/
theorem _root_.MeasureTheory.MemLp.eventually_integrableOn_inv_sub_smul {p : ℝ≥0∞}
    (hf : MemLp f p) (hp : 1 ≤ p) (hp' : p ≠ ∞) (x : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} :=
  eventually_nhdsWithin_of_forall fun _ hε ↦ integrableOn_inv_sub_smul_of_memLp hp hp' hf x hε

/-- The truncated integrals of an integrable function converge absolutely for all small `ε > 0`. -/
theorem _root_.MeasureTheory.Integrable.eventually_integrableOn_inv_sub_smul
    (hf : Integrable f) (x : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} :=
  (memLp_one_iff_integrable.2 hf).eventually_integrableOn_inv_sub_smul le_rfl ENNReal.one_ne_top x

/-! ### Folding the truncation -/

/-- Where `ε < |t|`, the centred truncated integrand plus its reflection is the odd difference of
`f` around `x`, divided by `t`. -/
private theorem indicator_inv_smul_comp_sub_add_comp_neg {t : ℝ} (ht : ε < |t|) :
    ({t : ℝ | ε < |t|}.indicator (fun t ↦ t⁻¹ • f (x - t)) t +
      {t : ℝ | ε < |t|}.indicator (fun t ↦ t⁻¹ • f (x - t)) (-t)) =
      t⁻¹ • (f (x - t) - f (x + t)) := by
  have h₂ : -t ∈ {t : ℝ | ε < |t|} := by simpa using ht
  rw [indicator_of_mem (show t ∈ {t : ℝ | ε < |t|} from ht), indicator_of_mem h₂,
    sub_neg_eq_add, inv_neg, neg_smul, smul_sub, ← sub_eq_add_neg]

/-- If the truncated integral at `x` converges absolutely, then the odd difference of `f` around
`x`, divided by `t`, is integrable on `(ε, ∞)`. -/
theorem integrableOn_Ioi_inv_smul_sub
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    IntegrableOn (fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) (Ioi ε) := by
  have hG := integrableOn_inv_sub_smul_iff.1 hf
  refine ((hG.add hG.comp_neg).integrableOn (s := Ioi ε)).congr_fun (fun t (ht : ε < t) ↦ ?_)
    measurableSet_Ioi
  rw [Pi.add_apply, indicator_inv_smul_comp_sub_add_comp_neg (ht.trans_le (le_abs_self t))]

/-- **The folded truncation.** For `0 ≤ ε`, if the truncated integral at `x` converges absolutely,
then it is the integral over `(ε, ∞)` of the odd difference of `f` around `x`, divided by `t`. -/
theorem hilbertTruncated_eq_integral_Ioi (hε : 0 ≤ ε)
    (hf : IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    hilbertTruncated f ε x = Real.pi⁻¹ • ∫ t in Ioi ε, t⁻¹ • (f (x - t) - f (x + t)) := by
  rw [hilbertTruncated_def, setIntegral_inv_sub_smul_eq_integral_indicator,
    integral_eq_setIntegral_Ioi_add_comp_neg (integrableOn_inv_sub_smul_iff.1 hf),
    setIntegral_congr_fun measurableSet_Ioi (g := (Ioi ε).indicator
      fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) fun t (ht : 0 < t) ↦ ?_,
    setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hε]
  by_cases hεt : ε < t
  · rw [indicator_of_mem (show t ∈ Ioi ε from hεt),
      indicator_inv_smul_comp_sub_add_comp_neg (by rwa [abs_of_pos ht])]
  · have h₁ : t ∉ {t : ℝ | ε < |t|} := by simpa [abs_of_pos ht] using hεt
    have h₂ : -t ∉ {t : ℝ | ε < |t|} := by simpa [abs_of_pos ht] using hεt
    rw [indicator_of_notMem h₁, indicator_of_notMem h₂,
      indicator_of_notMem (show t ∉ Ioi ε from hεt), add_zero]

/-- **The principal value as an integral of the odd difference.** If the truncated integrals at
`x` converge absolutely for all small `ε > 0` and the odd difference of `f` around `x`, divided
by `t`, is integrable on `(0, ∞)`, then the principal value exists at `x` and is
`π⁻¹ ∫_0^∞ (f(x - t) - f(x + t)) / t dt`. -/
theorem hasHilbertTransformAt_of_integrableOn_Ioi
    (hf : ∀ᶠ ε in 𝓝[>] 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|})
    (hg : IntegrableOn (fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) (Ioi 0)) :
    HasHilbertTransformAt f
      (Real.pi⁻¹ • ∫ t in Ioi 0, t⁻¹ • (f (x - t) - f (x + t))) x := by
  have hcov : AECover (volume.restrict (Ioi (0 : ℝ))) (𝓝[>] 0) fun ε ↦ Ioi ε :=
    aecover_Ioi_of_Ioi (a := id) (A := 0) (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [hasHilbertTransformAt_iff_tendsto]
  refine ((hcov.integral_tendsto_of_countably_generated hg).const_smul Real.pi⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hf] with ε (hε : 0 < ε) hfε
  rw [hilbertTruncated_eq_integral_Ioi hε.le hfε,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hε.le]

end TauCeti
