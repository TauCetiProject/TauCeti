/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Data.EReal.PosNegPart
import TauCeti.Topology.Semicontinuity.Approximation
import TauCeti.Topology.Semicontinuity.Basic

/-!
# Integrals of extended-real functions

For `f : α → EReal` and a measure `μ`, the integral `MeasureTheory.erealIntegral μ f` is the
difference `∫⁻ f⁺ - ∫⁻ f⁻` of the lower integrals of the positive and negative parts of `f`,
computed in `EReal`. No integrability is assumed: the integral is `⊥` exactly when `∫⁻ f⁻ = ∞`,
whatever `∫⁻ f⁺` is, because `x - ⊤ = ⊥` for every `x : EReal`. This is the convention for the mean
of a function with values in `[-∞, ∞)`, such as an upper semicontinuous subharmonic function, over
a sphere or a ball: the mean is `-∞` as soon as the negative part is not integrable.

The predicate `MeasureTheory.EIntegrable f μ` says that `f` is almost everywhere measurable and that
one of `∫⁻ f⁺` and `∫⁻ f⁻` is finite, so that `∫⁻ f⁺ - ∫⁻ f⁻` is not of the form `⊤ - ⊤`. The
integral of such a function may still be `⊤` or `⊥`.

On a compact pseudometrizable space with a finite measure, the integral of an upper semicontinuous
function that never takes the value `⊤` is the infimum of the integrals of its continuous real
majorants (`UpperSemicontinuous.erealIntegral_eq_iInf_integral`). This follows from the monotone
convergence theorem for decreasing sequences (`MeasureTheory.erealIntegral_iInf`), along a
decreasing sequence of continuous majorants that converges pointwise to the function
(`UpperSemicontinuous.exists_continuous_antitone_iInf_eq`).

## Main declarations

* `MeasureTheory.erealIntegral`: the integral of an extended-real function.
* `MeasureTheory.EIntegrable`: almost everywhere measurable functions with a positive or a negative
  part of finite integral.
* `MeasureTheory.erealIntegral_eq_bot_iff`: the integral is `⊥` exactly when the negative part
  has infinite lower integral.
* `MeasureTheory.erealIntegral_eq_top_iff`: the integral is `⊤` exactly when the positive part
  has infinite and the negative part finite lower integral.
* `MeasureTheory.erealIntegral_eq_bot_of_measure_eq_bot_ne_zero`: the integral is `⊥` when the
  function is `⊥` on a set of positive measure.
* `MeasureTheory.ae_ne_bot_of_erealIntegral_ne_bot`: a function whose integral is not `⊥` is
  almost everywhere not `⊥`.
* `MeasureTheory.erealIntegral_coe`: for an integrable real function it is the Bochner integral.
* `MeasureTheory.erealIntegral_coe_ennreal`: for a function with values in `ℝ≥0∞` it is the lower
  integral.
* `MeasureTheory.integrable_toReal_of_erealIntegral_ne_bot_of_ne_top`,
  `MeasureTheory.erealIntegral_eq_integral_toReal`: conversely, a function whose integral is finite
  has integrable real part, and its integral is the Bochner integral of that real part.
* `MeasureTheory.erealIntegral_const_eq_measure_univ_mul`: the integral of a constant, over an
  arbitrary measure. `MeasureTheory.erealIntegral_const` is the case of a finite measure.
* `MeasureTheory.erealIntegral_smul_measure`: the integral against a finite multiple of a measure.
* `MeasureTheory.erealIntegral_mono_ae`: the integral is monotone.
* `MeasureTheory.erealIntegral_neg`: the integral of `-f` is minus that of `f` unless both parts of
  `f` have infinite lower integral.
* `MeasureTheory.erealIntegral_neg_eq_self`: the integral over a negation-invariant measure is
  invariant under `x ↦ -x`.
* `MeasureTheory.erealIntegral_map`: the change of variables along an almost everywhere measurable
  map, for an almost everywhere measurable function.
* `MeasurableEmbedding.erealIntegral_map`: the change of variables along a measurable embedding.
* `MeasureTheory.erealIntegral_iInf`: the monotone convergence theorem for a decreasing sequence
  whose first term has a positive part of finite lower integral.
* `UpperSemicontinuous.erealIntegral_eq_iInf_integral`: on a compact space, the integral of an
  upper semicontinuous function is the infimum of the integrals of its continuous majorants.
* `UpperSemicontinuousAt.erealIntegral_lt_integral`: the integral of a function lying below an
  integrable real function is strictly smaller when the inequality is strict at a point where the
  function is upper semicontinuous and the majorant continuous.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4.

## Provenance

`MeasureTheory.EIntegrable`, its basic properties and `MeasureTheory.erealIntegral_coe_ennreal` are
adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Gaëtan Serré:
files `Statlib/ForMathlib/MeasureTheory/Integral/EReal/EIntegrable.lean` and
`Statlib/ForMathlib/MeasureTheory/Integral/EReal/EIntegral.lean` by Gaëtan Serré and Rémy Degenne,
declarations `EIntegrable`, `eintegrable_congr`, `EIntegrable.neg` and `eintegral_coe_ennreal`.
There `EIntegrable` does not include measurability.
-/

public section

open Filter Topology Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → EReal}

/-- The integral of an extended-real function `f`: the difference `∫⁻ f⁺ - ∫⁻ f⁻` of the lower
integrals of its positive and negative parts, computed in `EReal`. It is `⊥` exactly when
`∫⁻ f⁻ = ∞`, whatever `∫⁻ f⁺` is (`MeasureTheory.erealIntegral_eq_bot_iff`), and for an
integrable real function it is the Bochner integral (`MeasureTheory.erealIntegral_coe`). -/
noncomputable def erealIntegral (μ : Measure α) (f : α → EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal)

theorem erealIntegral_def (μ : Measure α) (f : α → EReal) :
    erealIntegral μ f =
      ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal) :=
  (rfl)

@[simp]
theorem erealIntegral_zero_measure (f : α → EReal) : erealIntegral 0 f = 0 := by
  simp [erealIntegral_def]

/-- The integral of an extended-real function against a finite multiple of a measure. For `c = ∞`
the equality can fail: if the positive and negative parts of `f` have lower integrals `2` and `1`,
the left side is `⊥` and the right side is `⊤`. -/
@[simp]
theorem erealIntegral_smul_measure {c : ℝ≥0∞} (hc : c ≠ ∞) (μ : Measure α) (f : α → EReal) :
    erealIntegral (c • μ) f = c * erealIntegral μ f := by
  simp only [erealIntegral_def, lintegral_smul_measure, smul_eq_mul, EReal.coe_ennreal_mul]
  exact (EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_ennreal_nonneg c)
    (EReal.coe_ennreal_eq_top_iff.not.2 hc)).symm

/-- The integral of an extended-real function is `⊥` exactly when its negative part has infinite
lower integral. -/
theorem erealIntegral_eq_bot_iff :
    erealIntegral μ f = ⊥ ↔ ∫⁻ x, (-f x).toENNReal ∂μ = ∞ := by
  rw [erealIntegral_def, sub_eq_add_neg, EReal.add_eq_bot_iff, EReal.neg_eq_bot_iff,
    EReal.coe_ennreal_eq_top_iff]
  simp

/-- The integral of an almost everywhere measurable extended-real function is `⊥` as soon as the
function equals `⊥` on a set of positive measure. -/
theorem erealIntegral_eq_bot_of_measure_eq_bot_ne_zero (hf : AEMeasurable f μ)
    (h : μ {x | f x = ⊥} ≠ 0) : erealIntegral μ f = ⊥ := by
  refine erealIntegral_eq_bot_iff.2 (lintegral_eq_top_of_measure_eq_top_ne_zero
    hf.neg.ereal_toENNReal ?_)
  simpa [EReal.toENNReal_eq_top_iff, EReal.neg_eq_top_iff] using h

/-- An almost everywhere measurable extended-real function whose integral is not `⊥` is almost
everywhere not `⊥`. -/
theorem ae_ne_bot_of_erealIntegral_ne_bot (hf : AEMeasurable f μ) (h : erealIntegral μ f ≠ ⊥) :
    ∀ᵐ x ∂μ, f x ≠ ⊥ :=
  measure_eq_zero_iff_ae_notMem.1
    (not_imp_comm.1 (erealIntegral_eq_bot_of_measure_eq_bot_ne_zero hf) h)

/-- The integral of an extended-real function is monotone, for the almost everywhere order. -/
theorem erealIntegral_mono_ae (h : f ≤ᵐ[μ] g) : erealIntegral μ f ≤ erealIntegral μ g :=
  EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono_ae (h.mono fun _ hx ↦
      EReal.toENNReal_le_toENNReal hx)))
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono_ae (h.mono fun _ hx ↦
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hx))))

/-- The integral of an extended-real function is monotone. The hypothesis is stated pointwise so
that `gcongr` can use this lemma under the binder. -/
@[gcongr]
theorem erealIntegral_mono (h : ∀ x, f x ≤ g x) :
    erealIntegral μ (fun x ↦ f x) ≤ erealIntegral μ (fun x ↦ g x) :=
  erealIntegral_mono_ae (ae_of_all _ h)

theorem erealIntegral_congr_ae (h : f =ᵐ[μ] g) : erealIntegral μ f = erealIntegral μ g :=
  (erealIntegral_mono_ae h.le).antisymm (erealIntegral_mono_ae h.symm.le)

/-- The integral of `-f` is minus the integral of `f`, provided that the positive or the negative
part of `f` has finite lower integral. The hypothesis is needed: if both parts of `f` have infinite
lower integral, then the integrals of `f` and `-f` are both `⊥`, because `⊤ - ⊤ = ⊥` in `EReal`. -/
theorem erealIntegral_neg
    (h : ∫⁻ x, (f x).toENNReal ∂μ ≠ ∞ ∨ ∫⁻ x, (-f x).toENNReal ∂μ ≠ ∞) :
    erealIntegral μ (-f) = -erealIntegral μ f := by
  rw [erealIntegral_def, erealIntegral_def, EReal.neg_coe_ennreal_sub_coe_ennreal h]
  simp

/-- The integral of an extended-real function with respect to a negation-invariant measure is
invariant under the change of variables `x ↦ -x`. -/
theorem erealIntegral_neg_eq_self [InvolutiveNeg α] [MeasurableNeg α] [μ.IsNegInvariant]
    (f : α → EReal) : erealIntegral μ (fun x ↦ f (-x)) = erealIntegral μ f := by
  rw [erealIntegral_def, erealIntegral_def, lintegral_neg_eq_self fun x ↦ (f x).toENNReal,
    lintegral_neg_eq_self fun x ↦ (-f x).toENNReal]

/-- **Change of variables.** The integral of an almost everywhere measurable extended-real function
against the image measure `μ.map φ` is the integral of its composite with `φ` against `μ`. -/
theorem erealIntegral_map {β : Type*} [MeasurableSpace β] {φ : α → β} {g : β → EReal}
    (hg : AEMeasurable g (μ.map φ)) (hφ : AEMeasurable φ μ) :
    erealIntegral (μ.map φ) g = erealIntegral μ (fun x ↦ g (φ x)) := by
  have hg_neg : AEMeasurable (fun y ↦ (-g y).toENNReal) (μ.map φ) := hg.neg.ereal_toENNReal
  rw [erealIntegral_def, erealIntegral_def, lintegral_map' hg.ereal_toENNReal hφ,
    lintegral_map' hg_neg hφ]

/-- **Change of variables along a measurable embedding.** The integral of an extended-real
function against the image measure `μ.map e` is the integral of its composite with `e` against
`μ`; no measurability of the function is needed. -/
theorem _root_.MeasurableEmbedding.erealIntegral_map {β : Type*} [MeasurableSpace β] {e : α → β}
    (he : MeasurableEmbedding e) (g : β → EReal) :
    erealIntegral (μ.map e) g = erealIntegral μ (fun x ↦ g (e x)) := by
  rw [erealIntegral_def, erealIntegral_def, he.lintegral_map, he.lintegral_map]

/-- For an integrable real function, the integral of its coercion to `EReal` is the Bochner
integral. -/
theorem erealIntegral_coe {f : α → ℝ} (hf : Integrable f μ) :
    erealIntegral μ (fun x ↦ (f x : EReal)) = ((∫ x, f x ∂μ : ℝ) : EReal) := by
  have hneg : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ∞ := hf.neg.lintegral_lt_top.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne, EReal.coe_ennreal_toReal hneg,
    erealIntegral_def]
  simp [← EReal.coe_neg]

/-- The integral of an extended-real function is `⊤` exactly when its positive part has infinite
lower integral and its negative part has finite lower integral. -/
theorem erealIntegral_eq_top_iff :
    erealIntegral μ f = ⊤ ↔ ∫⁻ x, (f x).toENNReal ∂μ = ∞ ∧ ∫⁻ x, (-f x).toENNReal ∂μ ≠ ∞ := by
  rw [erealIntegral_def, sub_eq_add_neg, EReal.add_eq_top_iff]
  simp [EReal.neg_eq_top_iff]

/-- **Integrability of the real part.** An almost everywhere measurable extended-real function
whose integral is neither `⊥` nor `⊤` has integrable real part. -/
theorem integrable_toReal_of_erealIntegral_ne_bot_of_ne_top (hf : AEMeasurable f μ)
    (hbot : erealIntegral μ f ≠ ⊥) (htop : erealIntegral μ f ≠ ⊤) :
    Integrable (fun x ↦ (f x).toReal) μ := by
  have hN : ∫⁻ x, (-f x).toENNReal ∂μ ≠ ∞ := erealIntegral_eq_bot_iff.not.1 hbot
  have hP : ∫⁻ x, (f x).toENNReal ∂μ ≠ ∞ := fun hP ↦ htop (erealIntegral_eq_top_iff.2 ⟨hP, hN⟩)
  refine ⟨hf.ereal_toReal.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
  -- `|f x|` is at most the sum of the positive and the negative part of `f x`.
  refine (lintegral_mono fun x ↦ ?_).trans_lt ((lintegral_add_left'
    hf.ereal_toENNReal _).trans_lt (ENNReal.add_lt_top.2 ⟨hP.lt_top, hN.lt_top⟩))
  dsimp only
  generalize f x = a
  induction a using EReal.rec with
  | bot | top => simp
  | coe a =>
    rcases le_total 0 a with ha | ha
    · simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ha]
    · simp [Real.eNorm_eq_ofReal_abs, abs_of_nonpos ha, ← EReal.coe_neg]

/-- The integral of an almost everywhere measurable extended-real function whose integral is
neither `⊥` nor `⊤` is the Bochner integral of its real part. -/
theorem erealIntegral_eq_integral_toReal (hf : AEMeasurable f μ) (hbot : erealIntegral μ f ≠ ⊥)
    (htop : erealIntegral μ f ≠ ⊤) :
    erealIntegral μ f = ((∫ x, (f x).toReal ∂μ : ℝ) : EReal) := by
  have hP : ∫⁻ x, (f x).toENNReal ∂μ ≠ ∞ := fun hP ↦
    htop (erealIntegral_eq_top_iff.2 ⟨hP, erealIntegral_eq_bot_iff.not.1 hbot⟩)
  have hae : f =ᵐ[μ] fun x ↦ ((f x).toReal : EReal) := by
    filter_upwards [ae_ne_bot_of_erealIntegral_ne_bot hf hbot,
      ae_lt_top' hf.ereal_toENNReal hP] with x hb ht
    refine (EReal.coe_toReal ?_ hb).symm
    intro h
    simp [h] at ht
  rw [erealIntegral_congr_ae hae,
    erealIntegral_coe (integrable_toReal_of_erealIntegral_ne_bot_of_ne_top hf hbot htop)]

/-- The integral of a constant is the total mass, which may be infinite, times the constant. -/
@[simp low]
theorem erealIntegral_const_eq_measure_univ_mul (μ : Measure α) (c : EReal) :
    erealIntegral μ (fun _ ↦ c) = (μ univ : EReal) * c := by
  rw [erealIntegral_def, lintegral_const, lintegral_const, EReal.coe_ennreal_mul,
    EReal.coe_ennreal_mul, mul_comm (μ univ : EReal)]
  rcases le_total c 0 with hc | hc
  · simp [EReal.toENNReal_of_nonpos hc, EReal.coe_toENNReal (EReal.neg_nonneg.2 hc)]
  · simp [EReal.toENNReal_of_nonpos (EReal.neg_le_zero.2 hc), EReal.coe_toENNReal hc]

/-- The integral of a constant over a finite measure is the total mass times the constant; for the
constant `⊥` it is `⊥` unless the measure vanishes. -/
@[simp]
theorem erealIntegral_const [IsFiniteMeasure μ] (c : EReal) :
    erealIntegral μ (fun _ ↦ c) = (μ.real univ : EReal) * c := by
  rw [erealIntegral_const_eq_measure_univ_mul, measureReal_def,
    EReal.coe_ennreal_toReal (measure_ne_top μ univ)]

/-- The integral of a function with values in `ℝ≥0∞` is its lower integral. -/
@[simp]
theorem erealIntegral_coe_ennreal (u : α → ℝ≥0∞) :
    erealIntegral μ (fun x ↦ (u x : EReal)) = ((∫⁻ x, u x ∂μ : ℝ≥0∞) : EReal) := by
  simp [erealIntegral_def]

/-! ### Integrable extended-real functions -/

/-- An extended-real function is `EIntegrable` if it is almost everywhere measurable and its
positive or its negative part has finite integral. Its integral `MeasureTheory.erealIntegral μ f`
may be `⊤` or `⊥`, but it is not of the indeterminate form `⊤ - ⊤`. -/
@[mk_iff eintegrable_iff]
structure EIntegrable (f : α → EReal) (μ : Measure α := by volume_tac) : Prop where
  /-- An `EIntegrable` function is almost everywhere measurable. -/
  aemeasurable : AEMeasurable f μ
  /-- One of the two parts of an `EIntegrable` function has finite integral. -/
  lintegral_ne_top_or : ∫⁻ x, (f x).toENNReal ∂μ ≠ ∞ ∨ ∫⁻ x, (-f x).toENNReal ∂μ ≠ ∞

/-- An almost everywhere measurable function whose integral is not `⊥` is `EIntegrable`. -/
theorem eintegrable_of_erealIntegral_ne_bot (hf : AEMeasurable f μ) (h : erealIntegral μ f ≠ ⊥) :
    EIntegrable f μ :=
  ⟨hf, .inr (erealIntegral_eq_bot_iff.not.1 h)⟩

/-- The integral of an almost everywhere measurable function that is not `EIntegrable` is `⊥`. -/
theorem erealIntegral_of_not_eintegrable (hf : AEMeasurable f μ) (h : ¬ EIntegrable f μ) :
    erealIntegral μ f = ⊥ :=
  not_imp_comm.1 (eintegrable_of_erealIntegral_ne_bot hf) h

theorem EIntegrable.congr (hf : EIntegrable f μ) (h : f =ᵐ[μ] g) : EIntegrable g μ := by
  refine ⟨hf.aemeasurable.congr h, ?_⟩
  rw [← lintegral_congr_ae (h.mono fun x hx ↦ congrArg EReal.toENNReal hx),
    ← lintegral_congr_ae (h.mono fun x hx ↦ congrArg (fun y ↦ (-y).toENNReal) hx)]
  exact hf.lintegral_ne_top_or

theorem eintegrable_congr (h : f =ᵐ[μ] g) : EIntegrable f μ ↔ EIntegrable g μ :=
  ⟨fun hf ↦ hf.congr h, fun hg ↦ hg.congr h.symm⟩

/-- An almost everywhere measurable function with values in `ℝ≥0∞` is `EIntegrable`, even if its
integral is `∞`. -/
theorem _root_.AEMeasurable.eintegrable_coe_ennreal {u : α → ℝ≥0∞} (hu : AEMeasurable u μ) :
    EIntegrable (fun x ↦ (u x : EReal)) μ :=
  ⟨hu.coe_ereal_ennreal, .inr (by simp)⟩

/-- An integrable real function is `EIntegrable`. -/
theorem Integrable.eintegrable_coe {f : α → ℝ} (hf : Integrable f μ) :
    EIntegrable (fun x ↦ (f x : EReal)) μ :=
  eintegrable_of_erealIntegral_ne_bot hf.aemeasurable.coe_real_ereal
    (by simp [erealIntegral_coe hf])

theorem EIntegrable.neg (hf : EIntegrable f μ) : EIntegrable (-f) μ :=
  ⟨hf.aemeasurable.neg, by simpa using hf.lintegral_ne_top_or.symm⟩

@[simp]
theorem eintegrable_neg_iff : EIntegrable (-f) μ ↔ EIntegrable f μ :=
  ⟨fun h ↦ by simpa using h.neg, .neg⟩

/-! ### Monotone convergence -/

/-- **The monotone convergence theorem for a decreasing sequence.** If almost everywhere
measurable functions `g n : α → EReal` decrease almost everywhere and the positive part of `g 0`
has finite lower integral, then the integral of their pointwise infimum is the infimum of their
integrals. -/
theorem erealIntegral_iInf {g : ℕ → α → EReal} (hg : ∀ n, AEMeasurable (g n) μ)
    (hanti : ∀ᵐ x ∂μ, Antitone fun n ↦ g n x) (h0 : ∫⁻ x, (g 0 x).toENNReal ∂μ ≠ ∞) :
    erealIntegral μ (fun x ↦ ⨅ n, g n x) = ⨅ n, erealIntegral μ (g n) := by
  -- The positive parts decrease, and the negative parts increase, to those of the infimum.
  have hpos (x : α) : (⨅ n, g n x).toENNReal = ⨅ n, (g n x).toENNReal :=
    Monotone.map_iInf_of_continuousAt EReal.continuous_toENNReal.continuousAt
      (fun _ _ h ↦ EReal.toENNReal_le_toENNReal h) EReal.toENNReal_top
  have hneg (x : α) : (-⨅ n, g n x).toENNReal = ⨆ n, (-g n x).toENNReal :=
    Antitone.map_iInf_of_continuousAt (f := fun t : EReal ↦ (-t).toENNReal)
      (EReal.continuous_toENNReal.comp continuous_neg).continuousAt
      (fun _ _ h ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 h)) (by simp)
  have hA_anti : ∀ᵐ x ∂μ, Antitone fun n ↦ (g n x).toENNReal :=
    hanti.mono fun x hx _ _ hmn ↦ EReal.toENNReal_le_toENNReal (hx hmn)
  have hB_mono : ∀ᵐ x ∂μ, Monotone fun n ↦ (-g n x).toENNReal :=
    hanti.mono fun x hx _ _ hmn ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hx hmn))
  have hA : ∫⁻ x, (⨅ n, g n x).toENNReal ∂μ = ⨅ n, ∫⁻ x, (g n x).toENNReal ∂μ := by
    simp_rw [hpos]
    exact lintegral_iInf' (fun n ↦ (hg n).ereal_toENNReal) hA_anti h0
  have hB : ∫⁻ x, (-⨅ n, g n x).toENNReal ∂μ = ⨆ n, ∫⁻ x, (-g n x).toENNReal ∂μ := by
    simp_rw [hneg]
    exact lintegral_iSup' (fun n ↦ (hg n).neg.ereal_toENNReal) hB_mono
  -- The integrals decrease; they converge since the limit of the positive parts is finite.
  have hmono : Antitone fun n ↦ erealIntegral μ (g n) :=
    fun _ _ hmn ↦ erealIntegral_mono_ae (hanti.mono fun _ hx ↦ hx hmn)
  refine tendsto_nhds_unique ?_ (tendsto_atTop_iInf hmono)
  have hAt : Tendsto (fun n ↦ ∫⁻ x, (g n x).toENNReal ∂μ) atTop
      (𝓝 (⨅ n, ∫⁻ x, (g n x).toENNReal ∂μ)) :=
    tendsto_atTop_iInf fun _ _ hmn ↦ lintegral_mono_ae (hA_anti.mono fun _ hx ↦ hx hmn)
  have hBt : Tendsto (fun n ↦ ∫⁻ x, (-g n x).toENNReal ∂μ) atTop
      (𝓝 (⨆ n, ∫⁻ x, (-g n x).toENNReal ∂μ)) :=
    tendsto_atTop_iSup fun _ _ hmn ↦ lintegral_mono_ae (hB_mono.mono fun _ hx ↦ hx hmn)
  have htop : ((⨅ n, ∫⁻ x, (g n x).toENNReal ∂μ : ℝ≥0∞) : EReal) ≠ ⊤ := by
    simpa using ne_top_of_le_ne_top h0 (iInf_le (fun n ↦ ∫⁻ x, (g n x).toENNReal ∂μ) 0)
  -- Subtraction is continuous at a pair whose first entry is finite.
  have hsub := (EReal.continuousAt_add (Or.inl htop) (Or.inl (EReal.coe_ennreal_ne_bot _))).comp
    (f := fun p : EReal × EReal ↦ (p.1, -p.2)) (x := (_, ((⨆ n, ∫⁻ x, (-g n x).toENNReal ∂μ :
      ℝ≥0∞) : EReal))) (by fun_prop)
  rw [erealIntegral_def, hA, hB]
  exact hsub.tendsto.comp (((continuous_coe_ennreal_ereal.tendsto _).comp hAt).prodMk_nhds
    ((continuous_coe_ennreal_ereal.tendsto _).comp hBt))

end MeasureTheory

open MeasureTheory

/-- On a compact pseudometrizable space with a finite measure, the integral of an upper
semicontinuous function that never takes the value `⊤` is the infimum of the integrals of the
continuous real functions lying above it. -/
theorem UpperSemicontinuous.erealIntegral_eq_iInf_integral {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {u : X → EReal}
    (hu : UpperSemicontinuous u) (htop : ∀ x, u x ≠ ⊤) :
    erealIntegral μ u = ⨅ (g : C(X, ℝ)) (_ : ∀ x, u x ≤ g x), ((∫ x, g x ∂μ : ℝ) : EReal) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hint (g : C(X, ℝ)) : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine le_antisymm (le_iInf₂ fun g hg ↦ (erealIntegral_mono hg).trans_eq
    (erealIntegral_coe (hint g))) ?_
  obtain ⟨C, hC⟩ := (hu.upperSemicontinuousOn univ).exists_forall_le_coe isCompact_univ
    fun x _ ↦ htop x
  -- Along a decreasing sequence of continuous majorants, the integrals decrease to that of `u`.
  obtain ⟨g, hanti, hle, hinf⟩ := hu.exists_continuous_antitone_iInf_eq fun x ↦ hC x (mem_univ x)
  calc ⨅ (g : C(X, ℝ)) (_ : ∀ x, u x ≤ g x), ((∫ x, g x ∂μ : ℝ) : EReal)
      ≤ ⨅ n, ((∫ x, g n x ∂μ : ℝ) : EReal) := le_iInf fun n ↦ iInf₂_le (g n) (hle n)
    _ = ⨅ n, erealIntegral μ (fun x ↦ (g n x : EReal)) := by
      simp_rw [erealIntegral_coe (hint _)]
    _ = erealIntegral μ (fun x ↦ ⨅ n, (g n x : EReal)) :=
      (erealIntegral_iInf
        (fun n ↦ (measurable_coe_real_ereal.comp (g n).continuous.measurable).aemeasurable)
        (ae_of_all _ fun x _ _ hmn ↦ EReal.coe_le_coe_iff.2 (hanti hmn x))
        (by simpa using (hint (g 0)).lintegral_lt_top.ne)).symm
    _ = erealIntegral μ u := by simp_rw [hinf]

/-- **Strict monotonicity of the integral.** For a locally finite measure positive on open sets,
let `f : X → EReal` lie almost everywhere below an integrable real function `g`. If `f x₀ < g x₀` at
a point where `f` is upper semicontinuous and `g` is continuous, then the integral of `f` is
strictly smaller than that of `g`: near `x₀`, `f` stays below `g` by a fixed margin. -/
theorem UpperSemicontinuousAt.erealIntegral_lt_integral {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {f : X → EReal} {g : X → ℝ} {x₀ : X} (hf : UpperSemicontinuousAt f x₀)
    (hg : ContinuousAt g x₀) (hgi : Integrable g μ) (hle : ∀ᵐ x ∂μ, f x ≤ g x)
    (hlt : f x₀ < g x₀) : erealIntegral μ f < ((∫ x, g x ∂μ : ℝ) : EReal) := by
  obtain ⟨c, hfc, hcg⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨δ, hδ, hcδ⟩ : ∃ δ, 0 < δ ∧ c + δ < g x₀ :=
    ⟨(g x₀ - c) / 2, by linarith [EReal.coe_lt_coe_iff.1 hcg],
      by linarith [EReal.coe_lt_coe_iff.1 hcg]⟩
  -- On an open neighbourhood `t ∩ U` of `x₀` of finite measure, `f < c` and `c + δ < g`.
  obtain ⟨t, ht, hto, hx₀t⟩ :=
    eventually_nhds_iff.1 ((hf c hfc).and (hg.eventually (lt_mem_nhds hcδ)))
  obtain ⟨U, hx₀U, hUo, hμU⟩ := μ.exists_isOpen_measure_lt_top x₀
  have hOo : IsOpen (t ∩ U) := hto.inter hUo
  have hμO : μ (t ∩ U) < ∞ := (measure_mono inter_subset_right).trans_lt hμU
  have hμO₀ : 0 < μ.real (t ∩ U) :=
    ENNReal.toReal_pos (hOo.measure_ne_zero μ ⟨x₀, hx₀t, hx₀U⟩) hμO.ne
  have hind : Integrable ((t ∩ U).indicator fun _ ↦ δ) μ :=
    (integrableOn_const hμO.ne).integrable_indicator hOo.measurableSet
  -- So `f` lies below `g` minus `δ` times the indicator of `t ∩ U`.
  calc erealIntegral μ f
      ≤ erealIntegral μ (fun x ↦ ((g x - (t ∩ U).indicator (fun _ ↦ δ) x : ℝ) : EReal)) := by
        refine erealIntegral_mono_ae (hle.mono fun x hx ↦ ?_)
        dsimp only
        by_cases hxO : x ∈ t ∩ U
        · rw [indicator_of_mem hxO]
          exact (ht x hxO.1).1.le.trans (EReal.coe_le_coe_iff.2 (by linarith [(ht x hxO.1).2]))
        · rwa [indicator_of_notMem hxO, sub_zero]
    _ = ((∫ x, g x ∂μ - μ.real (t ∩ U) * δ : ℝ) : EReal) := by
        rw [erealIntegral_coe (f := fun x ↦ g x - (t ∩ U).indicator (fun _ ↦ δ) x)
          (hgi.sub hind), integral_sub hgi hind, integral_indicator_const _ hOo.measurableSet,
          smul_eq_mul]
    _ < ((∫ x, g x ∂μ : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 (sub_lt_self _ (mul_pos hμO₀ hδ))
