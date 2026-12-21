/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Atomic Hardy spaces: `(1, q)`-atoms and the atomic norm

This file defines `(1, q)`-atoms and the atomic Hardy norm `‖f‖_{H¹_q}` of Coifman and Weiss (1977)
on a pseudometric measure space `(X, d, μ)` (with `[OpensMeasurableSpace X]` for the `L¹` and
exponent-monotonicity bounds) for functions valued in a real normed space `E` (with
`[CompleteSpace E]` for `L¹`-series convergence and mean-zero cancellation).

For an exponent `1 ≤ q ≤ ∞`, a **`(1, q)`-atom** (`TauCeti.IsHardyAtom a q μ`) is either:

* a *ball atom*: an a.e. strongly measurable function `a` vanishing almost everywhere outside some
  open ball `B = ball x r` (`r > 0`) of finite measure, with `eLpNorm a q μ ≤ μ(B)^(1/q - 1)` and
  `∫ a ∂μ = 0` (where `1/∞ - 1 = -1` in `ℝ≥0∞`, giving `eLpNorm a ∞ μ ≤ μ(B)⁻¹`); or
* a *constant atom* (present only when `μ(univ) < ∞`): a function equal almost everywhere to a
  constant `c` with `‖c‖ₑ * μ(univ) ≤ 1`.

An **atomic `(1, q)`-decomposition** (`TauCeti.AtomicDecomp f q μ`) represents `f` as an almost
everywhere convergent series `∑' n, (coeff n : ℝ) • atom n x` with summable nonnegative weights
`coeff : ℕ → ℝ≥0` whose active terms are `(1, q)`-atoms. The **atomic norm**
`TauCeti.eAtomicNorm f q μ` is the infimum of `∑' n, (coeff n : ℝ≥0∞)` over all such
decompositions, or `∞` if none exists.

## Main declarations

* `TauCeti.IsHardyAtom`: `(1, q)`-atoms (ball atoms and, when `μ(univ) < ∞`, constant atoms).
* `TauCeti.IsHardyAtom.mono_exponent`: for `q₂ ≤ q₁`, every `(1, q₁)`-atom is a `(1, q₂)`-atom.
* `TauCeti.IsHardyAtom.eLpNorm_one_le_one`: every `(1, q)`-atom (`1 ≤ q`) satisfies `‖a‖₁ ≤ 1`.
* `TauCeti.AtomicDecomp`: a countable atomic `(1, q)`-decomposition of a function.
* `TauCeti.eAtomicNorm`: the extended-valued atomic norm `‖f‖_{H¹_q} ∈ [0, ∞]`.
* `TauCeti.eLpNorm_one_le_eAtomicNorm`: `‖f‖₁ ≤ ‖f‖_{H¹_q}` for `1 ≤ q`.
* `TauCeti.eAtomicNorm_mono_exponent`: `‖f‖_{H¹_{q₂}} ≤ ‖f‖_{H¹_{q₁}}` for `q₂ ≤ q₁`.
* `TauCeti.eAtomicNorm_le_of_support_ball`: every `f ∈ L^q(μ)` vanishing a.e. outside a
  finite-measure ball `B` with `∫ f ∂μ = 0` satisfies `‖f‖_{H¹_q} ≤ μ(B)^(1 - 1/q) * ‖f‖_q`.
* `TauCeti.integral_eq_zero_of_eAtomicNorm_ne_top`: if `μ(univ) = ∞`, every function with finite
  atomic norm has `∫ f ∂μ = 0`.
* `TauCeti.MemAtomicHardy`: membership in the atomic Hardy space `H¹_q(X)`.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

noncomputable section

open Metric Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

section Atom

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {q : ℝ≥0∞} {a b : X → E}

/-- A **`(1, q)`-atom** with respect to a measure `μ` on a pseudometric space `X`.

Either `a` is supported a.e. on an open ball `B = ball x r` (`r > 0`, `μ B < ∞`) with
`eLpNorm a q μ ≤ (μ B) ^ (1 / q.toReal - 1)` and `∫ y, a y ∂μ = 0`, or `μ univ < ∞` and `a` is
a.e. equal to a constant `c` with `‖c‖ₑ * μ univ ≤ 1`. When `q = ∞`, `1 / q.toReal - 1 = -1`, so
the size bound reads `eLpNorm a ∞ μ ≤ (μ B)⁻¹`. -/
inductive IsHardyAtom (a : X → E) (q : ℝ≥0∞) (μ : Measure X) : Prop
  | of_ball {x : X} {r : ℝ} (hr : 0 < r) (hμ : μ (ball x r) < ∞)
      (hmeas : AEStronglyMeasurable a μ)
      (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → a y = 0)
      (hnorm : eLpNorm a q μ ≤ μ (ball x r) ^ (1 / q.toReal - 1))
      (hmean : ∫ y, a y ∂μ = 0) : IsHardyAtom a q μ
  | of_const {c : E} (hμ : μ univ < ∞) (hae : a =ᵐ[μ] fun _ ↦ c)
      (hnorm : ‖c‖ₑ * μ univ ≤ 1) : IsHardyAtom a q μ

/-- Every `(1, q)`-atom is a.e. strongly measurable. -/
theorem IsHardyAtom.aestronglyMeasurable (ha : IsHardyAtom a q μ) :
    AEStronglyMeasurable a μ := by
  rcases ha with ⟨_, _, hmeas, _, _, _⟩ | ⟨_, hae, _⟩
  · exact hmeas
  · exact aestronglyMeasurable_const.congr hae.symm

/-- Being a `(1, q)`-atom is invariant under almost everywhere equality. -/
theorem IsHardyAtom.congr_ae (ha : IsHardyAtom a q μ) (hab : a =ᵐ[μ] b) :
    IsHardyAtom b q μ := by
  rcases ha with ⟨hr, hμ, hmeas, hsupp, hnorm, hmean⟩ | ⟨hμ, hae, hnorm⟩
  · refine IsHardyAtom.of_ball hr hμ (hmeas.congr hab) ?_ ?_ ?_
    · filter_upwards [hsupp, hab] with y hy heq hmem using heq ▸ hy hmem
    · rwa [← eLpNorm_congr_ae hab]
    · rwa [← integral_congr_ae hab]
  · exact IsHardyAtom.of_const hμ (hab.symm.trans hae) hnorm

/-- The negation of a `(1, q)`-atom is a `(1, q)`-atom. -/
theorem IsHardyAtom.neg (ha : IsHardyAtom a q μ) : IsHardyAtom (-a) q μ := by
  rcases ha with ⟨hr, hμ, hmeas, hsupp, hnorm, hmean⟩ | @⟨c₀, hμ, hae, hnorm⟩
  · refine IsHardyAtom.of_ball hr hμ hmeas.neg ?_ ?_ ?_
    · filter_upwards [hsupp] with y hy hmem using by simp [hy hmem]
    · simpa [eLpNorm_neg] using hnorm
    · simpa [integral_neg] using hmean
  · refine IsHardyAtom.of_const (c := -c₀) hμ (hae.mono fun y hy ↦ by simp [hy]) ?_
    simpa using hnorm

/-- Scaling a `(1, q)`-atom by a scalar of norm at most `1` yields a `(1, q)`-atom. -/
theorem IsHardyAtom.smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {c : 𝕜} (hc : ‖c‖ ≤ 1) (ha : IsHardyAtom a q μ) :
    IsHardyAtom (c • a) q μ := by
  rcases ha with @⟨x, r, hr, hμ, hmeas, hsupp, hnorm, hmean⟩ | @⟨c₀, hμ, hae, hnorm⟩
  · refine IsHardyAtom.of_ball hr hμ (hmeas.const_smul c) ?_ ?_ ?_
    · filter_upwards [hsupp] with y hy hmem using by simp [hy hmem]
    · rw [eLpNorm_const_smul]
      calc ‖c‖ₑ * eLpNorm a q μ
          ≤ 1 * eLpNorm a q μ := by
            gcongr
            simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_one_iff.2 hc
        _ = eLpNorm a q μ := one_mul _
        _ ≤ μ (ball x r) ^ (1 / q.toReal - 1) := hnorm
    · simp only [Pi.smul_apply, integral_smul, hmean, smul_zero]
  · refine IsHardyAtom.of_const (c := c • c₀) hμ (hae.mono fun y hy ↦ by simp [hy]) ?_
    calc ‖c • c₀‖ₑ * μ univ = ‖c‖ₑ * (‖c₀‖ₑ * μ univ) := by rw [eNorm_smul, mul_assoc]
      _ ≤ 1 * 1 := by
        gcongr
        simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_one_iff.2 hc
      _ = 1 := one_mul _

/-- Exponent monotonicity for atoms: for `q₂ ≤ q₁`, every `(1, q₁)`-atom is a
`(1, q₂)`-atom. -/
theorem IsHardyAtom.mono_exponent [OpensMeasurableSpace X] {q₁ q₂ : ℝ≥0∞}
    (hq : q₂ ≤ q₁) (ha : IsHardyAtom a q₁ μ) : IsHardyAtom a q₂ μ := by
  rcases ha with @⟨x, r, hr, hμ, hmeas, hsupp, hnorm, hmean⟩ | @⟨c₀, hμ, hae, hnorm⟩
  · refine IsHardyAtom.of_ball hr hμ hmeas hsupp ?_ hmean
    by_cases hμ0 : μ (ball x r) = 0
    · have ha0 : a =ᵐ[μ] 0 := by
        have hball : ∀ᵐ y ∂μ, y ∉ ball x r := by
          rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hμ0
        filter_upwards [hsupp, hball] with y hy hmem using hy hmem
      rw [eLpNorm_congr_ae ha0, eLpNorm_zero]
      exact bot_le
    · have hind : (ball x r).indicator a =ᵐ[μ] a := by
        filter_upwards [hsupp] with y hy
        by_cases hys : y ∈ ball x r
        · simp [hys]
        · simp [hys, hy hys]
      have h1 : eLpNorm a q₂ μ = eLpNorm a q₂ (μ.restrict (ball x r)) := by
        rw [← eLpNorm_congr_ae hind,
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
      have h2 : eLpNorm a q₁ (μ.restrict (ball x r)) = eLpNorm a q₁ μ := by
        rw [← eLpNorm_congr_ae hind,
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
      calc eLpNorm a q₂ μ
          = eLpNorm a q₂ (μ.restrict (ball x r)) := h1
        _ ≤ eLpNorm a q₁ (μ.restrict (ball x r)) *
              (μ.restrict (ball x r) univ) ^ (1 / q₂.toReal - 1 / q₁.toReal) :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hmeas.restrict
        _ = eLpNorm a q₁ μ * μ (ball x r) ^ (1 / q₂.toReal - 1 / q₁.toReal) := by
            rw [h2, Measure.restrict_apply_univ]
        _ ≤ μ (ball x r) ^ (1 / q₁.toReal - 1) *
              μ (ball x r) ^ (1 / q₂.toReal - 1 / q₁.toReal) := by gcongr
        _ = μ (ball x r) ^ ((1 / q₁.toReal - 1) + (1 / q₂.toReal - 1 / q₁.toReal)) :=
            (ENNReal.rpow_add _ _ hμ0 hμ.ne).symm
        _ = μ (ball x r) ^ (1 / q₂.toReal - 1) := by ring_nf
  · exact IsHardyAtom.of_const hμ hae hnorm

/-- Every `(1, q)`-atom (`1 ≤ q`) has `L¹` seminorm at most `1`. -/
theorem IsHardyAtom.eLpNorm_one_le_one [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (ha : IsHardyAtom a q μ) : eLpNorm a 1 μ ≤ 1 := by
  have ha1 : IsHardyAtom a 1 μ := ha.mono_exponent hq
  rcases ha1 with ⟨_, _, _, _, hnorm, _⟩ | @⟨c₀, _, hae, hnorm⟩
  · simpa using hnorm
  · rw [eLpNorm_congr_ae hae, eLpNorm_const' (c := c₀) one_ne_zero ENNReal.one_ne_top]
    simpa using hnorm

/-- Every `(1, q)`-atom (`1 ≤ q`) belongs to `L¹(μ)`. -/
theorem IsHardyAtom.memLp_one [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (ha : IsHardyAtom a q μ) : MemLp a 1 μ :=
  (memLp_iff_eLpNorm_of_pos zero_lt_one).2
    ((ha.eLpNorm_one_le_one hq).trans_lt ENNReal.one_lt_top)

/-- Every `(1, q)`-atom (`1 ≤ q`) is integrable. -/
theorem IsHardyAtom.integrable [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (ha : IsHardyAtom a q μ) : Integrable a μ :=
  memLp_one_iff_integrable.1 (ha.memLp_one hq)

/-- Every `(1, q)`-atom (`0 < q`) belongs to `L^q(μ)`. -/
theorem IsHardyAtom.memLp (hq : 0 < q) (ha : IsHardyAtom a q μ) : MemLp a q μ := by
  rw [memLp_iff_eLpNorm_of_pos hq]
  rcases ha with @⟨x, r, _, hμ, _, hsupp, hnorm, _⟩ | @⟨c₀, hμ, hae, _⟩
  · by_cases hμ0 : μ (ball x r) = 0
    · have ha0 : a =ᵐ[μ] 0 := by
        have hball : ∀ᵐ y ∂μ, y ∉ ball x r := by
          rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hμ0
        filter_upwards [hsupp, hball] with y hy hmem using hy hmem
      rw [eLpNorm_congr_ae ha0, eLpNorm_zero]
      exact ENNReal.zero_lt_top
    · exact hnorm.trans_lt (lt_top_iff_ne_top.2 (by simp [ENNReal.rpow_eq_top_iff, hμ0, hμ.ne]))
  · rw [eLpNorm_congr_ae hae]
    have : IsFiniteMeasure μ := ⟨hμ⟩
    exact (memLp_iff_eLpNorm_of_pos hq).1 (memLp_const c₀)

/-- When `μ(univ) = ∞`, every `(1, q)`-atom is a ball atom and therefore has mean zero. -/
theorem IsHardyAtom.integral_eq_zero_of_measure_univ_eq_top
    (hμ : μ univ = ∞) (ha : IsHardyAtom a q μ) : ∫ y, a y ∂μ = 0 := by
  rcases ha with ⟨_, _, _, _, _, hmean⟩ | ⟨hfin, _, _⟩
  · exact hmean
  · exact absurd hμ hfin.ne

/-- Normalizing a mean-zero `L^q` function supported a.e. on a finite-measure ball `B` produces a
`(1, q)`-atom. -/
theorem IsHardyAtom.of_memLp_ball {x : X} {r : ℝ} (hr : 0 < r) (hμ : μ (ball x r) < ∞)
    (hf : MemLp a q μ) (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → a y = 0)
    (hmean : ∫ y, a y ∂μ = 0) {c : ℝ} (hc : 0 < c)
    (hbound : eLpNorm a q μ ≤ ENNReal.ofReal c * μ (ball x r) ^ (1 / q.toReal - 1)) :
    IsHardyAtom (c⁻¹ • a) q μ := by
  refine IsHardyAtom.of_ball hr hμ (hf.aestronglyMeasurable.const_smul c⁻¹) ?_ ?_ ?_
  · filter_upwards [hsupp] with y hy hmem using by simp [hy hmem]
  · rw [eLpNorm_const_smul]
    have hc_enorm : ‖c⁻¹‖ₑ = (ENNReal.ofReal c)⁻¹ := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hc), ENNReal.ofReal_inv_of_pos hc]
    rw [hc_enorm]
    calc (ENNReal.ofReal c)⁻¹ * eLpNorm a q μ
        ≤ (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * μ (ball x r) ^ (1 / q.toReal - 1)) := by
          gcongr
      _ = ((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c) * μ (ball x r) ^ (1 / q.toReal - 1) := by
          rw [mul_assoc]
      _ = μ (ball x r) ^ (1 / q.toReal - 1) := by
          rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top, one_mul]
  · simp only [Pi.smul_apply, integral_smul, hmean, smul_zero]

end Atom

section AtomicDecomp

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {q : ℝ≥0∞} {f g : X → E}

/-- An atomic `(1, q)`-decomposition of `f` with respect to `μ`: a summable sequence of
nonnegative weights `coeff : ℕ → ℝ≥0` and functions `atom : ℕ → X → E` such that every active
term (`coeff n ≠ 0`) is a `(1, q)`-atom and `∑' n, (coeff n : ℝ) • atom n x = f x` for almost
every `x`. -/
structure AtomicDecomp (f : X → E) (q : ℝ≥0∞) (μ : Measure X) where
  /-- The nonnegative coefficient of the `n`-th atom. -/
  coeff : ℕ → ℝ≥0
  /-- The `n`-th atom of the decomposition. -/
  atom : ℕ → X → E
  /-- Every atom with a nonzero coefficient is a `(1, q)`-atom. -/
  isAtom : ∀ n, coeff n ≠ 0 → IsHardyAtom (atom n) q μ
  /-- The coefficients are summable. -/
  summable_coeff : Summable coeff
  /-- The weighted series of atoms sums to `f x` for almost every `x`. -/
  ae_hasSum : ∀ᵐ x ∂μ, HasSum (fun n ↦ (coeff n : ℝ) • atom n x) (f x)

namespace AtomicDecomp

/-- The zero decomposition of the zero function. -/
def zero (q : ℝ≥0∞) (μ : Measure X) : AtomicDecomp (0 : X → E) q μ where
  coeff := 0
  atom := 0
  isAtom _ h := absurd rfl h
  summable_coeff := summable_zero
  ae_hasSum := ae_of_all _ fun _ ↦ by simp

/-- A single `(1, q)`-atom scaled by `c : ℝ≥0` gives an atomic decomposition of
`(c : ℝ) • a`. -/
def single {a : X → E} (ha : IsHardyAtom a q μ) (c : ℝ≥0) :
    AtomicDecomp ((c : ℝ) • a) q μ where
  coeff n := if n = 0 then c else 0
  atom _ := a
  isAtom _ _ := ha
  summable_coeff := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    simp only [Finset.mem_singleton] at hn; simp [hn]
  ae_hasSum := ae_of_all _ fun x ↦ by
    have h := hasSum_ite_eq (0 : ℕ) ((c : ℝ) • a x)
    refine h.congr_fun fun n ↦ ?_
    split_ifs <;> simp

/-- Transport an atomic decomposition along almost everywhere equality. -/
def congrAE (d : AtomicDecomp f q μ) (hfg : f =ᵐ[μ] g) : AtomicDecomp g q μ where
  coeff := d.coeff
  atom := d.atom
  isAtom := d.isAtom
  summable_coeff := d.summable_coeff
  ae_hasSum := by
    filter_upwards [d.ae_hasSum, hfg] with x hx heq using heq ▸ hx

/-- Negating every atom negates the represented function with the same weights. -/
def neg (d : AtomicDecomp f q μ) : AtomicDecomp (-f) q μ where
  coeff := d.coeff
  atom n := -d.atom n
  isAtom n hn := (d.isAtom n hn).neg
  summable_coeff := d.summable_coeff
  ae_hasSum := by
    filter_upwards [d.ae_hasSum] with x hx
    simpa [smul_neg] using hx.neg

/-- Scaling an atomic decomposition by any scalar `c : 𝕜`. -/
def smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (d : AtomicDecomp f q μ) : AtomicDecomp (c • f) q μ := by
  classical
  exact if hc : c = 0 then
    (zero q μ).congrAE (by simp [hc])
  else
    { coeff n := ‖c‖₊ * d.coeff n
      atom n := (‖c‖⁻¹ : ℝ) • (c • d.atom n)
      isAtom n hn := by
        have hdn : d.coeff n ≠ 0 := right_ne_zero_of_mul hn
        have ha := d.isAtom n hdn
        have h1 : ‖(‖c‖⁻¹ : ℝ)‖ₑ * ‖c‖ₑ = 1 := by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hc)),
            ENNReal.ofReal_inv_of_pos (norm_pos_iff.2 hc), eNorm_eq_nnNorm,
            ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (norm_pos_iff.2 hc)).ne'
              ENNReal.ofReal_ne_top]
        rcases ha with @⟨x, r, hr, hμ, hmeas, hsupp, hnorm, hmean⟩ | @⟨c₀, hμ, hae, hnorm⟩
        · refine IsHardyAtom.of_ball hr hμ ((hmeas.const_smul c).const_smul ‖c‖⁻¹) ?_ ?_ ?_
          · filter_upwards [hsupp] with y hy hmem using by simp [hy hmem]
          · rw [eLpNorm_const_smul, eLpNorm_const_smul, ← mul_assoc, h1, one_mul]
            exact hnorm
          · simp only [Pi.smul_apply, integral_smul, hmean, smul_zero]
        · refine IsHardyAtom.of_const (c := (‖c‖⁻¹ : ℝ) • (c • c₀)) hμ
            (hae.mono fun y hy ↦ by simp [hy]) ?_
          rw [eNorm_smul, eNorm_smul, ← mul_assoc, h1, one_mul]
          exact hnorm
      summable_coeff := d.summable_coeff.mul_left ‖c‖₊
      ae_hasSum := by
        filter_upwards [d.ae_hasSum] with x hx
        have h := hx.const_smul c
        refine h.congr_fun fun n ↦ ?_
        simp only [NNReal.coe_mul, coe_nnNorm, Pi.smul_apply]
        rw [smul_smul, mul_assoc, mul_comm (d.coeff n : ℝ) ‖c‖⁻¹, ← mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_mul, smul_comm] }

/-- Interleaving two atomic decompositions yields a decomposition of `f + g`. -/
def add (d₁ : AtomicDecomp f q μ) (d₂ : AtomicDecomp g q μ) :
    AtomicDecomp (f + g) q μ where
  coeff n := if Even n then d₁.coeff (n / 2) else d₂.coeff (n / 2)
  atom n := if Even n then d₁.atom (n / 2) else d₂.atom (n / 2)
  isAtom n hn := by
    split_ifs at hn ⊢ with h
    · exact d₁.isAtom _ hn
    · exact d₂.isAtom _ hn
  summable_coeff := by
    let u : ℕ → ℝ≥0 := fun n ↦ if Even n then d₁.coeff (n / 2) else d₂.coeff (n / 2)
    have heven : HasSum (fun k ↦ u (2 * k)) (∑' k, d₁.coeff k) := by
      refine d₁.summable_coeff.hasSum.congr_fun fun k ↦ ?_
      simp [u]
    have hodd : HasSum (fun k ↦ u (2 * k + 1)) (∑' k, d₂.coeff k) := by
      refine d₂.summable_coeff.hasSum.congr_fun fun k ↦ ?_
      have ho : ¬ Even (2 * k + 1) := by simp
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [u, ho, hdiv]
    exact (heven.even_add_odd hodd).summable
  ae_hasSum := by
    filter_upwards [d₁.ae_hasSum, d₂.ae_hasSum] with x hx₁ hx₂
    let u : ℕ → E := fun n ↦
      ((if Even n then d₁.coeff (n / 2) else d₂.coeff (n / 2) : ℝ≥0) : ℝ) •
      (if Even n then d₁.atom (n / 2) else d₂.atom (n / 2)) x
    have heven : HasSum (fun k ↦ u (2 * k)) (f x) := by
      refine hx₁.congr_fun fun k ↦ ?_
      simp [u]
    have hodd : HasSum (fun k ↦ u (2 * k + 1)) (g x) := by
      refine hx₂.congr_fun fun k ↦ ?_
      have ho : ¬ Even (2 * k + 1) := by simp
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [u, ho, hdiv]
    exact heven.even_add_odd hodd

/-- Exponent monotonicity for atomic decompositions. -/
def monoExponent [OpensMeasurableSpace X] {q₁ q₂ : ℝ≥0∞} (hq : q₂ ≤ q₁)
    (d : AtomicDecomp f q₁ μ) : AtomicDecomp f q₂ μ where
  coeff := d.coeff
  atom := d.atom
  isAtom n hn := (d.isAtom n hn).mono_exponent hq
  summable_coeff := d.summable_coeff
  ae_hasSum := d.ae_hasSum

/-- Each term `(d.coeff n : ℝ) • d.atom n` has `L¹` seminorm at most `d.coeff n`. -/
theorem eLpNorm_term_le [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (d : AtomicDecomp f q μ) (n : ℕ) :
    eLpNorm (fun x ↦ (d.coeff n : ℝ) • d.atom n x) 1 μ ≤ (d.coeff n : ℝ≥0∞) := by
  by_cases hn : d.coeff n = 0
  · simp [hn]
  · have hsmul : (fun x ↦ (d.coeff n : ℝ) • d.atom n x) = (d.coeff n : ℝ) • d.atom n := rfl
    rw [hsmul, eLpNorm_const_smul]
    have hc : ‖(d.coeff n : ℝ)‖ₑ = (d.coeff n : ℝ≥0∞) := by
      rw [Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [hc]
    calc (d.coeff n : ℝ≥0∞) * eLpNorm (d.atom n) 1 μ
        ≤ (d.coeff n : ℝ≥0∞) * 1 := by gcongr; exact (d.isAtom n hn).eLpNorm_one_le_one hq
      _ = (d.coeff n : ℝ≥0∞) := mul_one _

theorem integrable_term [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (d : AtomicDecomp f q μ) (n : ℕ) :
    Integrable (fun x ↦ (d.coeff n : ℝ) • d.atom n x) μ := by
  by_cases hn : d.coeff n = 0
  · simp [hn]
  · exact ((d.isAtom n hn).integrable hq).smul (d.coeff n : ℝ)

/-- A function with an atomic decomposition is a.e. strongly measurable. -/
theorem aestronglyMeasurable [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (d : AtomicDecomp f q μ) : AEStronglyMeasurable f μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N x ↦ ∑ n ∈ Finset.range N, (d.coeff n : ℝ) • d.atom n x)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
      (d.integrable_term hq n).aestronglyMeasurable) ?_
  filter_upwards [d.ae_hasSum] with x hx using hx.tendsto_sum_nat

omit [NormedSpace ℝ E] in
private theorem eNorm_le_tsum_of_hasSum {u : ℕ → E} {v : E} (h : HasSum u v) :
    ‖v‖ₑ ≤ ∑' n, ‖u n‖ₑ := by
  have htend : Tendsto (fun N ↦ ‖∑ n ∈ Finset.range N, u n‖ₑ) atTop (𝓝 ‖v‖ₑ) :=
    (continuous_eNorm.tendsto v).comp h.tendsto_sum_nat
  refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  exact (eNorm_sum_le (Finset.range N) u).trans (sum_le_tsum (Finset.range N))

/-- Every function with an atomic decomposition satisfies `‖f‖₁ ≤ ∑' n, d.coeff n`. -/
theorem eLpNorm_one_le [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (d : AtomicDecomp f q μ) :
    eLpNorm f 1 μ ≤ ∑' n, (d.coeff n : ℝ≥0∞) := by
  have hterm : ∀ n, eLpNorm (fun x ↦ (d.coeff n : ℝ) • d.atom n x) 1 μ ≤ (d.coeff n : ℝ≥0∞) :=
    d.eLpNorm_term_le hq
  have hnorm_le : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ∑' n, ‖(d.coeff n : ℝ) • d.atom n x‖ₑ := by
    filter_upwards [d.ae_hasSum] with x hx
    exact eNorm_le_tsum_of_hasSum hx
  calc eLpNorm f 1 μ
      = ∫⁻ x, ‖f x‖ₑ ∂μ := eLpNorm_one_eq_lintegral_eNorm (d.aestronglyMeasurable hq)
    _ ≤ ∫⁻ x, ∑' n, ‖(d.coeff n : ℝ) • d.atom n x‖ₑ ∂μ := lintegral_mono_ae hnorm_le
    _ = ∑' n, ∫⁻ x, ‖(d.coeff n : ℝ) • d.atom n x‖ₑ ∂μ :=
        lintegral_tsum fun n ↦ (d.integrable_term hq n).aestronglyMeasurable.eNorm
    _ = ∑' n, eLpNorm (fun x ↦ (d.coeff n : ℝ) • d.atom n x) 1 μ := by
        congr 1; ext n
        exact (eLpNorm_one_eq_lintegral_eNorm (d.integrable_term hq n).aestronglyMeasurable).symm
    _ ≤ ∑' n, (d.coeff n : ℝ≥0∞) := tsum_le_tsum hterm

theorem memLp_one [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (d : AtomicDecomp f q μ) : MemLp f 1 μ := by
  rw [memLp_iff_eLpNorm_of_pos zero_lt_one]
  refine (d.eLpNorm_one_le hq).trans_lt ?_
  rw [← ENNReal.coe_tsum d.summable_coeff]
  exact ENNReal.coe_lt_top

theorem integrable [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (d : AtomicDecomp f q μ) : Integrable f μ :=
  memLp_one_iff_integrable.1 (d.memLp_one hq)

/-- The atomic series converges absolutely in `L¹(μ; E)` to `f.toL1`. -/
theorem hasSum_toL1 [OpensMeasurableSpace X] [CompleteSpace E] (hq : 1 ≤ q)
    (d : AtomicDecomp f q μ) :
    HasSum (fun n ↦ (d.integrable_term hq n).toL1 _) ((d.integrable hq).toL1 f) := by
  have hle : ∀ n, ‖(d.integrable_term hq n).toL1 _‖ₑ ≤ (d.coeff n : ℝ≥0∞) := fun n ↦ by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (d.integrable_term hq n).coeFn_toL1]
    exact d.eLpNorm_term_le hq n
  have htsum_ne_top : ∑' n, ‖(d.integrable_term hq n).toL1 _‖ₑ ≠ ∞ := by
    refine ((tsum_le_tsum hle).trans_lt ?_).ne
    rw [← ENNReal.coe_tsum d.summable_coeff]
    exact ENNReal.coe_lt_top
  have hsumm : Summable (fun n ↦ (d.integrable_term hq n).toL1 _) :=
    Summable.of_eNorm htsum_ne_top
  have hae : ∀ᵐ x ∂μ, HasSum (fun n ↦ ((d.integrable_term hq n).toL1 _) x)
      (⇑(∑' n, (d.integrable_term hq n).toL1 _) x) :=
    Lp.hasSum_coeFn_tsum htsum_ne_top
  have hterms : ∀ n, ((d.integrable_term hq n).toL1 _) =ᵐ[μ]
      fun x ↦ (d.coeff n : ℝ) • d.atom n x := fun n ↦ (d.integrable_term hq n).coeFn_toL1
  have hv_eq : ∑' n, (d.integrable_term hq n).toL1 _ = (d.integrable hq).toL1 f := by
    ext1
    filter_upwards [hae, d.ae_hasSum, ae_all_iff.2 hterms, (d.integrable hq).coeFn_toL1]
      with x hx₁ hx₂ hteq hfeq
    have hx₁' : HasSum (fun n ↦ (d.coeff n : ℝ) • d.atom n x)
        (⇑(∑' n, (d.integrable_term hq n).toL1 _) x) :=
      hx₁.congr_fun fun n ↦ (hteq n).symm
    exact (hx₁'.unique hx₂).trans hfeq.symm
  rw [← hv_eq]
  exact hsumm.hasSum

/-- If `μ(univ) = ∞`, the integral of a function with an atomic decomposition is `0`. -/
theorem integral_eq_zero_of_measure_univ_eq_top [OpensMeasurableSpace X] [CompleteSpace E]
    (hq : 1 ≤ q) (hμ : μ univ = ∞) (d : AtomicDecomp f q μ) : ∫ x, f x ∂μ = 0 := by
  have hL1 := (d.hasSum_toL1 hq).tendsto_sum_nat
  have htend : Tendsto (fun N ↦ L1.integral (∑ n ∈ Finset.range N, (d.integrable_term hq n).toL1 _))
      atTop (𝓝 (L1.integral ((d.integrable hq).toL1 f))) :=
    (L1.continuous_integral.tendsto _).comp hL1
  have hterm0 : ∀ n, L1.integral ((d.integrable_term hq n).toL1 _) = 0 := by
    intro n
    rw [L1.integral_eq_integral, integral_congr_ae (d.integrable_term hq n).coeFn_toL1]
    by_cases hn : d.coeff n = 0
    · simp [hn]
    · rw [integral_smul, (d.isAtom n hn).integral_eq_zero_of_measure_univ_eq_top hμ, smul_zero]
  have hzero : ∀ N, L1.integral (∑ n ∈ Finset.range N, (d.integrable_term hq n).toL1 _) = 0 := by
    intro N
    induction N with
    | zero => simp [L1.integral_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, L1.integral_add, ih, hterm0, add_zero]
  have h0 : L1.integral ((d.integrable hq).toL1 f) = 0 :=
    tendsto_nhds_unique htend (by simp [hzero])
  have hfeq : L1.integral ((d.integrable hq).toL1 f) = ∫ x, f x ∂μ :=
    (L1.integral_eq_integral _).trans (integral_congr_ae (d.integrable hq).coeFn_toL1)
  exact hfeq.symm.trans h0

end AtomicDecomp

end AtomicDecomp

section AtomicNorm

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {q : ℝ≥0∞} {f g : X → E}

/-- The extended-valued **atomic Hardy norm** `‖f‖_{H¹_q} ∈ [0, ∞]`: the infimum of
`∑' n, (d.coeff n : ℝ≥0∞)` over all atomic `(1, q)`-decompositions `d` of `f`, or `∞` if none
exists. -/
def eAtomicNorm (f : X → E) (q : ℝ≥0∞) (μ : Measure X) : ℝ≥0∞ :=
  ⨅ d : AtomicDecomp f q μ, ∑' n, (d.coeff n : ℝ≥0∞)

theorem eAtomicNorm_le (d : AtomicDecomp f q μ) :
    eAtomicNorm f q μ ≤ ∑' n, (d.coeff n : ℝ≥0∞) :=
  iInf_le _ d

theorem le_eAtomicNorm {c : ℝ≥0∞} (h : ∀ d : AtomicDecomp f q μ, c ≤ ∑' n, (d.coeff n : ℝ≥0∞)) :
    c ≤ eAtomicNorm f q μ :=
  le_iInf h

theorem exists_atomicDecomp_lt {t : ℝ≥0∞} (h : eAtomicNorm f q μ < t) :
    ∃ d : AtomicDecomp f q μ, ∑' n, (d.coeff n : ℝ≥0∞) < t :=
  iInf_lt_iff.1 h

theorem eAtomicNorm_congr_ae (hfg : f =ᵐ[μ] g) :
    eAtomicNorm f q μ = eAtomicNorm g q μ := by
  apply le_antisymm
  · exact le_eAtomicNorm fun d ↦ eAtomicNorm_le (d.congrAE hfg.symm)
  · exact le_eAtomicNorm fun d ↦ eAtomicNorm_le (d.congrAE hfg)

@[simp]
theorem eAtomicNorm_zero : eAtomicNorm (0 : X → E) q μ = 0 :=
  le_antisymm ((eAtomicNorm_le (AtomicDecomp.zero q μ)).trans (by simp [AtomicDecomp.zero]))
    (bot_le)

@[simp]
theorem eAtomicNorm_neg : eAtomicNorm (-f) q μ = eAtomicNorm f q μ := by
  apply le_antisymm
  · exact le_eAtomicNorm fun d ↦ eAtomicNorm_le d.neg
  · refine le_eAtomicNorm fun d ↦ ?_
    have h := eAtomicNorm_le (d.neg.congrAE (ae_of_all _ fun _ ↦ neg_neg _))
    simpa [AtomicDecomp.neg, AtomicDecomp.congrAE] using h

@[simp]
theorem eAtomicNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : X → E) :
    eAtomicNorm (c • f) q μ = ‖c‖ₑ * eAtomicNorm f q μ := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  have hle : ∀ (a : 𝕜) (g : X → E), a ≠ 0 →
      eAtomicNorm (a • g) q μ ≤ ‖a‖ₑ * eAtomicNorm g q μ := by
    intro a g ha
    by_cases hne : Nonempty (AtomicDecomp g q μ)
    · conv_rhs => rw [eAtomicNorm]
      rw [ENNReal.mul_iInf (fun h ↦ absurd h eNorm_ne_top)]
      refine le_iInf fun d ↦ ?_
      refine (eAtomicNorm_le (d.smul a)).trans ?_
      simp [AtomicDecomp.smul, ha, ENNReal.tsum_mul_left, eNorm_eq_nnNorm]
    · have htop : eAtomicNorm g q μ = ∞ := by
        rw [eAtomicNorm, iInf_eq_top]
        exact fun d ↦ absurd ⟨d⟩ hne
      rw [htop, ENNReal.mul_top (eNorm_ne_zero.2 ha)]
      exact le_top
  refine le_antisymm (hle c f hc) ?_
  calc ‖c‖ₑ * eAtomicNorm f q μ
      = ‖c‖ₑ * eAtomicNorm (c⁻¹ • (c • f)) q μ := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * eAtomicNorm (c • f) q μ) := by
        gcongr; exact hle c⁻¹ (c • f) (inv_ne_zero hc)
    _ = (‖c‖ₑ * ‖c⁻¹‖ₑ) * eAtomicNorm (c • f) q μ := by rw [mul_assoc]
    _ = eAtomicNorm (c • f) q μ := by rw [← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

/-- Triangle inequality for the extended atomic norm. -/
theorem eAtomicNorm_add_le (f g : X → E) :
    eAtomicNorm (f + g) q μ ≤ eAtomicNorm f q μ + eAtomicNorm g q μ := by
  conv_rhs => rw [eAtomicNorm]
  rw [ENNReal.iInf_add]
  refine le_iInf fun d₁ ↦ ?_
  conv_rhs => rw [eAtomicNorm]
  rw [ENNReal.add_iInf]
  refine le_iInf fun d₂ ↦ ?_
  refine (eAtomicNorm_le (d₁.add d₂)).trans ?_
  have hsum : ∑' n, ((d₁.add d₂).coeff n : ℝ≥0∞) =
      (∑' n, (d₁.coeff n : ℝ≥0∞)) + ∑' n, (d₂.coeff n : ℝ≥0∞) := by
    have heven : ∑' k, ((d₁.add d₂).coeff (2 * k) : ℝ≥0∞) = ∑' k, (d₁.coeff k : ℝ≥0∞) := by
      congr 1; ext k; simp [AtomicDecomp.add]
    have hodd : ∑' k, ((d₁.add d₂).coeff (2 * k + 1) : ℝ≥0∞) = ∑' k, (d₂.coeff k : ℝ≥0∞) := by
      congr 1; ext k
      have ho : ¬ Even (2 * k + 1) := by simp
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [AtomicDecomp.add, ho, hdiv]
    rw [← heven, ← hodd]
    exact (tsum_even_add_odd (f := fun n ↦ ((d₁.add d₂).coeff n : ℝ≥0∞))
      CompleteLattice.summable CompleteLattice.summable).symm
  exact hsum.le

/-- Every `(1, q)`-atom has atomic norm at most `1`. -/
theorem eAtomicNorm_le_one_of_isHardyAtom {a : X → E} (ha : IsHardyAtom a q μ) :
    eAtomicNorm a q μ ≤ 1 := by
  let hd : AtomicDecomp a q μ :=
    (AtomicDecomp.single ha 1).congrAE (ae_of_all _ fun x ↦ by simp)
  refine (eAtomicNorm_le hd).trans ?_
  have htsum : ∑' n : ℕ, (hd.coeff n : ℝ≥0∞) = 1 := by
    simp [hd, AtomicDecomp.congrAE, AtomicDecomp.single, apply_ite]
  exact htsum.le

/-- Every function satisfies `‖f‖₁ ≤ ‖f‖_{H¹_q}` for `1 ≤ q`. -/
theorem eLpNorm_one_le_eAtomicNorm [OpensMeasurableSpace X] (hq : 1 ≤ q) (f : X → E) :
    eLpNorm f 1 μ ≤ eAtomicNorm f q μ :=
  le_eAtomicNorm fun d ↦ d.eLpNorm_one_le hq

theorem eAtomicNorm_eq_zero_iff [OpensMeasurableSpace X] (hq : 1 ≤ q) :
    eAtomicNorm f q μ = 0 ↔ f =ᵐ[μ] 0 := by
  constructor
  · intro hf
    have h1 : eLpNorm f 1 μ = 0 := le_antisymm ((eLpNorm_one_le_eAtomicNorm hq f).trans hf.le)
      (bot_le)
    exact (eLpNorm_eq_zero_iff one_ne_zero).1 h1
  · intro hf
    rw [eAtomicNorm_congr_ae hf, eAtomicNorm_zero]

/-- Exponent monotonicity for the atomic norm: `‖f‖_{H¹_{q₂}} ≤ ‖f‖_{H¹_{q₁}}` for
`q₂ ≤ q₁`. -/
theorem eAtomicNorm_mono_exponent [OpensMeasurableSpace X] {q₁ q₂ : ℝ≥0∞} (hq : q₂ ≤ q₁)
    (f : X → E) : eAtomicNorm f q₂ μ ≤ eAtomicNorm f q₁ μ :=
  le_eAtomicNorm fun d ↦ eAtomicNorm_le (d.monoExponent hq)

/-- Every `f ∈ L^q(μ)` supported a.e. on a finite-measure ball `B` with `∫ f ∂μ = 0` satisfies
`‖f‖_{H¹_q} ≤ μ(B)^(1 - 1/q) * ‖f‖_q`. -/
theorem eAtomicNorm_le_of_support_ball (hq : 1 ≤ q)
    {x : X} {r : ℝ} (hr : 0 < r) (hμ : μ (ball x r) < ∞)
    (hf : MemLp f q μ) (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → f y = 0)
    (hmean : ∫ y, f y ∂μ = 0) :
    eAtomicNorm f q μ ≤ μ (ball x r) ^ (1 - 1 / q.toReal) * eLpNorm f q μ := by
  by_cases hμ0 : μ (ball x r) = 0
  · have hf0 : f =ᵐ[μ] 0 := by
      have hball : ∀ᵐ y ∂μ, y ∉ ball x r := by
        rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hμ0
      filter_upwards [hsupp, hball] with y hy hmem using hy hmem
    rw [eAtomicNorm_congr_ae hf0, eAtomicNorm_zero]
    exact bot_le
  by_cases hfn : eLpNorm f q μ = 0
  · have hf0 : f =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hq).ne').1 hfn
    rw [eAtomicNorm_congr_ae hf0, eAtomicNorm_zero]
    exact bot_le
  set C : ℝ≥0∞ := μ (ball x r) ^ (1 - 1 / q.toReal) * eLpNorm f q μ
  have hC_pos : 0 < C :=
    ENNReal.mul_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 hμ0) hμ.ne).ne' hfn
  have hC_lt : C < ∞ :=
    ENNReal.mul_lt_top
      (lt_top_iff_ne_top.2 (by simp [ENNReal.rpow_eq_top_iff, hμ0, hμ.ne]))
      ((memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hq)).1 hf)
  have hc_pos : 0 < C.toReal := ENNReal.toReal_pos hC_pos.ne' hC_lt.ne
  have hbound : eLpNorm f q μ ≤ ENNReal.ofReal C.toReal * μ (ball x r) ^ (1 / q.toReal - 1) := by
    rw [ENNReal.ofReal_toReal hC_lt.ne]
    dsimp only [C]
    rw [mul_right_comm, ← ENNReal.rpow_add _ _ hμ0 hμ.ne]
    have hexp : (1 - 1 / q.toReal) + (1 / q.toReal - 1) = 0 := by ring
    rw [hexp, ENNReal.rpow_zero, one_mul]
  have hatom : IsHardyAtom (C.toReal⁻¹ • f) q μ :=
    IsHardyAtom.of_memLp_ball hr hμ hf hsupp hmean hc_pos hbound
  have hfeq : f = C.toReal • (C.toReal⁻¹ • f) := by
    rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  rw [hfeq, eAtomicNorm_smul]
  calc ‖C.toReal‖ₑ * eAtomicNorm (C.toReal⁻¹ • f) q μ
      ≤ ‖C.toReal‖ₑ * 1 := by gcongr; exact eAtomicNorm_le_one_of_isHardyAtom hatom
    _ = C := by
        rw [mul_one, Real.eNorm_eq_ofReal hc_pos.le, ENNReal.ofReal_toReal hC_lt.ne]

/-- When `μ(univ) < ∞`, the constant function `c` has atomic norm at most `‖c‖ₑ * μ(univ)`. -/
theorem eAtomicNorm_const_le (hμ : μ univ < ∞) (c : E) :
    eAtomicNorm (fun _ ↦ c) q μ ≤ ‖c‖ₑ * μ univ := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun _ : X ↦ (0 : E)) = 0 := rfl
    rw [h0, eAtomicNorm_zero]
    exact bot_le
  by_cases hμ0 : μ univ = 0
  · have h0 : (fun _ : X ↦ c) =ᵐ[μ] 0 := by
      have : μ = 0 := Measure.measure_univ_eq_zero.1 hμ0
      rw [this, ae_zero]
      exact eventually_bot
    rw [eAtomicNorm_congr_ae h0, eAtomicNorm_zero]
    exact bot_le
  set C : ℝ≥0∞ := ‖c‖ₑ * μ univ
  have hC_pos : 0 < C := ENNReal.mul_pos (eNorm_ne_zero.2 hc) hμ0
  have hC_lt : C < ∞ := ENNReal.mul_lt_top eNorm_lt_top hμ
  have hc_pos : 0 < C.toReal := ENNReal.toReal_pos hC_pos.ne' hC_lt.ne
  have hatom : IsHardyAtom (fun _ ↦ C.toReal⁻¹ • c) q μ := by
    refine IsHardyAtom.of_const hμ Filter.EventuallyEq.rfl ?_
    rw [eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 hc_pos.le),
      ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_toReal hC_lt.ne, mul_assoc]
    exact (ENNReal.inv_mul_cancel hC_pos.ne' hC_lt.ne).le
  have hfeq : (fun _ : X ↦ c) = C.toReal • (fun _ : X ↦ C.toReal⁻¹ • c) := by
    ext _; simp [smul_smul, mul_inv_cancel₀ hc_pos.ne']
  rw [hfeq, eAtomicNorm_smul]
  calc ‖C.toReal‖ₑ * eAtomicNorm (fun _ ↦ C.toReal⁻¹ • c) q μ
      ≤ ‖C.toReal‖ₑ * 1 := by gcongr; exact eAtomicNorm_le_one_of_isHardyAtom hatom
    _ = C := by
        rw [mul_one, Real.eNorm_eq_ofReal hc_pos.le, ENNReal.ofReal_toReal hC_lt.ne]

/-- If `μ(univ) = ∞`, every function with finite atomic norm has mean zero. -/
theorem integral_eq_zero_of_eAtomicNorm_ne_top [OpensMeasurableSpace X] [CompleteSpace E]
    (hq : 1 ≤ q) (hμ : μ univ = ∞) (hf : eAtomicNorm f q μ ≠ ∞) : ∫ x, f x ∂μ = 0 := by
  obtain ⟨d, _⟩ := iInf_lt_iff.1 hf.lt_top
  exact d.integral_eq_zero_of_measure_univ_eq_top hq hμ

end AtomicNorm

section MemAtomicHardy

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {q : ℝ≥0∞} {f g : X → E}

/-- Membership in the atomic Hardy space `H¹_q(X)`: `f` is a.e. strongly measurable and has
finite atomic `(1, q)`-norm. -/
def MemAtomicHardy (f : X → E) (q : ℝ≥0∞) (μ : Measure X) : Prop :=
  AEStronglyMeasurable f μ ∧ eAtomicNorm f q μ < ∞

theorem memAtomicHardy_iff :
    MemAtomicHardy f q μ ↔ AEStronglyMeasurable f μ ∧ eAtomicNorm f q μ < ∞ :=
  Iff.rfl

theorem MemAtomicHardy.aestronglyMeasurable (hf : MemAtomicHardy f q μ) :
    AEStronglyMeasurable f μ := hf.1

theorem MemAtomicHardy.eAtomicNorm_lt_top (hf : MemAtomicHardy f q μ) :
    eAtomicNorm f q μ < ∞ := hf.2

theorem MemAtomicHardy.eAtomicNorm_ne_top (hf : MemAtomicHardy f q μ) :
    eAtomicNorm f q μ ≠ ∞ := hf.2.ne

theorem MemAtomicHardy.congr_ae (hf : MemAtomicHardy f q μ) (hfg : f =ᵐ[μ] g) :
    MemAtomicHardy g q μ :=
  ⟨hf.1.congr hfg, by rw [← eAtomicNorm_congr_ae hfg]; exact hf.2⟩

theorem MemAtomicHardy.zero : MemAtomicHardy (0 : X → E) q μ :=
  ⟨aestronglyMeasurable_zero, by simp⟩

theorem MemAtomicHardy.neg (hf : MemAtomicHardy f q μ) : MemAtomicHardy (-f) q μ :=
  ⟨hf.1.neg, by simpa using hf.2⟩

theorem MemAtomicHardy.add (hf : MemAtomicHardy f q μ) (hg : MemAtomicHardy g q μ) :
    MemAtomicHardy (f + g) q μ :=
  ⟨hf.1.add hg.1, (eAtomicNorm_add_le f g).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

theorem MemAtomicHardy.sub (hf : MemAtomicHardy f q μ) (hg : MemAtomicHardy g q μ) :
    MemAtomicHardy (f - g) q μ := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem MemAtomicHardy.smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (hf : MemAtomicHardy f q μ) :
    MemAtomicHardy (c • f) q μ :=
  ⟨hf.1.const_smul c, by rw [eAtomicNorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

theorem MemAtomicHardy.memLp_one [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (hf : MemAtomicHardy f q μ) : MemLp f 1 μ :=
  (memLp_iff_eLpNorm_of_pos zero_lt_one).2
    ((eLpNorm_one_le_eAtomicNorm hq f).trans_lt hf.2)

theorem MemAtomicHardy.integrable [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (hf : MemAtomicHardy f q μ) : Integrable f μ :=
  memLp_one_iff_integrable.1 (hf.memLp_one hq)

theorem MemAtomicHardy.mono_exponent [OpensMeasurableSpace X] {q₁ q₂ : ℝ≥0∞} (hq : q₂ ≤ q₁)
    (hf : MemAtomicHardy f q₁ μ) : MemAtomicHardy f q₂ μ :=
  ⟨hf.1, (eAtomicNorm_mono_exponent hq f).trans_lt hf.2⟩

theorem MemAtomicHardy.of_isHardyAtom {a : X → E} (ha : IsHardyAtom a q μ) :
    MemAtomicHardy a q μ :=
  ⟨ha.aestronglyMeasurable, (eAtomicNorm_le_one_of_isHardyAtom ha).trans_lt ENNReal.one_lt_top⟩

theorem MemAtomicHardy.const (hμ : μ univ < ∞) (c : E) :
    MemAtomicHardy (fun _ ↦ c) q μ :=
  ⟨aestronglyMeasurable_const,
    (eAtomicNorm_const_le hμ c).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hμ)⟩

theorem MemAtomicHardy.integral_eq_zero_of_measure_univ_eq_top [OpensMeasurableSpace X]
    [CompleteSpace E] (hq : 1 ≤ q) (hμ : μ univ = ∞) (hf : MemAtomicHardy f q μ) :
    ∫ x, f x ∂μ = 0 :=
  integral_eq_zero_of_eAtomicNorm_ne_top hq hμ hf.eAtomicNorm_ne_top

end MemAtomicHardy

end TauCeti
