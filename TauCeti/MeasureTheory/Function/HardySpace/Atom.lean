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
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Atomic Hardy spaces: `(1, q)`-atoms and the atomic norm

This file defines `(1, q)`-atoms and the atomic Hardy norm `‖f‖_{H¹_q}` of Coifman and Weiss (1977)
on a pseudometric measure space `(X, d, μ)` (with `[OpensMeasurableSpace X]` for the `L¹` and
exponent-monotonicity bounds) for functions valued in a real Banach space `E`.

For an exponent `1 ≤ q ≤ ∞`, a **`(1, q)`-atom** (`TauCeti.IsHardyAtom a q μ`) is either:

* a *ball atom*: an a.e. strongly measurable function `a` vanishing almost everywhere outside some
  open ball `B = ball x r` (`r > 0`) of finite measure, with `eLpNorm a q μ ≤ μ(B)^(1/q - 1)` and
  `∫ a ∂μ = 0` (where `1 / q.toReal - 1 = -1` in `ℝ` for `q = ∞`, since `(∞).toReal = 0`); or
* a *constant atom* (present only when `μ(univ) < ∞`): a function equal almost everywhere to a
  constant `c` with `‖c‖ₑ * μ(univ) ≤ 1`.

An **atomic `(1, q)`-decomposition** (`TauCeti.AtomicDecomp f q μ`) represents `f` as an almost
everywhere convergent series `∑' n, (coeff n : ℝ) • atom n x` with summable nonnegative weights
`coeff : ℕ → ℝ≥0` whose active terms are `(1, q)`-atoms and whose inactive terms vanish. The
**atomic norm** `TauCeti.eAtomicNorm f q μ` is the infimum of `∑' n, (coeff n : ℝ≥0∞)` over all
such decompositions, or `∞` if none exists.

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
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure X} {q : ℝ≥0∞} {a b : X → E}

/-- A **`(1, q)`-atom** with respect to a measure `μ` on a pseudometric space `X`.

Either `a` is supported a.e. on an open ball `B = ball x r` (`r > 0`, `μ B < ∞`) with
`eLpNorm a q μ ≤ (μ B) ^ (1 / q.toReal - 1)` and `∫ y, a y ∂μ = 0`, or `μ univ < ∞` and `a` is
a.e. equal to a constant `c` with `‖c‖ₑ * μ univ ≤ 1`. When `q = ∞`, `1 / q.toReal - 1 = -1` in
`ℝ`, so the size bound reads `eLpNorm a ∞ μ ≤ (μ B)⁻¹`. -/
inductive IsHardyAtom [CompleteSpace E] (a : X → E) (q : ℝ≥0∞) (μ : Measure X) : Prop
  | of_ball {x : X} {r : ℝ} (hr : 0 < r) (hμ : μ (ball x r) < ∞)
      (hmeas : AEStronglyMeasurable a μ)
      (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → a y = 0)
      (hnorm : eLpNorm a q μ ≤ μ (ball x r) ^ (1 / q.toReal - 1))
      (hmean : ∫ y, a y ∂μ = 0) : IsHardyAtom a q μ
  | of_const {c : E} (hμ : μ univ < ∞) (hae : a =ᵐ[μ] fun _ ↦ c)
      (hnorm : ‖c‖ₑ * μ univ ≤ 1) : IsHardyAtom a q μ

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem ae_eq_zero_of_measure_ball_eq_zero {x : X} {r : ℝ}
    (hμ0 : μ (ball x r) = 0) (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → a y = 0) : a =ᵐ[μ] 0 := by
  filter_upwards [hsupp, measure_eq_zero_iff_ae_notMem.1 hμ0] with y hy hmem using hy hmem

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem indicator_ball_ae_eq {x : X} {r : ℝ}
    (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → a y = 0) : (ball x r).indicator a =ᵐ[μ] a := by
  filter_upwards [hsupp] with y hy
  by_cases hys : y ∈ ball x r
  · simp [hys]
  · simp [hys, hy hys]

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

/-- Composing a `(1, q)`-atom with a continuous contractive map that preserves zero and zero
integrals yields a `(1, q)`-atom. -/
private theorem IsHardyAtom.comp_of_eNorm_le (φ : E → F) (hcont : Continuous φ)
    (hnormφ : ∀ v, ‖φ v‖ₑ ≤ ‖v‖ₑ)
    (hintφ : ∫ y, a y ∂μ = 0 → ∫ y, φ (a y) ∂μ = 0)
    (ha : IsHardyAtom a q μ) : IsHardyAtom (fun x ↦ φ (a x)) q μ := by
  have h0 : φ 0 = 0 := by simpa using hnormφ 0
  rcases ha with @⟨x, r, hr, hμ, hmeas, hsupp, hnorm, hmean⟩ | @⟨c₀, hμ, hae, hnorm⟩
  · refine IsHardyAtom.of_ball hr hμ (hcont.comp_aestronglyMeasurable hmeas) ?_ ?_ (hintφ hmean)
    · filter_upwards [hsupp] with y hy hmem using by simp [hy hmem, h0]
    · exact (eLpNorm_mono_eNorm (hcont.comp_aestronglyMeasurable hmeas) fun y ↦
        hnormφ (a y)).trans hnorm
  · refine IsHardyAtom.of_const (c := φ c₀) hμ (hae.mono fun y hy ↦ by simp [hy]) ?_
    exact (mul_le_mul_left (hnormφ c₀) _).trans hnorm

/-- Scaling a `(1, q)`-atom by a scalar of norm at most `1` yields a `(1, q)`-atom. -/
theorem IsHardyAtom.smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {c : 𝕜} (hc : ‖c‖ ≤ 1) (ha : IsHardyAtom a q μ) :
    IsHardyAtom (c • a) q μ :=
  ha.comp_of_eNorm_le (c • ·) (continuous_const_smul c)
    (fun v ↦ by
      rw [eNorm_smul]
      calc ‖c‖ₑ * ‖v‖ₑ ≤ 1 * ‖v‖ₑ := by
            gcongr; simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_one_iff.2 hc
        _ = ‖v‖ₑ := one_mul _)
    (fun hg ↦ by simp [integral_smul, hg])

/-- The negation of a `(1, q)`-atom is a `(1, q)`-atom. -/
theorem IsHardyAtom.neg (ha : IsHardyAtom a q μ) : IsHardyAtom (-a) q μ := by
  simpa using ha.smul (c := (-1 : ℝ)) (by simp)

/-- Exponent monotonicity for atoms: for `q₂ ≤ q₁`, every `(1, q₁)`-atom is a
`(1, q₂)`-atom. -/
theorem IsHardyAtom.mono_exponent [OpensMeasurableSpace X] {q₁ q₂ : ℝ≥0∞}
    (hq : q₂ ≤ q₁) (ha : IsHardyAtom a q₁ μ) : IsHardyAtom a q₂ μ := by
  rcases ha with @⟨x, r, hr, hμ, hmeas, hsupp, hnorm, hmean⟩ | @⟨c₀, hμ, hae, hnorm⟩
  · refine IsHardyAtom.of_ball hr hμ hmeas hsupp ?_ hmean
    by_cases hμ0 : μ (ball x r) = 0
    · rw [eLpNorm_congr_ae (ae_eq_zero_of_measure_ball_eq_zero hμ0 hsupp), eLpNorm_zero]
      exact bot_le
    · have hind := indicator_ball_ae_eq hsupp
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

/-- Composing a `(1, q)`-atom (`1 ≤ q`) with a contractive continuous `ℝ`-linear map yields a
`(1, q)`-atom. -/
theorem IsHardyAtom.comp_clm [OpensMeasurableSpace X] (hq : 1 ≤ q) (φ : E →L[ℝ] F)
    (hφ : ∀ v, ‖φ v‖ₑ ≤ ‖v‖ₑ) (ha : IsHardyAtom a q μ) :
    IsHardyAtom (fun x ↦ φ (a x)) q μ :=
  ha.comp_of_eNorm_le φ φ.continuous hφ fun hmean ↦ by
    rw [φ.integral_comp_comm (ha.integrable hq), hmean, map_zero]

/-- Every `(1, q)`-atom belongs to `L^q(μ)`. -/
theorem IsHardyAtom.memLp (ha : IsHardyAtom a q μ) : MemLp a q μ := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [memLp_zero_iff]
    refine ⟨ha.aestronglyMeasurable, ?_⟩
    rcases ha with @⟨x, r, _, hμ, _, hsupp, _, _⟩ | ⟨hμ, _, _⟩
    · have hsub : (Function.support fun y ↦ ‖a y‖ₑ) ≤ᵐ[μ] ball x r := by
        filter_upwards [hsupp] with y hy hmem
        by_contra hnb
        exact hmem (by simp [hy hnb])
      exact (measure_mono_ae hsub).trans_lt hμ
    · exact (measure_mono (subset_univ _)).trans_lt hμ
  rw [memLp_iff_eLpNorm_of_pos (pos_iff_ne_zero.2 hq0)]
  rcases ha with @⟨x, r, _, hμ, _, hsupp, hnorm, _⟩ | @⟨c₀, hμ, hae, _⟩
  · by_cases hμ0 : μ (ball x r) = 0
    · rw [eLpNorm_congr_ae (ae_eq_zero_of_measure_ball_eq_zero hμ0 hsupp), eLpNorm_zero]
      exact ENNReal.zero_lt_top
    · exact hnorm.trans_lt (lt_top_iff_ne_top.2 (by simp [ENNReal.rpow_eq_top_iff, hμ0, hμ.ne]))
  · rw [eLpNorm_congr_ae hae]
    have : IsFiniteMeasure μ := ⟨hμ⟩
    exact (memLp_iff_eLpNorm_of_pos (pos_iff_ne_zero.2 hq0)).1 (memLp_const c₀)

/-- When `μ(univ) = ∞`, every `(1, q)`-atom is a ball atom and therefore has mean zero. -/
theorem IsHardyAtom.integral_eq_zero_of_measure_univ_eq_top
    (hμ : μ univ = ∞) (ha : IsHardyAtom a q μ) : ∫ y, a y ∂μ = 0 := by
  rcases ha with ⟨_, _, _, _, _, hmean⟩ | ⟨hfin, _, _⟩
  · exact hmean
  · exact absurd hμ hfin.ne

/-- Normalizing a mean-zero `L^q` function supported a.e. on a finite-measure ball `B` produces
a `(1, q)`-atom `c⁻¹ • a`. -/
theorem IsHardyAtom.inv_smul_of_memLp_ball {x : X} {r : ℝ} (hr : 0 < r) (hμ : μ (ball x r) < ∞)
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
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure X} {q : ℝ≥0∞} {f g : X → E}

/-- An atomic `(1, q)`-decomposition of `f` with respect to `μ`: a summable sequence of
nonnegative weights `coeff : ℕ → ℝ≥0` and functions `atom : ℕ → X → E` such that every active
term (`coeff n ≠ 0`) is a `(1, q)`-atom, every inactive term (`coeff n = 0`) is `0`, and
`∑' n, (coeff n : ℝ) • atom n x = f x` for almost every `x`. -/
structure AtomicDecomp (f : X → E) (q : ℝ≥0∞) (μ : Measure X) where
  /-- The nonnegative coefficient of the `n`-th atom. -/
  coeff : ℕ → ℝ≥0
  /-- The `n`-th atom of the decomposition. -/
  atom : ℕ → X → E
  /-- Every atom with a nonzero coefficient is a `(1, q)`-atom. -/
  isHardyAtom : ∀ n, coeff n ≠ 0 → IsHardyAtom (atom n) q μ
  /-- Inactive atoms (where `coeff n = 0`) are identically zero. -/
  atom_eq_zero : ∀ n, coeff n = 0 → atom n = 0
  /-- The coefficients are summable. -/
  summable_coeff : Summable coeff
  /-- The weighted series of atoms sums to `f x` for almost every `x`. -/
  ae_hasSum : ∀ᵐ x ∂μ, HasSum (fun n ↦ (coeff n : ℝ) • atom n x) (f x)

namespace AtomicDecomp

@[ext]
theorem ext {d₁ d₂ : AtomicDecomp f q μ} (hc : d₁.coeff = d₂.coeff) (ha : d₁.atom = d₂.atom) :
    d₁ = d₂ := by
  cases d₁; cases d₂; congr

/-- The zero decomposition of the zero function. -/
def zero (q : ℝ≥0∞) (μ : Measure X) : AtomicDecomp (0 : X → E) q μ where
  coeff := 0
  atom := 0
  isHardyAtom _ h := absurd rfl h
  atom_eq_zero _ _ := rfl
  summable_coeff := summable_zero
  ae_hasSum := ae_of_all _ fun _ ↦ by simp

@[simp] theorem zero_coeff (n : ℕ) : (zero (X := X) (E := E) q μ).coeff n = 0 := by rfl
@[simp] theorem zero_atom (n : ℕ) : (zero (X := X) (E := E) q μ).atom n = 0 := by rfl

/-- A single `(1, q)`-atom scaled by `c : ℝ≥0` gives an atomic decomposition of
`(c : ℝ) • a`. -/
def single {a : X → E} (ha : IsHardyAtom a q μ) (c : ℝ≥0) :
    AtomicDecomp ((c : ℝ) • a) q μ := by
  classical
  exact
    { coeff n := if n = 0 then c else 0
      atom n := if n = 0 ∧ c ≠ 0 then a else 0
      isHardyAtom n hn := by
        have h0 : n = 0 := by by_contra h; simp [h] at hn
        have hc : c ≠ 0 := by simpa [h0] using hn
        simpa [h0, hc] using ha
      atom_eq_zero n hn := by
        by_cases h0 : n = 0
        · simp [h0] at hn; simp [h0, hn]
        · simp [h0]
      summable_coeff := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn; simp [hn]
      ae_hasSum := ae_of_all _ fun x ↦ by
        have h := hasSum_ite_eq (0 : ℕ) ((c : ℝ) • a x)
        refine h.congr_fun fun n ↦ ?_
        by_cases h0 : n = 0
        · by_cases hc : c = 0 <;> simp [h0, hc]
        · simp [h0] }

@[simp]
theorem single_coeff {a : X → E} (ha : IsHardyAtom a q μ) (c : ℝ≥0) (n : ℕ) :
    (single ha c).coeff n = if n = 0 then c else 0 := by rfl

@[simp]
theorem single_atom {a : X → E} (ha : IsHardyAtom a q μ) (c : ℝ≥0) (n : ℕ) :
    (single ha c).atom n = if n = 0 ∧ c ≠ 0 then a else 0 := by
  classical
  rfl

theorem tsum_coeff_single {a : X → E} (ha : IsHardyAtom a q μ) (c : ℝ≥0) :
    ∑' n, ((single ha c).coeff n : ℝ≥0∞) = (c : ℝ≥0∞) := by
  simp [apply_ite]

/-- Transport an atomic decomposition along almost everywhere equality. -/
def congrAE (d : AtomicDecomp f q μ) (hfg : f =ᵐ[μ] g) : AtomicDecomp g q μ where
  coeff := d.coeff
  atom := d.atom
  isHardyAtom := d.isHardyAtom
  atom_eq_zero := d.atom_eq_zero
  summable_coeff := d.summable_coeff
  ae_hasSum := by
    filter_upwards [d.ae_hasSum, hfg] with x hx heq using heq ▸ hx

@[simp]
theorem congrAE_coeff (d : AtomicDecomp f q μ) (hfg : f =ᵐ[μ] g) (n : ℕ) :
    (d.congrAE hfg).coeff n = d.coeff n := by rfl

@[simp]
theorem congrAE_atom (d : AtomicDecomp f q μ) (hfg : f =ᵐ[μ] g) (n : ℕ) :
    (d.congrAE hfg).atom n = d.atom n := by rfl

/-- Negating every atom negates the represented function with the same weights. -/
def neg (d : AtomicDecomp f q μ) : AtomicDecomp (-f) q μ where
  coeff := d.coeff
  atom n := -d.atom n
  isHardyAtom n hn := (d.isHardyAtom n hn).neg
  atom_eq_zero n hn := by simp [d.atom_eq_zero n hn]
  summable_coeff := d.summable_coeff
  ae_hasSum := by
    filter_upwards [d.ae_hasSum] with x hx
    simpa [smul_neg] using hx.neg

@[simp] theorem neg_coeff (d : AtomicDecomp f q μ) (n : ℕ) : d.neg.coeff n = d.coeff n := by rfl
@[simp] theorem neg_atom (d : AtomicDecomp f q μ) (n : ℕ) : d.neg.atom n = -d.atom n := by rfl

/-- Scaling an atomic decomposition by any scalar `c : 𝕜`. -/
def smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (d : AtomicDecomp f q μ) : AtomicDecomp (c • f) q μ := by
  classical
  exact if hc : c = 0 then
    (zero q μ).congrAE (by simp [hc])
  else
    { coeff n := ‖c‖₊ * d.coeff n
      atom n := (‖c‖⁻¹ : ℝ) • (c • d.atom n)
      isHardyAtom n hn := by
        have h1 : ‖(‖c‖⁻¹ : ℝ)‖ₑ * ‖c‖ₑ = 1 := by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hc)),
            ENNReal.ofReal_inv_of_pos (norm_pos_iff.2 hc), eNorm_eq_nnNorm,
            ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (norm_pos_iff.2 hc)).ne'
              ENNReal.ofReal_ne_top]
        exact (d.isHardyAtom n (right_ne_zero_of_mul hn)).comp_of_eNorm_le
          (fun v ↦ (‖c‖⁻¹ : ℝ) • (c • v))
          ((continuous_const_smul (‖c‖⁻¹ : ℝ)).comp (continuous_const_smul c))
          (fun v ↦ by rw [eNorm_smul, eNorm_smul, ← mul_assoc, h1, one_mul])
          (fun hg ↦ by simp [integral_smul, hg])
      atom_eq_zero n hn := by
        have hdn : d.coeff n = 0 := (mul_eq_zero.1 hn).resolve_left (nnNorm_ne_zero_iff.2 hc)
        simp [d.atom_eq_zero n hdn]
      summable_coeff := d.summable_coeff.mul_left ‖c‖₊
      ae_hasSum := by
        filter_upwards [d.ae_hasSum] with x hx
        refine (hx.const_smul c).congr_fun fun n ↦ ?_
        simp only [NNReal.coe_mul, coe_nnNorm, Pi.smul_apply]
        rw [smul_smul, mul_assoc, mul_comm (d.coeff n : ℝ) ‖c‖⁻¹, ← mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_mul, smul_comm] }

@[simp]
theorem smul_coeff {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (d : AtomicDecomp f q μ) (n : ℕ) :
    (d.smul c).coeff n = ‖c‖₊ * d.coeff n := by
  classical
  by_cases hc : c = 0
  · simp [smul, hc]
  · simp [smul, hc]

@[simp]
theorem smul_atom_zero {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (d : AtomicDecomp f q μ) (n : ℕ) :
    (d.smul (0 : 𝕜)).atom n = 0 := by
  simp [smul]

@[simp]
theorem smul_atom_of_ne_zero {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {c : 𝕜} (hc : c ≠ 0) (d : AtomicDecomp f q μ) (n : ℕ) :
    (d.smul c).atom n = (‖c‖⁻¹ : ℝ) • (c • d.atom n) := by
  simp [smul, hc]

theorem tsum_coeff_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (d : AtomicDecomp f q μ) :
    ∑' n, ((d.smul c).coeff n : ℝ≥0∞) = ‖c‖ₑ * ∑' n, (d.coeff n : ℝ≥0∞) := by
  simp [ENNReal.tsum_mul_left, eNorm_eq_nnNorm]

/-- Interleaving two atomic decompositions yields a decomposition of `f + g`. -/
def add (d₁ : AtomicDecomp f q μ) (d₂ : AtomicDecomp g q μ) :
    AtomicDecomp (f + g) q μ where
  coeff n := if Even n then d₁.coeff (n / 2) else d₂.coeff (n / 2)
  atom n := if Even n then d₁.atom (n / 2) else d₂.atom (n / 2)
  isHardyAtom n hn := by
    by_cases h : Even n
    · simp only [h, ↓reduceIte] at hn ⊢; exact d₁.isHardyAtom _ hn
    · simp only [h, ↓reduceIte] at hn ⊢; exact d₂.isHardyAtom _ hn
  atom_eq_zero n hn := by
    by_cases h : Even n
    · simp only [h, ↓reduceIte] at hn ⊢; exact d₁.atom_eq_zero _ hn
    · simp only [h, ↓reduceIte] at hn ⊢; exact d₂.atom_eq_zero _ hn
  summable_coeff := by
    let u : ℕ → ℝ≥0 := fun n ↦ if Even n then d₁.coeff (n / 2) else d₂.coeff (n / 2)
    have heven : HasSum (fun k ↦ u (2 * k)) (∑' k, d₁.coeff k) :=
      d₁.summable_coeff.hasSum.congr_fun fun k ↦ by simp [u]
    have hodd : HasSum (fun k ↦ u (2 * k + 1)) (∑' k, d₂.coeff k) :=
      d₂.summable_coeff.hasSum.congr_fun fun k ↦ by
        simp [u, show (2 * k + 1) / 2 = k by omega]
    exact (heven.even_add_odd hodd).summable
  ae_hasSum := by
    filter_upwards [d₁.ae_hasSum, d₂.ae_hasSum] with x hx₁ hx₂
    let u : ℕ → E := fun n ↦
      ((if Even n then d₁.coeff (n / 2) else d₂.coeff (n / 2) : ℝ≥0) : ℝ) •
      (if Even n then d₁.atom (n / 2) else d₂.atom (n / 2)) x
    have heven : HasSum (fun k ↦ u (2 * k)) (f x) :=
      hx₁.congr_fun fun k ↦ by simp [u]
    have hodd : HasSum (fun k ↦ u (2 * k + 1)) (g x) :=
      hx₂.congr_fun fun k ↦ by simp [u, show (2 * k + 1) / 2 = k by omega]
    exact heven.even_add_odd hodd

@[simp]
theorem add_coeff_two_mul (d₁ : AtomicDecomp f q μ) (d₂ : AtomicDecomp g q μ) (k : ℕ) :
    (d₁.add d₂).coeff (2 * k) = d₁.coeff k := by
  simp [add]

@[simp]
theorem add_coeff_two_mul_add_one (d₁ : AtomicDecomp f q μ) (d₂ : AtomicDecomp g q μ) (k : ℕ) :
    (d₁.add d₂).coeff (2 * k + 1) = d₂.coeff k := by
  simp [add, show (2 * k + 1) / 2 = k by omega]

@[simp]
theorem add_atom_two_mul (d₁ : AtomicDecomp f q μ) (d₂ : AtomicDecomp g q μ) (k : ℕ) :
    (d₁.add d₂).atom (2 * k) = d₁.atom k := by
  simp [add]

@[simp]
theorem add_atom_two_mul_add_one (d₁ : AtomicDecomp f q μ) (d₂ : AtomicDecomp g q μ) (k : ℕ) :
    (d₁.add d₂).atom (2 * k + 1) = d₂.atom k := by
  simp [add, show (2 * k + 1) / 2 = k by omega]

theorem tsum_coeff_add (d₁ : AtomicDecomp f q μ) (d₂ : AtomicDecomp g q μ) :
    ∑' n, ((d₁.add d₂).coeff n : ℝ≥0∞) =
      (∑' n, (d₁.coeff n : ℝ≥0∞)) + ∑' n, (d₂.coeff n : ℝ≥0∞) := by
  rw [← tsum_even_add_odd (f := fun n ↦ ((d₁.add d₂).coeff n : ℝ≥0∞))
    CompleteLattice.summable CompleteLattice.summable]
  simp

/-- Exponent monotonicity for atomic decompositions. -/
def monoExponent [OpensMeasurableSpace X] {q₁ q₂ : ℝ≥0∞} (hq : q₂ ≤ q₁)
    (d : AtomicDecomp f q₁ μ) : AtomicDecomp f q₂ μ where
  coeff := d.coeff
  atom := d.atom
  isHardyAtom n hn := (d.isHardyAtom n hn).mono_exponent hq
  atom_eq_zero := d.atom_eq_zero
  summable_coeff := d.summable_coeff
  ae_hasSum := d.ae_hasSum

@[simp]
theorem monoExponent_coeff [OpensMeasurableSpace X] {q₁ q₂ : ℝ≥0∞} (hq : q₂ ≤ q₁)
    (d : AtomicDecomp f q₁ μ) (n : ℕ) : (d.monoExponent hq).coeff n = d.coeff n := by rfl

@[simp]
theorem monoExponent_atom [OpensMeasurableSpace X] {q₁ q₂ : ℝ≥0∞} (hq : q₂ ≤ q₁)
    (d : AtomicDecomp f q₁ μ) (n : ℕ) : (d.monoExponent hq).atom n = d.atom n := by rfl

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
        ≤ (d.coeff n : ℝ≥0∞) * 1 := by gcongr; exact (d.isHardyAtom n hn).eLpNorm_one_le_one hq
      _ = (d.coeff n : ℝ≥0∞) := mul_one _

theorem integrable_term [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (d : AtomicDecomp f q μ) (n : ℕ) :
    Integrable (fun x ↦ (d.coeff n : ℝ) • d.atom n x) μ := by
  by_cases hn : d.coeff n = 0
  · simp [hn]
  · exact ((d.isHardyAtom n hn).integrable hq).smul (d.coeff n : ℝ)

/-- A function with an atomic decomposition is a.e. strongly measurable. -/
theorem aestronglyMeasurable [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (d : AtomicDecomp f q μ) : AEStronglyMeasurable f μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N x ↦ ∑ n ∈ Finset.range N, (d.coeff n : ℝ) • d.atom n x)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
      (d.integrable_term hq n).aestronglyMeasurable) ?_
  filter_upwards [d.ae_hasSum] with x hx using hx.tendsto_sum_nat

/-- Every function with an atomic decomposition satisfies `‖f‖₁ ≤ ∑' n, d.coeff n`. -/
theorem eLpNorm_one_le [OpensMeasurableSpace X] (hq : 1 ≤ q)
    (d : AtomicDecomp f q μ) :
    eLpNorm f 1 μ ≤ ∑' n, (d.coeff n : ℝ≥0∞) := by
  have hterm : ∀ n, eLpNorm (fun x ↦ (d.coeff n : ℝ) • d.atom n x) 1 μ ≤ (d.coeff n : ℝ≥0∞) :=
    d.eLpNorm_term_le hq
  have hnorm_le : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ∑' n, ‖(d.coeff n : ℝ) • d.atom n x‖ₑ := by
    filter_upwards [d.ae_hasSum] with x hx
    exact hx.eNorm_le_of_bounded CompleteLattice.summable.hasSum fun _ ↦ le_rfl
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
theorem hasSum_toL1 [OpensMeasurableSpace X] (hq : 1 ≤ q)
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
  have hterm_ae : ∀ n, ⇑((d.integrable_term hq n).toL1 _) =ᵐ[μ]
      fun x ↦ (d.coeff n : ℝ) • d.atom n x :=
    fun n ↦ (d.integrable_term hq n).coeFn_toL1
  have hv_eq : ∑' n, (d.integrable_term hq n).toL1 _ = (d.integrable hq).toL1 f := by
    ext1
    filter_upwards [hae, d.ae_hasSum, (d.integrable hq).coeFn_toL1, ae_all_iff.2 hterm_ae]
      with x hx₁ hx₂ hfeq hteq
    have hx₁' : HasSum (fun n ↦ (d.coeff n : ℝ) • d.atom n x)
        (⇑(∑' n, (d.integrable_term hq n).toL1 _) x) :=
      hx₁.congr_fun fun n ↦ (hteq n).symm
    exact (hx₁'.unique hx₂).trans hfeq.symm
  rw [← hv_eq]
  exact hsumm.hasSum

/-- If `μ(univ) = ∞`, the integral of a function with an atomic decomposition is `0`. -/
theorem integral_eq_zero_of_measure_univ_eq_top [OpensMeasurableSpace X]
    (hq : 1 ≤ q) (hμ : μ univ = ∞) (d : AtomicDecomp f q μ) : ∫ x, f x ∂μ = 0 := by
  have htsum_ne_top : ∑' n, ∫⁻ x, ‖(d.coeff n : ℝ) • d.atom n x‖ₑ ∂μ ≠ ∞ := by
    have hle : ∑' n, ∫⁻ x, ‖(d.coeff n : ℝ) • d.atom n x‖ₑ ∂μ ≤ ∑' n, (d.coeff n : ℝ≥0∞) :=
      tsum_le_tsum fun n ↦ by
        rw [← eLpNorm_one_eq_lintegral_eNorm (d.integrable_term hq n).aestronglyMeasurable]
        exact d.eLpNorm_term_le hq n
    refine (hle.trans_lt ?_).ne
    rw [← ENNReal.coe_tsum d.summable_coeff]
    exact ENNReal.coe_lt_top
  rw [integral_congr_ae (d.ae_hasSum.mono fun _ hx ↦ hx.tsum_eq.symm),
    integral_tsum (fun n ↦ (d.integrable_term hq n).aestronglyMeasurable) htsum_ne_top]
  have hterm0 : ∀ n, ∫ x, (d.coeff n : ℝ) • d.atom n x ∂μ = 0 := fun n ↦ by
    by_cases hn : d.coeff n = 0
    · simp [hn]
    · rw [integral_smul, (d.isHardyAtom n hn).integral_eq_zero_of_measure_univ_eq_top hμ, smul_zero]
  simp [hterm0]

end AtomicDecomp

end AtomicDecomp

section AtomicNorm

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure X} {q : ℝ≥0∞} {f g : X → E}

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
  le_antisymm ((eAtomicNorm_le (AtomicDecomp.zero q μ)).trans (by simp)) bot_le

@[simp]
theorem eAtomicNorm_neg : eAtomicNorm (-f) q μ = eAtomicNorm f q μ := by
  apply le_antisymm
  · exact le_eAtomicNorm fun d ↦ eAtomicNorm_le d.neg
  · refine le_eAtomicNorm fun d ↦ ?_
    refine (eAtomicNorm_le (d.neg.congrAE (.of_eq (neg_neg f)))).trans_eq ?_
    exact tsum_congr fun n ↦ by rw [AtomicDecomp.congrAE_coeff, AtomicDecomp.neg_coeff]

@[simp]
theorem eAtomicNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : X → E) :
    eAtomicNorm (c • f) q μ = ‖c‖ₑ * eAtomicNorm f q μ := by
  by_cases hc : c = 0
  · simp [hc]
  have hle : ∀ (a : 𝕜) (g : X → E), a ≠ 0 →
      eAtomicNorm (a • g) q μ ≤ ‖a‖ₑ * eAtomicNorm g q μ := by
    intro a g ha
    by_cases hne : Nonempty (AtomicDecomp g q μ)
    · conv_rhs => rw [eAtomicNorm]
      rw [ENNReal.mul_iInf (fun h ↦ absurd h eNorm_ne_top)]
      refine le_iInf fun d ↦ (eAtomicNorm_le (d.smul a)).trans (d.tsum_coeff_smul a).le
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
  exact le_iInf fun d₂ ↦ (eAtomicNorm_le (d₁.add d₂)).trans (d₁.tsum_coeff_add d₂).le

/-- Every `(1, q)`-atom has atomic norm at most `1`. -/
theorem eAtomicNorm_le_one_of_isHardyAtom {a : X → E} (ha : IsHardyAtom a q μ) :
    eAtomicNorm a q μ ≤ 1 := by
  let hd : AtomicDecomp a q μ :=
    (AtomicDecomp.single ha 1).congrAE (.of_eq (by simp))
  refine (eAtomicNorm_le hd).trans_eq ?_
  have h1 : ∑' n, (hd.coeff n : ℝ≥0∞) = ∑' n, ((AtomicDecomp.single ha 1).coeff n : ℝ≥0∞) :=
    tsum_congr fun n ↦ by dsimp only [hd]; rw [AtomicDecomp.congrAE_coeff]
  rw [h1, AtomicDecomp.tsum_coeff_single, ENNReal.coe_one]

/-- Every function satisfies `‖f‖₁ ≤ ‖f‖_{H¹_q}` for `1 ≤ q`. -/
theorem eLpNorm_one_le_eAtomicNorm [OpensMeasurableSpace X] (hq : 1 ≤ q) (f : X → E) :
    eLpNorm f 1 μ ≤ eAtomicNorm f q μ :=
  le_eAtomicNorm fun d ↦ d.eLpNorm_one_le hq

theorem eAtomicNorm_eq_zero_iff [OpensMeasurableSpace X] (hq : 1 ≤ q) :
    eAtomicNorm f q μ = 0 ↔ f =ᵐ[μ] 0 := by
  constructor
  · intro hf
    have h1 : eLpNorm f 1 μ = 0 := le_antisymm ((eLpNorm_one_le_eAtomicNorm hq f).trans hf.le)
      bot_le
    exact (eLpNorm_eq_zero_iff one_ne_zero).1 h1
  · intro hf
    rw [eAtomicNorm_congr_ae hf, eAtomicNorm_zero]

/-- Exponent monotonicity for the atomic norm: `‖f‖_{H¹_{q₂}} ≤ ‖f‖_{H¹_{q₁}}` for
`q₂ ≤ q₁`. -/
theorem eAtomicNorm_mono_exponent [OpensMeasurableSpace X] {q₁ q₂ : ℝ≥0∞} (hq : q₂ ≤ q₁)
    (f : X → E) : eAtomicNorm f q₂ μ ≤ eAtomicNorm f q₁ μ :=
  le_eAtomicNorm fun d ↦ eAtomicNorm_le (d.monoExponent hq)

/-- If `c⁻¹ • f` is a `(1, q)`-atom for some `c > 0`, then `‖f‖_{H¹_q} ≤ c`. -/
theorem eAtomicNorm_le_of_isHardyAtom_inv_smul {c : ℝ} (hc : 0 < c)
    (ha : IsHardyAtom (c⁻¹ • f) q μ) : eAtomicNorm f q μ ≤ ENNReal.ofReal c := by
  rw [← smul_inv_smul₀ hc.ne' f, eAtomicNorm_smul]
  calc ‖c‖ₑ * eAtomicNorm (c⁻¹ • f) q μ
      ≤ ‖c‖ₑ * 1 := by gcongr; exact eAtomicNorm_le_one_of_isHardyAtom ha
    _ = ENNReal.ofReal c := by rw [mul_one, Real.eNorm_eq_ofReal hc.le]

/-- Every `f ∈ L^q(μ)` supported a.e. on a finite-measure ball `B` with `∫ f ∂μ = 0` satisfies
`‖f‖_{H¹_q} ≤ μ(B)^(1 - 1/q) * ‖f‖_q`. -/
theorem eAtomicNorm_le_of_support_ball
    {x : X} {r : ℝ} (hμ : μ (ball x r) < ∞)
    (hf : MemLp f q μ) (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → f y = 0)
    (hmean : ∫ y, f y ∂μ = 0) :
    eAtomicNorm f q μ ≤ μ (ball x r) ^ (1 - 1 / q.toReal) * eLpNorm f q μ := by
  by_cases hμ0 : μ (ball x r) = 0
  · rw [eAtomicNorm_congr_ae (ae_eq_zero_of_measure_ball_eq_zero hμ0 hsupp), eAtomicNorm_zero]
    exact bot_le
  have hr : 0 < r := by
    by_contra! hle
    exact hμ0 (by simp [ball_eq_empty.2 hle])
  by_cases hq0 : q = 0
  · subst hq0
    refine (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le).trans_le bot_le
    have hatom : IsHardyAtom ((ε : ℝ)⁻¹ • f) 0 μ :=
      IsHardyAtom.inv_smul_of_memLp_ball hr hμ hf hsupp hmean (NNReal.coe_pos.2 hε)
        (by rw [eLpNorm_exponent_zero]; exacts [bot_le, hf.aestronglyMeasurable])
    rw [bot_eq_zero, zero_add]
    exact (eAtomicNorm_le_of_isHardyAtom_inv_smul (NNReal.coe_pos.2 hε) hatom).trans_eq
      ENNReal.ofReal_coe_nnreal
  by_cases hfn : eLpNorm f q μ = 0
  · rw [eAtomicNorm_congr_ae ((eLpNorm_eq_zero_iff hq0).1 hfn), eAtomicNorm_zero]
    exact bot_le
  set C : ℝ≥0∞ := μ (ball x r) ^ (1 - 1 / q.toReal) * eLpNorm f q μ
  have hC_pos : 0 < C :=
    ENNReal.mul_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 hμ0) hμ.ne).ne' hfn
  have hC_lt : C < ∞ :=
    ENNReal.mul_lt_top
      (lt_top_iff_ne_top.2 (by simp [ENNReal.rpow_eq_top_iff, hμ0, hμ.ne]))
      ((memLp_iff_eLpNorm_of_pos (pos_iff_ne_zero.2 hq0)).1 hf)
  have hc_pos : 0 < C.toReal := ENNReal.toReal_pos hC_pos.ne' hC_lt.ne
  have hbound : eLpNorm f q μ ≤ ENNReal.ofReal C.toReal * μ (ball x r) ^ (1 / q.toReal - 1) := by
    rw [ENNReal.ofReal_toReal hC_lt.ne]
    dsimp only [C]
    rw [mul_right_comm, ← ENNReal.rpow_add _ _ hμ0 hμ.ne]
    have hexp : (1 - 1 / q.toReal) + (1 / q.toReal - 1) = 0 := by ring
    rw [hexp, ENNReal.rpow_zero, one_mul]
  have hatom : IsHardyAtom (C.toReal⁻¹ • f) q μ :=
    IsHardyAtom.inv_smul_of_memLp_ball hr hμ hf hsupp hmean hc_pos hbound
  exact (eAtomicNorm_le_of_isHardyAtom_inv_smul hc_pos hatom).trans_eq
    (ENNReal.ofReal_toReal hC_lt.ne)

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
  have hatom : IsHardyAtom (C.toReal⁻¹ • fun _ : X ↦ c) q μ := by
    refine IsHardyAtom.of_const (c := C.toReal⁻¹ • c) hμ Filter.EventuallyEq.rfl ?_
    rw [eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 hc_pos.le),
      ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_toReal hC_lt.ne, mul_assoc]
    exact (ENNReal.inv_mul_cancel hC_pos.ne' hC_lt.ne).le
  exact (eAtomicNorm_le_of_isHardyAtom_inv_smul hc_pos hatom).trans_eq
    (ENNReal.ofReal_toReal hC_lt.ne)

/-- When `μ(univ) = ∞`, every function with finite atomic norm has integral `0`. -/
theorem integral_eq_zero_of_eAtomicNorm_ne_top [OpensMeasurableSpace X]
    (hq : 1 ≤ q) (hμ : μ univ = ∞) (hf : eAtomicNorm f q μ ≠ ∞) : ∫ x, f x ∂μ = 0 := by
  obtain ⟨d, _⟩ := exists_atomicDecomp_lt hf.lt_top
  exact d.integral_eq_zero_of_measure_univ_eq_top hq hμ

end AtomicNorm

section MemAtomicHardy

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure X} {q : ℝ≥0∞} {f g : X → E}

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
  ⟨hf.1.congr hfg, (eAtomicNorm_congr_ae hfg).symm ▸ hf.2⟩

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

/-- A function with an atomic decomposition `d` belongs to `H¹_q(X)`. -/
theorem MemAtomicHardy.of_atomicDecomp (d : AtomicDecomp f q μ) : MemAtomicHardy f q μ := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N x ↦ ∑ n ∈ Finset.range N, (d.coeff n : ℝ) • d.atom n x)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ ?_)
    (d.ae_hasSum.mono fun x hx ↦ hx.tendsto_sum_nat), (eAtomicNorm_le d).trans_lt ?_⟩
  · by_cases hn : d.coeff n = 0
    · simp only [d.atom_eq_zero n hn, Pi.zero_apply, smul_zero]
      exact aestronglyMeasurable_const
    · exact (d.isHardyAtom n hn).aestronglyMeasurable.const_smul _
  · rw [← ENNReal.coe_tsum d.summable_coeff]
    exact ENNReal.coe_lt_top

/-- Every `f ∈ L^q(μ)` supported a.e. on a finite-measure ball with `∫ f ∂μ = 0` belongs to
`H¹_q(X)`. -/
theorem MemAtomicHardy.of_support_ball {x : X} {r : ℝ} (hμ : μ (ball x r) < ∞)
    (hf : MemLp f q μ) (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → f y = 0)
    (hmean : ∫ y, f y ∂μ = 0) : MemAtomicHardy f q μ := by
  by_cases hμ0 : μ (ball x r) = 0
  · exact MemAtomicHardy.zero.congr_ae (ae_eq_zero_of_measure_ball_eq_zero hμ0 hsupp).symm
  exact ⟨hf.aestronglyMeasurable, (eAtomicNorm_le_of_support_ball hμ hf hsupp hmean).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_ne_zero hμ0 hμ.ne).lt_top hf.eLpNorm_lt_top)⟩

theorem MemAtomicHardy.const (hμ : μ univ < ∞) (c : E) :
    MemAtomicHardy (fun _ ↦ c) q μ :=
  ⟨aestronglyMeasurable_const,
    (eAtomicNorm_const_le hμ c).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hμ)⟩

theorem MemAtomicHardy.integral_eq_zero_of_measure_univ_eq_top [OpensMeasurableSpace X]
    (hq : 1 ≤ q) (hμ : μ univ = ∞) (hf : MemAtomicHardy f q μ) :
    ∫ x, f x ∂μ = 0 :=
  integral_eq_zero_of_eAtomicNorm_ne_top hq hμ hf.eAtomicNorm_ne_top

end MemAtomicHardy

end TauCeti
