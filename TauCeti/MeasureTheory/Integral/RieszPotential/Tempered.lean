/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Tempered measures and the tail condition for Riesz potentials

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `ν`, and let
`0 < α ≤ n`. A measure `μ` on `E` is **`α`-tempered** (`TauCeti.IsRieszTempered α μ`) when
`∫_{‖y‖ > 1} ‖y‖ ^ (α - n) dμ(y) < ∞`. This is the condition at infinity under which the Riesz
potential `U^μ_α(x) = ∫ ‖x - y‖ ^ (α - n) dμ(y)` of `μ` is not identically `∞`: for a locally finite
measure `μ` the following are equivalent (`TauCeti.tfae_rieszPotential_lt_top`):

* `U^μ_α < ∞` at `ν`-almost every point;
* `U^μ_α < ∞` at some point;
* `U^μ_α` is locally integrable for `ν`;
* `μ` is `α`-tempered.

So a potential which is finite at a single point is finite almost everywhere and locally
integrable. Finite measures are `α`-tempered (`TauCeti.IsRieszTempered.of_isFiniteMeasure`).
Local finiteness of `μ` is also necessary for the potential to be finite somewhere
(`TauCeti.isLocallyFiniteMeasure_of_rieszPotential_lt_top`).

The kernel near the pole is handled by the local integrability of `‖·‖ ^ (α - n)`, and the kernel
far from the pole by the comparisons `‖y‖ ≤ 2 ‖x - y‖` for `‖x‖ ≤ R < 2 R < ‖y‖` and
`‖x - y‖ ≤ (‖x‖ + 1) ‖y‖` for `1 ≤ ‖y‖`.

## Main declarations

* `TauCeti.IsRieszTempered`: `α`-tempered measures.
* `TauCeti.isRieszTempered_of_rieszPotential_lt_top`: a measure whose potential is finite at one
  point is `α`-tempered.
* `TauCeti.isLocallyFiniteMeasure_of_rieszPotential_lt_top`: such a measure is locally finite.
* `TauCeti.isRieszTempered_iff_lintegral_one_add_norm_rpow_lt_top`: a locally finite measure is
  `α`-tempered when the weight `(1 + ‖y‖) ^ (α - n)` is integrable against it.
* `TauCeti.IsRieszTempered.locallyIntegrable_rieszPotential`,
  `TauCeti.IsRieszTempered.ae_rieszPotential_lt_top`: the potential of a locally finite
  `α`-tempered measure is locally integrable, hence finite almost everywhere.
* `TauCeti.tfae_rieszPotential_lt_top`: the four conditions above are equivalent.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §3, No. 7, (1.3.10), p. 61.
-/

public section

namespace TauCeti

open MeasureTheory Metric Module Set Filter
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- A measure `μ` is **`α`-tempered** when `∫_{‖y‖ > 1} ‖y‖ ^ (α - n) dμ(y) < ∞`, where
`n = finrank ℝ E` (Landkof, (1.3.10), p. 61). For a locally finite measure and `0 < α ≤ n`, this
is exactly the condition for its Riesz potential not to be identically `∞`
(`TauCeti.tfae_rieszPotential_lt_top`). Finite measures are `α`-tempered for `α ≤ n`. -/
def IsRieszTempered (α : ℝ) (μ : Measure E) : Prop :=
  ∫⁻ y in {y : E | 1 < ‖y‖}, ‖y‖ₑ ^ (α - finrank ℝ E) ∂μ < ∞

variable {α : ℝ} {μ μ' : Measure E}

/-- Unfolding `TauCeti.IsRieszTempered`. -/
theorem isRieszTempered_iff :
    IsRieszTempered α μ ↔ ∫⁻ y in {y : E | 1 < ‖y‖}, ‖y‖ₑ ^ (α - finrank ℝ E) ∂μ < ∞ :=
  Iff.rfl

/-- The zero measure is `α`-tempered. -/
@[simp]
theorem isRieszTempered_zero (α : ℝ) : IsRieszTempered α (0 : Measure E) := by
  simp [isRieszTempered_iff]

/-- A measure below an `α`-tempered measure is `α`-tempered. -/
theorem IsRieszTempered.mono (h : IsRieszTempered α μ') (hμ : μ ≤ μ') : IsRieszTempered α μ :=
  (lintegral_mono' (Measure.restrict_mono subset_rfl hμ) le_rfl).trans_lt h

/-- The sum of two `α`-tempered measures is `α`-tempered. -/
theorem IsRieszTempered.add (h : IsRieszTempered α μ) (h' : IsRieszTempered α μ') :
    IsRieszTempered α (μ + μ') := by
  rw [isRieszTempered_iff, Measure.restrict_add, lintegral_add_measure]
  exact ENNReal.add_lt_top.2 ⟨h, h'⟩

/-- A finite multiple of an `α`-tempered measure is `α`-tempered. -/
theorem IsRieszTempered.smul (h : IsRieszTempered α μ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsRieszTempered α (c • μ) := by
  rw [isRieszTempered_iff, Measure.restrict_smul, lintegral_smul_measure]
  exact ENNReal.mul_lt_top hc.lt_top h

/-- A finite measure is `α`-tempered for `α ≤ n`: the kernel is at most `1` off the unit ball. -/
theorem IsRieszTempered.of_isFiniteMeasure [BorelSpace E] (hαn : α ≤ finrank ℝ E)
    (μ : Measure E) [IsFiniteMeasure μ] : IsRieszTempered α μ := by
  have hS : MeasurableSet {y : E | 1 < ‖y‖} := measurableSet_lt measurable_const measurable_norm
  rw [isRieszTempered_iff]
  calc ∫⁻ y in {y : E | 1 < ‖y‖}, ‖y‖ₑ ^ (α - finrank ℝ E) ∂μ
      ≤ ∫⁻ _ in {y : E | 1 < ‖y‖}, 1 ∂μ := setLIntegral_mono' hS fun y hy ↦ by
        have hy1 : 1 ≤ ‖y‖ₑ := by
          rw [← ofReal_norm]
          exact ENNReal.one_le_ofReal.2 (le_of_lt hy)
        simpa using ENNReal.rpow_le_rpow_of_nonpos hy1 (sub_nonpos.2 hαn)
    _ < ∞ := by simp

/-- **A potential finite at one point comes from a tempered measure.** If the Riesz potential of
`μ` of order `α ≤ n` is finite at some point, then `μ` is `α`-tempered. Unlike the converse
(`TauCeti.IsRieszTempered.ae_rieszPotential_lt_top`), this needs neither local finiteness of `μ`
nor `0 < α`. -/
theorem isRieszTempered_of_rieszPotential_lt_top [BorelSpace E] (hαn : α ≤ finrank ℝ E) {x : E}
    (hx : rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x < ∞) : IsRieszTempered α μ := by
  have hS : MeasurableSet {y : E | 1 < ‖y‖} := measurableSet_lt measurable_const measurable_norm
  have hs : α - finrank ℝ E ≤ 0 := sub_nonpos.2 hαn
  set c : ℝ≥0∞ := ‖x‖ₑ + 1
  have hc₀ : c ≠ 0 := by simp [c]
  have hc : c ≠ ∞ := by simp [c]
  have hkernel (y : E) (hy : y ∈ {y : E | 1 < ‖y‖}) :
      ‖y‖ₑ ^ (α - finrank ℝ E) ≤ c ^ (-(α - finrank ℝ E)) * ‖x - y‖ₑ ^ (α - finrank ℝ E) := by
    refine ENNReal.rpow_le_rpow_neg_mul_of_le_mul hc₀ hc ?_ hs
    have hy1 : 1 ≤ ‖y‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.one_le_ofReal.2 (le_of_lt hy)
    calc ‖x - y‖ₑ ≤ ‖x‖ₑ + ‖y‖ₑ := eNorm_sub_le
      _ ≤ ‖x‖ₑ * ‖y‖ₑ + ‖y‖ₑ := by gcongr; exact le_mul_of_one_le_right' hy1
      _ = c * ‖y‖ₑ := by rw [add_mul, one_mul]
  rw [isRieszTempered_iff]
  calc ∫⁻ y in {y : E | 1 < ‖y‖}, ‖y‖ₑ ^ (α - finrank ℝ E) ∂μ
      ≤ ∫⁻ y in {y : E | 1 < ‖y‖}, c ^ (-(α - finrank ℝ E)) * ‖x - y‖ₑ ^ (α - finrank ℝ E) ∂μ :=
        setLIntegral_mono' hS hkernel
    _ ≤ ∫⁻ y, c ^ (-(α - finrank ℝ E)) * ‖x - y‖ₑ ^ (α - finrank ℝ E) ∂μ :=
        setLIntegral_le_lintegral _ _
    _ = c ^ (-(α - finrank ℝ E)) * rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (neg_nonneg.2 hs) hc)]
        simp [rieszPotential_def]
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (neg_nonneg.2 hs) hc) hx

/-- **A potential finite at one point comes from a locally finite measure.** If the Riesz potential
of `μ` of order `α ≤ n` is finite at some point `x`, then `μ` is finite on every ball about `x`,
where the kernel is bounded below, and so it is locally finite. -/
theorem isLocallyFiniteMeasure_of_rieszPotential_lt_top [BorelSpace E] (hαn : α ≤ finrank ℝ E)
    {x : E} (hx : rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x < ∞) :
    IsLocallyFiniteMeasure μ := by
  refine μ.isLocallyFiniteMeasure_of_measure_closedBall_lt_top (x₀ := x) fun r hr ↦ ?_
  have hc : ENNReal.ofReal r ^ (α - finrank ℝ E) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr) ENNReal.ofReal_ne_top).ne'
  have hsub : closedBall x r ⊆
      {y | ENNReal.ofReal r ^ (α - finrank ℝ E) ≤ ‖x - y‖ₑ ^ (α - finrank ℝ E)} := fun y hy ↦ by
    refine ENNReal.rpow_le_rpow_of_nonpos ?_ (sub_nonpos.2 hαn)
    rw [← eDist_eq_eNorm_sub, edist_comm, edist_dist]
    exact ENNReal.ofReal_le_ofReal hy
  have hk : Measurable fun y : E ↦ ‖x - y‖ₑ ^ (α - finrank ℝ E) := by fun_prop
  simp only [rieszPotential_def, eNorm_one, mul_one] at hx
  exact (measure_mono hsub).trans_lt
    (ENNReal.lt_top_of_mul_ne_top_right ((mul_meas_ge_le_lintegral hk _).trans_lt hx).ne hc)

/-- For `α ≤ n`, a locally finite measure is `α`-tempered if and only if the weight
`(1 + ‖y‖) ^ (α - n)` has finite integral. -/
theorem isRieszTempered_iff_lintegral_one_add_norm_rpow_lt_top [BorelSpace E] [ProperSpace E]
    [IsLocallyFiniteMeasure μ] (hαn : α ≤ finrank ℝ E) :
    IsRieszTempered α μ ↔
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (α - finrank ℝ E)) ∂μ < ∞ := by
  have hS : MeasurableSet {y : E | 1 < ‖y‖} := measurableSet_lt measurable_const measurable_norm
  have hs : α - finrank ℝ E ≤ 0 := sub_nonpos.2 hαn
  rw [isRieszTempered_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← lintegral_add_compl _ hS]
    refine ENNReal.add_lt_top.2 ⟨(setLIntegral_mono' hS fun y hy ↦ ?_).trans_lt h, ?_⟩
    · have hy₀ : 0 < ‖y‖ := one_pos.trans hy
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy₀]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hy₀ (by linarith) hs)
    · have hball : {y : E | 1 < ‖y‖}ᶜ = closedBall 0 1 := by ext; simp
      rw [hball]
      refine (setLIntegral_mono' (g := fun _ ↦ 1) measurableSet_closedBall fun y _ ↦ ?_).trans_lt ?_
      · exact ENNReal.ofReal_le_one.2
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) hs)
      · simpa using (isCompact_closedBall (0 : E) 1).measure_lt_top
  · have h2 : (2 : ℝ≥0∞) ^ (-(α - finrank ℝ E)) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (neg_nonneg.2 hs) ENNReal.ofNat_ne_top
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top h2.lt_top h)
    rw [← lintegral_const_mul' _ _ h2]
    refine (setLIntegral_mono' hS fun y hy ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    have hy₁ : 1 < ‖y‖ := hy
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
    refine ENNReal.rpow_le_rpow_neg_mul_of_le_mul two_ne_zero ENNReal.ofNat_ne_top ?_ hs
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by linarith)

omit [NormedSpace ℝ E] in
/-- For `‖x‖ ≤ R` and a nonpositive exponent `s`, the masses of `μ` outside the closed ball of
radius `2 R + 1` about the origin contribute at most `2 ^ (-s)` times the tail integral
`∫_{‖y‖ > 1} ‖y‖ ^ s dμ(y)` to `∫ ‖x - y‖ ^ s dμ(y)`, since `‖y‖ ≤ 2 ‖x - y‖` there. -/
private theorem setLIntegral_compl_closedBall_enorm_sub_rpow_le [BorelSpace E] {s R : ℝ}
    (hs : s ≤ 0) {x : E} (hx : x ∈ closedBall (0 : E) R) :
    ∫⁻ y in (closedBall (0 : E) (2 * R + 1))ᶜ, ‖x - y‖ₑ ^ s ∂μ ≤
      2 ^ (-s) * ∫⁻ y in {y : E | 1 < ‖y‖}, ‖y‖ₑ ^ s ∂μ := by
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (neg_nonneg.2 hs)
    ENNReal.ofNat_ne_top)]
  rw [mem_closedBall, dist_eq_norm, sub_zero] at hx
  refine (setLIntegral_mono' measurableSet_closedBall.compl fun y hy ↦ ?_).trans
    (lintegral_mono_set fun y hy ↦ ?_)
  · refine ENNReal.rpow_le_rpow_neg_mul_of_le_mul two_ne_zero ENNReal.ofNat_ne_top ?_ hs
    have hy' : 2 * R + 1 < ‖y‖ := by simpa using hy
    have hxy : ‖y‖ ≤ 2 * ‖x - y‖ := by
      have := norm_sub_norm_le y x
      rw [norm_sub_rev y x] at this
      linarith
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal hxy
  · have hy' : 2 * R + 1 < ‖y‖ := by simpa using hy
    rw [mem_ofPred_eq]
    linarith [norm_nonneg x]

section LocallyFinite

variable [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]

/-- The Riesz potential of an `α`-tempered locally finite measure, `0 < α ≤ n`, has finite
integral over every closed ball about the origin. The masses near the ball contribute through the
local integrability of the kernel, and those far away through the tail integral. -/
private theorem setLIntegral_closedBall_rieszPotential_lt_top [IsLocallyFiniteMeasure μ]
    (hα : 0 < α) (hαn : α ≤ finrank ℝ E) (h : IsRieszTempered α μ) (R : ℝ) :
    ∫⁻ x in closedBall 0 R, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x ∂ν < ∞ := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by exact_mod_cast hα.trans_le hαn)
  set s : ℝ := α - finrank ℝ E with hs_def
  have hs : s ≤ 0 := sub_nonpos.2 hαn
  have hsn : -(finrank ℝ E : ℝ) < s := by rw [hs_def]; linarith
  set A : Set E := closedBall 0 (2 * R + 1)
  have hA : MeasurableSet A := measurableSet_closedBall
  have hk : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ s := measurable_enorm_sub_rpow s
  have hsplit (x : E) : rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x =
      ∫⁻ y in A, ‖x - y‖ₑ ^ s ∂μ + ∫⁻ y in Aᶜ, ‖x - y‖ₑ ^ s ∂μ := by
    simp only [rieszPotential_def, eNorm_one, mul_one]
    exact (lintegral_add_compl _ hA).symm
  simp_rw [hsplit]
  rw [lintegral_add_left (hk.lintegral_prod_right' (ν := μ.restrict A))]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · -- Near part: every point of `A` is within `3 R + 1` of every point of the ball.
    have hAP : ∀ y ∈ A, closedBall (0 : E) R ⊆ closedBall y (3 * R + 1) := by
      intro y hy p hp
      rw [mem_closedBall, dist_eq_norm] at hp ⊢
      rw [mem_closedBall, dist_eq_norm, sub_zero] at hy
      rw [sub_zero] at hp
      calc ‖p - y‖ ≤ ‖p‖ + ‖y‖ := norm_sub_le p y
        _ ≤ 3 * R + 1 := by linarith
    have hnear := lintegral_setLIntegral_enorm_sub_rpow_le (mu := ν) hsn μ hAP
    simp_rw [eNorm_sub_rev _ (_ : E)] at hnear
    refine hnear.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact (isCompact_closedBall _ _).measure_lt_top
  · -- Far part: the kernel is at most `2 ^ (-s)` times the tail kernel.
    refine (setLIntegral_mono' measurableSet_closedBall fun x hx ↦
      setLIntegral_compl_closedBall_enorm_sub_rpow_le hs hx).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (neg_nonneg.2 hs) ENNReal.ofNat_ne_top) h)
      measure_closedBall_lt_top

/-- **The potential of a tempered measure is locally integrable.** For `0 < α ≤ n`, the Riesz
potential of a locally finite `α`-tempered measure is locally integrable for every additive Haar
measure (Landkof, (1.3.10), p. 61). -/
theorem IsRieszTempered.locallyIntegrable_rieszPotential [IsLocallyFiniteMeasure μ]
    (h : IsRieszTempered α μ) (hα : 0 < α) (hαn : α ≤ finrank ℝ E) :
    LocallyIntegrable (rieszPotential μ α (fun _ : E ↦ (1 : ℝ))) ν := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by exact_mod_cast hα.trans_le hαn)
  intro x
  refine ⟨closedBall 0 (‖x‖ + 1), closedBall_mem_nhds_of_mem (by simp), ?_⟩
  refine ⟨(measurable_rieszPotential aemeasurable_const).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simpa only [eNorm_eq_self] using
    setLIntegral_closedBall_rieszPotential_lt_top (ν := ν) hα hαn h (‖x‖ + 1)

/-- **The potential of a tempered measure is finite almost everywhere.** For `0 < α ≤ n`, the
Riesz potential of a locally finite `α`-tempered measure is finite at almost every point for every
additive Haar measure (Landkof, (1.3.10), p. 61). -/
theorem IsRieszTempered.ae_rieszPotential_lt_top [IsLocallyFiniteMeasure μ]
    (h : IsRieszTempered α μ) (hα : 0 < α) (hαn : α ≤ finrank ℝ E) :
    ∀ᵐ x ∂ν, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x < ∞ := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by exact_mod_cast hα.trans_le hαn)
  have hball (k : ℕ) : ∀ᵐ x ∂ν, x ∈ closedBall (0 : E) k →
      rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x < ∞ :=
    (ae_restrict_iff' measurableSet_closedBall).1 <|
      ae_lt_top (measurable_rieszPotential aemeasurable_const)
        (setLIntegral_closedBall_rieszPotential_lt_top hα hαn h k).ne
  filter_upwards [ae_all_iff.2 hball] with x hx
  obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
  exact hx k (mem_closedBall_zero_iff.2 hk)

/-- **The tail condition** (Landkof, (1.3.10), p. 61). For a locally finite measure `μ`, an
additive Haar measure `ν` and `0 < α ≤ n`, the following are equivalent:
1. the Riesz potential `U^μ_α` is finite `ν`-almost everywhere;
2. `U^μ_α` is finite at some point;
3. `U^μ_α` is locally integrable for `ν`;
4. `μ` is `α`-tempered. -/
theorem tfae_rieszPotential_lt_top [IsLocallyFiniteMeasure μ] (hα : 0 < α)
    (hαn : α ≤ finrank ℝ E) :
    List.TFAE [∀ᵐ x ∂ν, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x < ∞,
      ∃ x, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x < ∞,
      LocallyIntegrable (rieszPotential μ α (fun _ : E ↦ (1 : ℝ))) ν,
      IsRieszTempered α μ] := by
  tfae_have 4 → 1 := fun h ↦ h.ae_rieszPotential_lt_top hα hαn
  tfae_have 4 → 3 := fun h ↦ h.locallyIntegrable_rieszPotential hα hαn
  tfae_have 1 → 2 := fun h ↦ h.exists
  tfae_have 2 → 4 := fun ⟨x, hx⟩ ↦ isRieszTempered_of_rieszPotential_lt_top hαn hx
  tfae_have 3 → 2 := fun h ↦ by
    have : FiniteDimensional ℝ E := .of_finrank_pos (by exact_mod_cast hα.trans_le hαn)
    have hint := h.integrableOn_isCompact (isCompact_closedBall (0 : E) 1)
    have hne : (ν.restrict (closedBall (0 : E) 1)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      exact (measure_closedBall_pos ν 0 one_pos).ne'
    have hae : ∀ᵐ x ∂ν.restrict (closedBall (0 : E) 1),
        rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x < ∞ := by
      refine ae_lt_top (measurable_rieszPotential aemeasurable_const) ?_
      simpa only [hasFiniteIntegral_iff_eNorm, eNorm_eq_self] using hint.2.ne
    have : (ae (ν.restrict (closedBall (0 : E) 1))).NeBot := ae_neBot.2 hne
    exact hae.exists
  tfae_finish

/-- **The tail condition** (Landkof, (1.3.10), p. 61): for `0 < α ≤ n`, the Riesz potential of a
locally finite measure `μ` is finite almost everywhere for an additive Haar measure if and only if
`μ` is `α`-tempered. -/
theorem ae_rieszPotential_lt_top_iff [IsLocallyFiniteMeasure μ] (hα : 0 < α)
    (hαn : α ≤ finrank ℝ E) :
    (∀ᵐ x ∂ν, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x < ∞) ↔ IsRieszTempered α μ :=
  (tfae_rieszPotential_lt_top hα hαn).out 1 4

/-- For `0 < α ≤ n`, the Riesz potential of a locally finite measure `μ` is finite at some point
if and only if `μ` is `α`-tempered. -/
theorem exists_rieszPotential_lt_top_iff [IsLocallyFiniteMeasure μ] (hα : 0 < α)
    (hαn : α ≤ finrank ℝ E) :
    (∃ x, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x < ∞) ↔ IsRieszTempered α μ := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by exact_mod_cast hα.trans_le hαn)
  exact (tfae_rieszPotential_lt_top (ν := Measure.addHaar) hα hαn).out 2 4

/-- For `0 < α ≤ n`, the Riesz potential of a locally finite measure `μ` is locally integrable
for an additive Haar measure if and only if `μ` is `α`-tempered. -/
theorem locallyIntegrable_rieszPotential_iff [IsLocallyFiniteMeasure μ] (hα : 0 < α)
    (hαn : α ≤ finrank ℝ E) :
    LocallyIntegrable (rieszPotential μ α (fun _ : E ↦ (1 : ℝ))) ν ↔ IsRieszTempered α μ :=
  (tfae_rieszPotential_lt_top hα hαn).out 3 4

end LocallyFinite

end TauCeti
