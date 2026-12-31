/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.CountableMeasures
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Process.SimpleProcess.Density

/-!
# Approximation by simple processes for countably many measures

Let `𝓕` be a filtration indexed by a linear order `ι` with a least element and a countable cofinal
sequence, and let `ν k` be countably many finite measures on `ι × Ω`. A strongly predictable process
`V` which is in `Lᵖ(ν k)` for every `k`, `1 ≤ p < ∞`, is approximated by a single sequence of simple
processes `W n` in all the spaces `Lᵖ(ν k)`, at any prescribed rate: `‖W n - V‖ ≤ C k * ε n` in
`Lᵖ(ν k)`, with a constant depending on `k` but not on `n`.

This is the approximation used to construct a stochastic integral `∫ V dX` of a process `V` which is
square-integrable only locally. The measures `ν k` then control the integral up to the `k`-th time
of a localizing sequence, and one sequence of simple processes serves all these times.

## Main statements

* `TauCeti.SimpleProcess.exists_seq_forall_eLpNorm_sub_le`: approximation at a prescribed rate in
  all the spaces `Lᵖ(ν k)`.
* `TauCeti.SimpleProcess.exists_seq_forall_eLpNorm_sub_le_of_norm_le`: the same for a sequence of
  bounded predictable processes `V n`, each of which is approximated by `W n`.
* `MeasureTheory.IsStronglyPredictable.exists_seq_simpleProcess_forall_lintegral_sub_le`: the case
  `p = 2`, with the integrals `∫ ‖W n - V‖² dν k`.
* `TauCeti.SimpleProcess.exists_seq_forall_tsum_eLpNorm_sub_ne_top`: approximation with summable
  errors.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.1,
  Lemma 1.

## Provenance

The approximation by one sequence for a weighted sum of the measures is adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Construction.lean` by Rémy Degenne, declaration `exists_isApproxSeq`. There
the exponent is `2` and the measures are those of a control process.
-/

public section

open MeasureTheory Filter Function
open scoped ENNReal

namespace TauCeti.SimpleProcess

variable {ι Ω E κ : Type*} [LinearOrder ι] [OrderBot ι] [(atTop : Filter ι).IsCountablyGenerated]
  [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
  {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝓕 : Filtration ι mΩ} [Countable κ] {ν : κ → Measure (ι × Ω)} [∀ k, IsFiniteMeasure (ν k)]
  {V : ι → Ω → E}

omit [Countable κ] [∀ k, IsFiniteMeasure (ν k)] in
/-- Simple processes `W n` which approximate `V n` in `Lᵖ(μ)` at the rate `ε`, for a finite measure
`μ`, do so in `Lᵖ(ν)` for every measure `ν` which is at most a multiple of `μ`. -/
private theorem exists_seq_forall_eLpNorm_sub_le_of_le_smul {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    (hp : p ≠ ∞) {μ : Measure (ι × Ω)} [IsFiniteMeasure μ] {V : ℕ → ι → Ω → E}
    (hV : ∀ n, IsStronglyPredictable 𝓕 (V n)) (hVμ : ∀ n, MemLp (uncurry (V n)) p μ)
    (hle : ∀ k, ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ν k ≤ c • μ) {ε : ℕ → ℝ≥0∞} (hε : ∀ n, ε n ≠ 0) :
    ∃ W : ℕ → SimpleProcess E 𝓕, ∀ k, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ n, eLpNorm (uncurry ⇑(W n) - uncurry (V n)) p (ν k) ≤ C * ε n := by
  choose W hW using fun n ↦ exists_eLpNorm_sub_lt hp_one hp (hV n) (hVμ n) (hε n)
  refine ⟨W, fun k ↦ ?_⟩
  obtain ⟨c, hc, hck⟩ := hle k
  refine ⟨c ^ (1 / p).toReal, ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc, fun n ↦ ?_⟩
  rw [eLpNorm_sub_comm]
  exact (eLpNorm_le_of_measure_le_smul hck).trans (mul_le_mul_right (hW n).le _)

/-- **Approximation for countably many measures.** A strongly predictable process `V` which is in
`Lᵖ(ν k)` for countably many finite measures `ν k`, `1 ≤ p < ∞`, is approximated by a sequence of
simple processes in all the spaces `Lᵖ(ν k)`, at any prescribed rate `ε`. -/
theorem exists_seq_forall_eLpNorm_sub_le {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp : p ≠ ∞)
    (hV : IsStronglyPredictable 𝓕 V) (hV_mem : ∀ k, MemLp (uncurry V) p (ν k)) {ε : ℕ → ℝ≥0∞}
    (hε : ∀ n, ε n ≠ 0) :
    ∃ W : ℕ → SimpleProcess E 𝓕, ∀ k, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ n, eLpNorm (uncurry ⇑(W n) - uncurry V) p (ν k) ≤ C * ε n := by
  obtain ⟨μ, hμ, hVμ, hle⟩ := exists_isFiniteMeasure_memLp_forall_le_smul hp hV_mem
  exact exists_seq_forall_eLpNorm_sub_le_of_le_smul hp_one hp (fun _ ↦ hV) (fun _ ↦ hVμ) hle hε

/-- **Approximation of a sequence of bounded processes for countably many measures.** Bounded
strongly predictable processes `V n` are approximated by simple processes `W n` in all the spaces
`Lᵖ(ν k)`, `1 ≤ p < ∞`, for countably many finite measures `ν k`, at any prescribed rate `ε`. The
bounds of the processes `V n` need not be uniform in `n`. -/
theorem exists_seq_forall_eLpNorm_sub_le_of_norm_le {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp : p ≠ ∞)
    {V : ℕ → ι → Ω → E} (hV : ∀ n, IsStronglyPredictable 𝓕 (V n))
    (hV_le : ∀ n, ∃ C : ℝ, ∀ t ω, ‖V n t ω‖ ≤ C) {ε : ℕ → ℝ≥0∞} (hε : ∀ n, ε n ≠ 0) :
    ∃ W : ℕ → SimpleProcess E 𝓕, ∀ k, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ n, eLpNorm (uncurry ⇑(W n) - uncurry (V n)) p (ν k) ≤ C * ε n := by
  -- one finite measure dominates the measures `ν k` up to constants
  obtain ⟨μ, hμ, -, hle⟩ :=
    exists_isFiniteMeasure_memLp_forall_le_smul hp (ν := ν) (f := fun _ ↦ (0 : ℝ)) fun _ ↦ .zero
  have hVμ (n : ℕ) : MemLp (uncurry (V n)) p μ :=
    let ⟨C, hC⟩ := hV_le n
    .of_bound ((hV n).stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).aestronglyMeasurable C
      (ae_of_all _ fun q ↦ hC q.1 q.2)
  exact exists_seq_forall_eLpNorm_sub_le_of_le_smul hp_one hp hV hVμ hle hε

/-- A strongly predictable process `V` with `∫ ‖V‖² dν k < ∞` for countably many finite measures
`ν k` is approximated by a sequence of simple processes `W n` such that `∫ ‖W n - V‖² dν k` is at
most `C k * ε n` for every `k` and `n`, with finite constants `C k`, for any prescribed positive
sequence `ε`. In particular these integrals tend to zero for every `k` if `ε` does. -/
theorem _root_.MeasureTheory.IsStronglyPredictable.exists_seq_simpleProcess_forall_lintegral_sub_le
    (hV : IsStronglyPredictable 𝓕 V)
    (hV_lt : ∀ k, ∫⁻ q, ‖V q.1 q.2‖ₑ ^ 2 ∂ν k < ∞) {ε : ℕ → ℝ≥0∞} (hε : ∀ n, ε n ≠ 0) :
    ∃ W : ℕ → SimpleProcess E 𝓕, ∀ k, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ n, ∫⁻ q, ‖W n q.1 q.2 - V q.1 q.2‖ₑ ^ 2 ∂ν k ≤ C * ε n := by
  have hVm (k : κ) : AEStronglyMeasurable (uncurry V) (ν k) :=
    (hV.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod).aestronglyMeasurable
  obtain ⟨W, hW⟩ := exists_seq_forall_eLpNorm_sub_le (ν := ν) (ε := fun n ↦ ε n ^ ((2 : ℕ)⁻¹ : ℝ))
    one_le_two ENNReal.ofNat_ne_top hV
    (fun k ↦ (hVm k).memLp_two_iff_lintegral_enorm_sq_lt_top.2 (hV_lt k)) (by simp [hε])
  refine ⟨W, fun k ↦ ?_⟩
  obtain ⟨C, hC, hCW⟩ := hW k
  refine ⟨C ^ 2, ENNReal.pow_ne_top hC, fun n ↦ ?_⟩
  have h := pow_le_pow_left₀ zero_le (hCW n) 2
  rw [mul_pow, ENNReal.rpow_inv_natCast_pow two_ne_zero,
    eLpNorm_two_sq_eq_lintegral (((W n).memLp 2 (ν k)).aestronglyMeasurable.sub (hVm k))] at h
  simpa only [Pi.sub_apply, uncurry_def] using h

/-- A strongly predictable process `V` which is in `Lᵖ(ν k)` for countably many finite measures
`ν k`, `1 ≤ p < ∞`, is approximated by a sequence of simple processes with summable errors in all
the spaces `Lᵖ(ν k)`. -/
theorem exists_seq_forall_tsum_eLpNorm_sub_ne_top {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp : p ≠ ∞)
    (hV : IsStronglyPredictable 𝓕 V) (hV_mem : ∀ k, MemLp (uncurry V) p (ν k)) :
    ∃ W : ℕ → SimpleProcess E 𝓕,
      ∀ k, ∑' n, eLpNorm (uncurry ⇑(W n) - uncurry V) p (ν k) ≠ ∞ := by
  obtain ⟨W, hW⟩ := exists_seq_forall_eLpNorm_sub_le hp_one hp hV hV_mem (ε := fun n ↦ 2⁻¹ ^ n)
    (by simp)
  refine ⟨W, fun k ↦ ?_⟩
  obtain ⟨C, hC, hCW⟩ := hW k
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (b := ∑' n : ℕ, 2⁻¹ ^ n) ?_)
    ((tsum_le_tsum hCW).trans_eq ENNReal.tsum_mul_left)
  exact (tsum_geometric_lt_top.2 (by simp)).ne

end TauCeti.SimpleProcess
