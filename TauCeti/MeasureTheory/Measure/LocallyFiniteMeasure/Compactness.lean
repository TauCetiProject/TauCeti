/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Topology
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Integral.CompactlySupported
import TauCeti.Topology.Compactness.Sequential

/-!
# Countably many test functions, and compactness in the vague topology

Let `S` be a locally compact, second countable Hausdorff space with its Borel σ-algebra. The
measures on `S` that are finite on compact sets are determined by their integrals of all compactly
supported continuous functions. This file shows that a single sequence of such functions suffices
(`TauCeti.exists_seq_compactlySupported_forall_integral_eq_imp_eq`): multiply a countable dense
subset of `C(S, ℝ)` by cut-offs equal to one on the sets of a compact exhaustion.

So the vague topology on `TauCeti.LocallyFiniteMeasure S` is finer than a metrizable one, and
sequentially compact sets of locally finite measures are compact in the vague topology
(`TauCeti.LocallyFiniteMeasure.isCompact_of_isSeqCompact`). This turns statements about vaguely
convergent subsequences into statements about compact sets.

## References

* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, §4.1.
-/

public section

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped CompactlySupported

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S]

omit [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- For a compactly supported cut-off `χ` with values in `[0, 1]`, equal to one on the support of
`f`, and a continuous `h` with `|h - f| ≤ ε` on the support of `χ`, the integrals of `χ h` and `f`
differ by at most `ε` times the mass of the support of `χ`. -/
private theorem abs_integral_mul_sub_integral_le [MeasurableSpace S] [BorelSpace S]
    {χ h : C(S, ℝ)} (hχc : HasCompactSupport χ) (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1) {f : C_c(S, ℝ)}
    (hχf : EqOn χ 1 (tsupport f)) {ε : ℝ} (hε : ∀ y ∈ tsupport χ, |h y - f y| ≤ ε)
    (μ : Measure S) [IsFiniteMeasureOnCompacts μ] :
    |∫ y, χ y * h y ∂μ - ∫ y, f y ∂μ| ≤ ε * μ.real (tsupport χ) := by
  have hint : Integrable (fun y ↦ χ y * h y) μ :=
    (χ.continuous.mul h.continuous).integrable_of_hasCompactSupport hχc.mul_right
  have hfac (y : S) : χ y * h y - f y = χ y * (h y - f y) := by
    by_cases hy : y ∈ tsupport f
    · simp [hχf hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [← integral_sub hint f.integrable, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := tsupport χ) fun y hy ↦ by rw [hfac, image_eq_zero_of_notMem_tsupport hy, zero_mul],
    ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const hχc.isCompact.measure_lt_top fun y hy ↦ ?_
  rw [hfac, norm_mul, Real.norm_of_nonneg (hχ y).1, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hχ y).2).trans (hε y hy)

variable (S) in
/-- **Countably many test functions determine a locally finite measure.** On a locally compact,
second countable Hausdorff space there is a sequence of compactly supported continuous functions
such that two measures finite on compact sets are equal as soon as they give these functions the
same integrals. -/
theorem exists_seq_compactlySupported_forall_integral_eq_imp_eq [MeasurableSpace S]
    [BorelSpace S] :
    ∃ g : ℕ → C_c(S, ℝ), ∀ ⦃μ ν : Measure S⦄ [IsFiniteMeasureOnCompacts μ]
      [IsFiniteMeasureOnCompacts ν], (∀ n, ∫ y, g n y ∂μ = ∫ y, g n y ∂ν) → μ = ν := by
  let K : CompactExhaustion S := default
  choose χ hχ₁ hχc _ hχ using fun m ↦ exists_continuousMap_one_of_isCompact_subset_isOpen
    (K.isCompact m) isOpen_univ (subset_univ _)
  let g (m j : ℕ) : C_c(S, ℝ) :=
    ⟨χ m * denseSeq C(S, ℝ) j, HasCompactSupport.mul_right (hχc m)⟩
  refine ⟨fun n ↦ g n.unpair.1 n.unpair.2, fun μ ν _ _ hg ↦
    Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_⟩
  obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact f.hasCompactSupport.isCompact
  set T := tsupport (χ m)
  have : CompactSpace T := isCompact_iff_compactSpace.1 (hχc m)
  -- Approximate `f` uniformly on the support of the cut-off by the dense sequence.
  have hle (ε : ℝ) (hε : 0 < ε) :
      |∫ y, f y ∂μ - ∫ y, f y ∂ν| ≤ ε * (μ.real T + ν.real T) := by
    have hopen : IsOpen {h : C(S, ℝ) | dist (h.restrict T) (f.toContinuousMap.restrict T) < ε} :=
      isOpen_lt ((ContinuousMap.continuous_restrict T).dist continuous_const) continuous_const
    obtain ⟨j, hj⟩ := (denseRange_denseSeq C(S, ℝ)).exists_mem_open hopen
      ⟨f.toContinuousMap, by simpa using hε⟩
    have happrox (y : S) (hy : y ∈ T) : |denseSeq C(S, ℝ) j y - f y| ≤ ε :=
      (ContinuousMap.dist_apply_le_dist (⟨y, hy⟩ : T)).trans (le_of_lt hj)
    have hμ := abs_integral_mul_sub_integral_le (hχc m) (hχ m)
      ((hχ₁ m).mono hm) happrox μ
    have hν := abs_integral_mul_sub_integral_le (hχc m) (hχ m)
      ((hχ₁ m).mono hm) happrox ν
    have heq : ∫ y, χ m y * denseSeq C(S, ℝ) j y ∂μ = ∫ y, χ m y * denseSeq C(S, ℝ) j y ∂ν := by
      simpa [g] using hg (Nat.pair m j)
    rw [heq, abs_sub_comm] at hμ
    rw [mul_add]
    exact (abs_sub_le _ _ _).trans (add_le_add hμ hν)
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ?_
    (eventually_nhdsWithin_of_forall hle)))
  simpa using ((continuous_mul_const (μ.real T + ν.real T)).tendsto (0 : ℝ)).mono_left
    nhdsWithin_le_nhds

/-- **Sequentially compact sets of locally finite measures are vaguely compact**, on a locally
compact, second countable Hausdorff space. -/
theorem LocallyFiniteMeasure.isCompact_of_isSeqCompact [MeasurableSpace S] [BorelSpace S]
    {s : Set (LocallyFiniteMeasure S)} (hs : IsSeqCompact s) : IsCompact s := by
  obtain ⟨g, hg⟩ := exists_seq_compactlySupported_forall_integral_eq_imp_eq S
  refine hs.isCompact_of_injOn
    (f := fun (μ : LocallyFiniteMeasure S) n ↦ ∫ y, g n y ∂(μ : Measure S))
    (continuous_pi fun n ↦ continuous_integral (g n)) fun μ _ ν _ h ↦ ext (hg (congrFun h))

end TauCeti
