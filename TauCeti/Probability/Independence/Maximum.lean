/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.Order.IsLUB
import TauCeti.MeasureTheory.Function.StronglyMeasurable.PartialSups

/-!
# Maxima of independent identically distributed samples

The supremum of independent, identically distributed samples in a first-countable complete
linear order equals their essential supremum almost surely. For nonnegative extended-real
samples, the extended `Lᵖ` norms of their running maxima tend to that essential supremum for
every nonzero exponent, including infinity. Neither boundedness nor a finite moment is
required: an unbounded law gives limit infinity.

The norm-valued form applies to independent copies of a random sum. Taking their maximum
amplifies its moment norm up to its essential supremum, as used in sharp comparisons of
random sums in finite-dimensional supremum-norm spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The supremum of independent identically distributed samples in a first-countable complete
linear order equals their essential supremum almost surely, allowing a.e. measurable samples. -/
theorem ae_iSup_eq_essSup_of_identDistrib {β : Type*} [CompleteLinearOrder β]
    [TopologicalSpace β] [OrderTopology β] [FirstCountableTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β] {X : ℕ → Ω → β}
    (hi : iIndepFun X μ) (hd : ∀ n, IdentDistrib (X n) (X 0) μ μ) :
    (fun ω ↦ ⨆ n, X n ω) =ᵐ[μ] fun _ ↦ essSup (X 0) μ := by
  have := hi.isProbabilityMeasure
  obtain ⟨Y, hY, heq, hiY, hdY, -⟩ := hi.exists_measurable_ae_eq_of_identDistrib hd
  have hlower : ∀ᵐ ω ∂μ, essSup (Y 0) μ ≤ ⨆ n, Y n ω := by
    rw [eventually_const_le_iff_forall_lt_eventually_const_lt]
    intro b hb
    let A (n : ℕ) := Y n ⁻¹' Set.Ioi b
    have hA (n : ℕ) : MeasurableSet (A n) := hY n measurableSet_Ioi
    have hpos : μ (A 0) ≠ 0 := by
      intro hz
      have hle : ∀ᵐ ω ∂μ, Y 0 ω ≤ b :=
        (measure_eq_zero_iff_ae_notMem.1 hz).mono fun _ h ↦ le_of_not_gt h
      exact hb.not_ge (essSup_le_of_ae_le b hle)
    have hsum : ∑' n, μ (A n) = ∞ := by
      simp_rw [A, (hdY _).measure_mem_eq measurableSet_Ioi]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
    have hlim : ∀ᵐ ω ∂μ, ω ∈ limsup A atTop :=
      mem_ae_iff.2 <| (prob_compl_eq_zero_iff
        (MeasurableSet.measurableSet_limsup hA)).2 <|
        measure_limsup_eq_one hA (hiY.iIndepSet_preimage fun _ ↦ measurableSet_Ioi) hsum
    filter_upwards [hlim] with ω hω
    obtain ⟨n, hn⟩ := (mem_limsup_iff_frequently_mem.1 hω).exists
    exact hn.trans_le (le_iSup (fun n ↦ Y n ω) n)
  have hupper (n : ℕ) : ∀ᵐ ω ∂μ, Y n ω ≤ essSup (Y 0) μ := by
    rw [← (hdY n).essSup_eq]
    exact ae_le_essSup
  filter_upwards [hlower, ae_all_iff.2 hupper, ae_all_iff.2 heq] with ω hl hu hxy
  rw [essSup_congr_ae (heq 0)]
  simp_rw [hxy]
  exact le_antisymm (iSup_le hu) hl

/-- Every nonzero moment norm of running maxima of independent identically distributed
nonnegative samples tends to their essential supremum, possibly infinity. -/
theorem tendsto_eLpNorm_partialSups_of_identDistrib {X : ℕ → Ω → ℝ≥0∞}
    (hi : iIndepFun X μ) (hd : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    {p : ℝ≥0∞} (hp : p ≠ 0) :
    Tendsto (fun n ↦ eLpNorm (partialSups X n) p μ) atTop (𝓝 (essSup (X 0) μ)) := by
  have := hi.isProbabilityMeasure
  have hm (n : ℕ) : AEStronglyMeasurable (partialSups X n) μ :=
    TauCeti.aestronglyMeasurable_partialSups
      (fun i _ ↦ (hd i).aemeasurable_fst.aestronglyMeasurable)
  have hmono : Monotone fun n ↦ eLpNorm (partialSups X n) p μ :=
    fun m n hmn ↦ eLpNorm_mono_eNorm (hm m)
      (fun ω ↦ by simpa only [eNorm_eq_self] using (partialSups X).monotone hmn ω)
  have hsup : (⨆ n, eLpNorm (partialSups X n) p μ) = essSup (X 0) μ := by
    rw [← eLpNorm_iSup_eq_iSup_eLpNorm (fun n ↦ (hm n).aemeasurable)
      (.of_forall fun ω m n hmn ↦ (partialSups X).monotone hmn ω)]
    simp_rw [Pi.partialSups_apply, iSup_partialSups_eq]
    rw [eLpNorm_congr_ae (hi.ae_iSup_eq_essSup_of_identDistrib hd),
      eLpNorm_const _ hp (NeZero.ne μ)]
    simp
  exact hsup ▸ tendsto_atTop_iSup hmono

/-- The moment norms of the running maximum of independent identically distributed
sample norms tend to the essential supremum of one sample norm. This holds for every
nonzero exponent, with no moment or boundedness assumption. -/
theorem tendsto_eLpNorm_partialSups_eNorm_of_identDistrib {E : Type*}
    [TopologicalSpace E] [ContinuousENorm E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} (hi : iIndepFun X μ)
    (hd : ∀ n, IdentDistrib (X n) (X 0) μ μ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    Tendsto (fun n ↦ eLpNorm (partialSups (fun i ω ↦ ‖X i ω‖ₑ) n) p μ)
      atTop (𝓝 (eLpNormEssSup (X 0) μ)) := by
  rw [eLpNormEssSup_eq_essSup_eNorm]
  exact tendsto_eLpNorm_partialSups_of_identDistrib
    (hi.comp (fun _ x ↦ ‖x‖ₑ) fun _ ↦ measurable_eNorm)
    (fun n ↦ (hd n).comp measurable_eNorm) hp

end ProbabilityTheory.iIndepFun
