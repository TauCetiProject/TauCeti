/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
public import TauCeti.MeasureTheory.Function.Lorentz
import Mathlib.MeasureTheory.Function.AlmostCompactRange
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Uniform boundedness in probability

The predicate `TauCeti.IsBoundedInProbabilityAlong` with filter `⊤` bounds the tails
uniformly over the entire family. For a sequence of measurable random vectors on finite
measure spaces, eventual boundedness in probability already gives this uniform bound.
Consequently, a sequence converging in measure to a random vector is uniformly bounded in
probability. A uniform positive finite moment bound gives the same conclusion by Markov's
inequality, without requiring the measures to be finite.

More generally, a family is bounded in probability if, for every `δ > 0`, its tails
`μ {R < ‖X‖}` are at most `δ + D / R ^ p` for a fixed `p > 0` and a finite `D` depending on `δ`
(`TauCeti.isBoundedInProbabilityAlong_of_forall_measure_le`). In particular, a uniform bound on a
weak `Lᵖ` quasinorm, with `0 < p < ∞`, suffices
(`TauCeti.isBoundedInProbabilityAlong_of_eLorentzNorm_top_le`).

These criteria apply in particular to partial sums of random series. They impose neither
independence nor symmetry, and the targets may be incomplete seminormed groups.

A nondecreasing family of `[0, ∞]`-valued random variables whose tails are bounded uniformly in the
index has an almost surely finite supremum (`TauCeti.ae_iSup_lt_top_of_forall_exists_measure_le`).
The index set is directed with `atTop` countably generated, as `ℕ` and `ℝ` are. A bound
`P(G i ≥ b) ≤ δ + c / b` for every `δ ≠ 0`, with `c` depending on `δ`, suffices
(`TauCeti.ae_iSup_lt_top_of_forall_measure_le`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, pp. 40–43.

## Provenance

`TauCeti.ae_iSup_lt_top_of_forall_measure_le` is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/SemimartingaleIntegral/Domination.lean` by Rémy Degenne, declaration
`measure_eq_top_eq_zero_of_forall_measure_le`.
-/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace MeasureTheory.AEStronglyMeasurable

/-- Repeating one random vector on a finite measure space gives a family bounded in
probability along every filter. No completeness of the target is required. -/
theorem isBoundedInProbabilityAlong_const {Ω E ι : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → E} (hX : AEStronglyMeasurable X μ) (l : Filter ι) :
    TauCeti.IsBoundedInProbabilityAlong (fun _ : ι ↦ μ) (fun _ ↦ X) l := by
  apply TauCeti.isBoundedInProbabilityAlong_iff.2
  intro ε hε
  obtain ⟨K, hK, hεK⟩ := hX.norm.exists_isCompact_measureReal_preimage_compl_le μ hε
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R, hR, .of_forall fun _ ↦ ?_⟩
  refine (measureReal_mono ?_).trans hεK.le
  intro ω hω hmem
  have hnorm := hbound _ hmem
  simp only [Real.norm_eq_abs, abs_norm] at hnorm
  exact (not_lt_of_ge hnorm) hω

end MeasureTheory.AEStronglyMeasurable

namespace TauCeti

/-- For a sequence on finite measure spaces, eventual boundedness in probability is
equivalent to boundedness uniformly over all indices. The sample spaces may vary. -/
theorem isBoundedInProbabilityAlong_top_iff_atTop {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {E : Type*} [SeminormedAddCommGroup E] {X : ∀ n, Ω n → E}
    (hX : ∀ n, AEStronglyMeasurable (X n) (μ n)) :
    IsBoundedInProbabilityAlong μ X ⊤ ↔ IsBoundedInProbabilityAlong μ X atTop := by
  classical
  refine ⟨fun h ↦ h.mono_left le_top, fun h ↦ ?_⟩
  rw [isBoundedInProbabilityAlong_iff] at h ⊢
  intro ε hε
  obtain ⟨C, hC, htail⟩ := h ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  have hsingle (n : ℕ) : ∃ R > 0, (μ n).real {ω | R < ‖X n ω‖} ≤ ε := by
    obtain ⟨R, hR, hbound⟩ := isBoundedInProbabilityAlong_iff.1
      ((hX n).isBoundedInProbabilityAlong_const (pure ())) ε hε
    exact ⟨R, hR, by simpa using hbound⟩
  choose R hR hbound using hsingle
  refine ⟨C + ∑ n ∈ Finset.range N, R n, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg hC (Finset.sum_nonneg fun n _ ↦ (hR n).le)
  · apply Filter.Eventually.of_forall
    intro n
    by_cases hn : N ≤ n
    · refine (measureReal_mono ?_).trans (hN n hn)
      intro ω hω
      exact lt_of_le_of_lt (le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ ↦ (hR i).le)) hω
    · have hRn : R n ≤ C + ∑ i ∈ Finset.range N, R i := by
        have := Finset.single_le_sum (fun i _ ↦ (hR i).le)
          (Finset.mem_range.2 (Nat.lt_of_not_ge hn))
        linarith
      exact (measureReal_mono fun ω hω ↦ hRn.trans_lt hω).trans (hbound n)

/-- An eventual bound on a positive finite moment norm bounds a family in probability.
Taking the filter to be `⊤` gives uniform boundedness over arbitrary index sets.
Neither measurability assumptions nor finiteness of the measures are needed. -/
theorem isBoundedInProbabilityAlong_of_eLpNorm_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {E : Type*}
    [SeminormedAddCommGroup E] {X : ∀ i, Ω i → E} {l : Filter ι} {p C : ℝ≥0∞}
    (hp : p ≠ 0) (hp' : p ≠ ∞) (hC : C ≠ ∞)
    (h : ∀ᶠ i in l, eLpNorm (X i) p (μ i) ≤ C) :
    IsBoundedInProbabilityAlong μ X l := by
  apply isBoundedInProbabilityAlong_iff.2
  intro ε hε
  have hlim := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
    (c := C ^ p.toReal) (by finiteness) (ENNReal.toReal_pos hp hp')).comp
      ENNReal.tendsto_inv_nat_nhds_zero
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually_le_const (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨n, by exact_mod_cast (zero_lt_one.trans_le hn), ?_⟩
  filter_upwards [h] with i hi
  apply ENNReal.toReal_le_of_le_ofReal hε.le
  calc
    μ i {ω | (n : ℝ) < ‖X i ω‖} ≤ μ i {ω | (n : ℝ≥0∞) ≤ ‖X i ω‖ₑ} := by
      apply measure_mono
      intro ω hω
      simpa only [Set.mem_ofPred_eq, ofReal_norm, ENNReal.ofReal_natCast] using
        ENNReal.ofReal_le_ofReal hω.le
    _ ≤ (n : ℝ≥0∞)⁻¹ ^ p.toReal * eLpNorm (X i) p (μ i) ^ p.toReal :=
      meas_ge_le_mul_pow_eLpNorm_eNorm (μ i) hp hp'
        (by norm_cast; omega) (by simp)
    _ ≤ C ^ p.toReal * (n : ℝ≥0∞)⁻¹ ^ p.toReal := by
      rw [mul_comm]
      gcongr
    _ ≤ ENNReal.ofReal ε := hsmall

/-- A family is bounded in probability if, for every `δ > 0`, there is a finite `D` such that
its tails satisfy `μ {R < ‖X‖} ≤ δ + D / R ^ p` for every `R > 0`, eventually along the filter,
where `p > 0` is fixed. Neither measurability assumptions nor finiteness of the measures are
needed. -/
theorem isBoundedInProbabilityAlong_of_forall_measure_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {E : Type*}
    [SeminormedAddCommGroup E] {X : ∀ i, Ω i → E} {l : Filter ι} {p : ℝ} (hp : 0 < p)
    (h : ∀ δ : ℝ, 0 < δ → ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ R : ℝ, 0 < R →
      ∀ᶠ i in l, μ i {ω | R < ‖X i ω‖} ≤ ENNReal.ofReal δ + D / ENNReal.ofReal R ^ p) :
    IsBoundedInProbabilityAlong μ X l := by
  refine isBoundedInProbabilityAlong_iff.2 fun ε hε ↦ ?_
  obtain ⟨D, hD, htail⟩ := h (ε / 2) (half_pos hε)
  have hpow : Tendsto (fun R : ℝ ↦ ENNReal.ofReal R ^ p) atTop (𝓝 ∞) :=
    (ENNReal.tendsto_rpow_at_top hp).comp ENNReal.tendsto_ofReal_atTop
  have hlim : Tendsto (fun R : ℝ ↦ D / ENNReal.ofReal R ^ p) atTop (𝓝 0) := by
    simpa only [ENNReal.div_top] using ENNReal.Tendsto.const_div hpow (.inr hD)
  obtain ⟨R, hsmall, hR⟩ :=
    ((hlim.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hε))).and
      (eventually_gt_atTop 0)).exists
  refine ⟨R, hR, (htail R hR).mono fun i hi ↦ ENNReal.toReal_le_of_le_ofReal hε.le ?_⟩
  refine (hi.trans (add_le_add_right hsmall _)).trans_eq ?_
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- An eventual bound on a weak `Lᵖ` quasinorm, with `0 < p < ∞`, bounds a family in probability.
Neither measurability assumptions nor finiteness of the measures are needed. -/
theorem isBoundedInProbabilityAlong_of_eLorentzNorm_top_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {E : Type*}
    [SeminormedAddCommGroup E] {X : ∀ i, Ω i → E} {l : Filter ι} {p C : ℝ≥0∞}
    (hp : p ≠ 0) (hp' : p ≠ ∞) (hC : C ≠ ∞)
    (h : ∀ᶠ i in l, eLorentzNorm (X i) p ∞ (μ i) ≤ C) :
    IsBoundedInProbabilityAlong μ X l := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  refine isBoundedInProbabilityAlong_of_forall_measure_le hr fun _ _ ↦
    ⟨C ^ p.toReal, by finiteness, fun R hR ↦ h.mono fun i hi ↦ le_add_left ?_⟩
  calc μ i {ω | R < ‖X i ω‖}
      ≤ μ i {ω | ENNReal.ofReal R < ‖X i ω‖ₑ} := measure_mono fun ω hω ↦ by
        simpa only [Set.mem_ofPred_eq, ← ofReal_norm] using
          (ENNReal.ofReal_lt_ofReal_iff (hR.trans hω)).2 hω
    _ ≤ (eLorentzNorm (X i) p ∞ (μ i) / ENNReal.ofReal R) ^ p.toReal :=
        measure_gt_le_eLorentzNorm_top_div_rpow hp hp' (ENNReal.ofReal_pos.2 hR).ne'
          ENNReal.ofReal_ne_top
    _ ≤ C ^ p.toReal / ENNReal.ofReal R ^ p.toReal := by
        rw [← ENNReal.div_rpow_of_nonneg _ _ hr.le]
        gcongr

section BoundedInProbability

variable {ι Ω : Type*} [Preorder ι] [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {G : ι → Ω → ℝ≥0∞}

/-- If a nondecreasing family of `[0, ∞]`-valued random variables is bounded in probability, in
the sense that for every `δ ≠ 0` there is a finite level `b` with `P(G i ≥ b) ≤ δ` for all `i`,
then its supremum is almost surely finite. No measurability is needed. -/
theorem ae_iSup_lt_top_of_forall_exists_measure_le (hG : ∀ᵐ ω ∂P, Monotone (G · ω))
    (h : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ i, P {ω | b ≤ G i ω} ≤ δ) :
    ∀ᵐ ω ∂P, ⨆ i, G i ω < ∞ := by
  suffices h0 : P ({ω | ⨆ i, G i ω = ∞} ∩ {ω | Monotone (G · ω)}) = 0 by
    filter_upwards [hG, measure_eq_zero_iff_ae_notMem.1 h0] with ω hω hω'
    exact lt_top_iff_ne_top.2 fun htop ↦ hω' ⟨htop, hω⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun δ hδ ↦ ?_) zero_le
  obtain ⟨b, hb, hbG⟩ := h δ hδ.ne'
  have hmono : Monotone fun i ↦ {ω | b ≤ G i ω} ∩ {ω | Monotone (G · ω)} :=
    fun i j hij ω hω ↦ ⟨hω.1.trans (hω.2 hij), hω.2⟩
  calc P ({ω | ⨆ i, G i ω = ∞} ∩ {ω | Monotone (G · ω)})
      ≤ P (⋃ i, {ω | b ≤ G i ω} ∩ {ω | Monotone (G · ω)}) := by
        refine measure_mono fun ω hω ↦ ?_
        obtain ⟨i, hi⟩ := lt_iSup_iff.1 ((lt_top_iff_ne_top.2 hb).trans_eq hω.1.symm)
        exact Set.mem_iUnion.2 ⟨i, hi.le, hω.2⟩
    _ = ⨆ i, P ({ω | b ≤ G i ω} ∩ {ω | Monotone (G · ω)}) := hmono.measure_iUnion
    _ ≤ δ := iSup_le fun i ↦ (measure_mono Set.inter_subset_left).trans (hbG i)

/-- If a nondecreasing family of `[0, ∞]`-valued random variables satisfies, for every `δ ≠ 0`
and some finite `c`, the bounds `P(G i ≥ b) ≤ δ + c / b` for all `0 < b < ∞` and all `i`, then its
supremum is almost surely finite. This is the form in which domination inequalities provide
boundedness in probability. -/
theorem ae_iSup_lt_top_of_forall_measure_le (hG : ∀ᵐ ω ∂P, Monotone (G · ω))
    (h : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ c : ℝ≥0∞, c ≠ ∞ ∧
      ∀ b : ℝ≥0∞, b ≠ 0 → b ≠ ∞ → ∀ i, P {ω | b ≤ G i ω} ≤ δ + c / b) :
    ∀ᵐ ω ∂P, ⨆ i, G i ω < ∞ := by
  refine ae_iSup_lt_top_of_forall_exists_measure_le hG fun δ hδ ↦ ?_
  rcases eq_or_ne δ ∞ with rfl | hδ_top
  · exact ⟨0, ENNReal.zero_ne_top, fun _ ↦ le_top⟩
  have hδ2 : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
  have hδ2_top : δ / 2 ≠ ∞ := ENNReal.div_ne_top hδ_top two_ne_zero
  obtain ⟨c, hc, hcG⟩ := h (δ / 2) hδ2
  have hb_top : c / (δ / 2) + 1 ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hc hδ2, ENNReal.one_ne_top⟩
  refine ⟨c / (δ / 2) + 1, hb_top, fun i ↦ (hcG _ (by simp) hb_top i).trans ?_⟩
  refine (add_le_add_right (ENNReal.div_le_of_le_mul ?_) _).trans_eq (ENNReal.add_halves δ)
  calc c = δ / 2 * (c / (δ / 2)) := (ENNReal.mul_div_cancel hδ2 hδ2_top).symm
    _ ≤ δ / 2 * (c / (δ / 2) + 1) := by gcongr; exact le_self_add

end BoundedInProbability

end TauCeti

namespace MeasureTheory.TendstoInMeasure

/-- A sequence converging in measure on a finite measure space is bounded in probability
uniformly over the whole sequence, including its initial terms. The limit may be random. -/
theorem isBoundedInProbabilityAlong_top {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → E} {S : Ω → E} (hc : TendstoInMeasure μ X atTop S)
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) :
    TauCeti.IsBoundedInProbabilityAlong (fun _ : ℕ ↦ μ) X ⊤ := by
  apply (TauCeti.isBoundedInProbabilityAlong_top_iff_atTop hX).2
  have hS := hc.aestronglyMeasurable hX
  have herr : TauCeti.TendstoInProbability (fun _ : ℕ ↦ μ)
      (fun n ω ↦ X n ω - S ω) atTop 0 := by
    simpa only [TauCeti.tendstoInProbability_iff_dist, dist_zero_right] using
      (tendstoInMeasure_iff_norm.1 hc)
  simpa only [sub_add_cancel] using herr.isBoundedInProbabilityAlong.add
    (hS.isBoundedInProbabilityAlong_const atTop)

end MeasureTheory.TendstoInMeasure
