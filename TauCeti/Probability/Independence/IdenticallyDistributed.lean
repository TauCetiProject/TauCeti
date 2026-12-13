/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integrable
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Independent identically distributed families and the weak law of large numbers

A family `X : ι → Ω → E` of random variables, indexed by any type, is *independent and identically
distributed with law `P`* (`TauCeti.IsIndependentIdenticallyDistributed μ X P`) if every `X i` is
measurable, the family is mutually independent under `μ`, and every `X i` has law `P`.

Measurable statistics `f ∘ X i` of an i.i.d. family are again i.i.d., with law `P.map f`; the
members are pairwise independent and identically distributed (`ProbabilityTheory.IdentDistrib`),
and the joint law of finitely many of them is the product `Measure.pi (fun _ ↦ P)`. For sequences,
the sample mean of an integrable statistic converges almost surely (Mathlib's strong law
`ProbabilityTheory.strong_law_ae`) and hence in probability (the weak law) to its mean.

Finally, a sequence `Z k` with `∑ₖ E[Z_k²]/b_k² < ∞` satisfies `Z_k/b_k → 0` almost surely, by
Chebyshev's inequality and the Borel–Cantelli lemma.

## Main definitions

* `TauCeti.IsIndependentIdenticallyDistributed μ X P`: `X` is an i.i.d. family with law `P`.

## Main results

* `TauCeti.IsIndependentIdenticallyDistributed.comp`: measurable statistics of an i.i.d. family
  are i.i.d.
* `TauCeti.IsIndependentIdenticallyDistributed.indepFun`,
  `TauCeti.IsIndependentIdenticallyDistributed.identDistrib`: pairwise independence and identical
  distribution.
* `TauCeti.IsIndependentIdenticallyDistributed.map_pi`,
  `TauCeti.isIndependentIdenticallyDistributed_iff_map_eq_pi`,
  `TauCeti.IsIndependentIdenticallyDistributed.map_fin`: the joint law of finitely many members
  is `Measure.pi`.
* `TauCeti.isIndependentIdenticallyDistributed_eval_pi`,
  `TauCeti.isIndependentIdenticallyDistributed_eval_infinitePi`: the coordinates of a product
  probability measure are i.i.d.
* `TauCeti.IsIndependentIdenticallyDistributed.measure_eq_zero_or_one_of_eq`: if two distinct
  members coincide, the law takes only the values `0` and `1`.
* `TauCeti.ae_tendsto_sampleMean_of_iid`: the strong law for an integrable statistic.
* `TauCeti.tendstoInMeasure_sampleMean_of_iid`: the weak law of large numbers.
* `TauCeti.ae_tendsto_div_of_summable_integral_sq_div`: if `∑ₖ E[Z_k²]/b_k² < ∞` then
  `Z_k/b_k → 0` almost surely.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §2.2,
  Proposition 2.16 and the remark following it, pp. 15–16.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace TauCeti

variable {Ω E F ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure Ω} {X : ι → Ω → E} {P : Measure E}

/-- The family `X : ι → Ω → E` is *independent and identically distributed with law `P`* under
`μ`: every `X i` is measurable, the family is mutually independent, and every `X i` has law `P`.
-/
def IsIndependentIdenticallyDistributed (μ : Measure Ω) (X : ι → Ω → E) (P : Measure E) : Prop :=
  (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ ∀ i, μ.map (X i) = P

/-- The defining property of `TauCeti.IsIndependentIdenticallyDistributed`. -/
theorem isIndependentIdenticallyDistributed_def :
    IsIndependentIdenticallyDistributed μ X P ↔
      (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ ∀ i, μ.map (X i) = P :=
  Iff.rfl

namespace IsIndependentIdenticallyDistributed

/-- The members of an i.i.d. family are measurable. -/
theorem measurable (h : IsIndependentIdenticallyDistributed μ X P) (i : ι) : Measurable (X i) :=
  h.1 i

/-- An i.i.d. family is mutually independent. -/
theorem iIndepFun (h : IsIndependentIdenticallyDistributed μ X P) : iIndepFun X μ :=
  h.2.1

/-- Every member of an i.i.d. family has the common law. -/
theorem map_eq (h : IsIndependentIdenticallyDistributed μ X P) (i : ι) : μ.map (X i) = P :=
  h.2.2 i

/-- The common law of an i.i.d. family on a probability space is a probability measure, as soon
as the family is nonempty. -/
theorem isProbabilityMeasure [IsProbabilityMeasure μ]
    (h : IsIndependentIdenticallyDistributed μ X P) (i : ι) : IsProbabilityMeasure P :=
  h.map_eq i ▸ inferInstance

/-- Distinct members of an i.i.d. family are independent. -/
theorem indepFun (h : IsIndependentIdenticallyDistributed μ X P) {i j : ι} (hij : i ≠ j) :
    IndepFun (X i) (X j) μ :=
  h.iIndepFun.indepFun hij

/-- The members of an i.i.d. family are identically distributed. -/
theorem identDistrib (h : IsIndependentIdenticallyDistributed μ X P) (i j : ι) :
    IdentDistrib (X i) (X j) μ μ :=
  ⟨(h.measurable i).aemeasurable, (h.measurable j).aemeasurable, by rw [h.map_eq, h.map_eq]⟩

/-- Measurable statistics `f ∘ X i` of an i.i.d. family are i.i.d., with law `P.map f`. -/
theorem comp (h : IsIndependentIdenticallyDistributed μ X P) {f : E → F} (hf : Measurable f) :
    IsIndependentIdenticallyDistributed μ (fun i ↦ f ∘ X i) (P.map f) :=
  ⟨fun i ↦ hf.comp (h.measurable i), h.iIndepFun.comp (fun _ ↦ f) fun _ ↦ hf,
    fun i ↦ by rw [← Measure.map_map hf (h.measurable i), h.map_eq]⟩

/-- A subfamily, reindexed injectively, of an i.i.d. family is i.i.d. -/
theorem precomp (h : IsIndependentIdenticallyDistributed μ X P) {g : κ → ι}
    (hg : Function.Injective g) :
    IsIndependentIdenticallyDistributed μ (fun k ↦ X (g k)) P :=
  ⟨fun k ↦ h.measurable (g k), h.iIndepFun.precomp hg, fun k ↦ h.map_eq (g k)⟩

/-- The joint law of a finite i.i.d. family is the product of the common law. -/
theorem map_pi [Fintype ι] [IsProbabilityMeasure μ]
    (h : IsIndependentIdenticallyDistributed μ X P) :
    μ.map (fun ω i ↦ X i ω) = Measure.pi fun _ : ι ↦ P := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (h.measurable i).aemeasurable).1 h.iIndepFun]
  simp_rw [h.map_eq]

/-- The joint law of the first `n` members `(X 0, …, X (n - 1))` of an i.i.d. sequence is the
product of the common law. -/
theorem map_fin [IsProbabilityMeasure μ] {X : ℕ → Ω → E}
    (h : IsIndependentIdenticallyDistributed μ X P) (n : ℕ) :
    μ.map (fun ω (i : Fin n) ↦ X i ω) = Measure.pi fun _ : Fin n ↦ P :=
  (h.precomp Fin.val_injective).map_pi

/-- If two distinct members of an i.i.d. family coincide, then, being independent of itself, each
of them takes values in any measurable set with probability `0` or `1`: the common law takes
only the values `0` and `1`. -/
theorem measure_eq_zero_or_one_of_eq [IsFiniteMeasure μ]
    (h : IsIndependentIdenticallyDistributed μ X P) {i j : ι} (hij : i ≠ j) (hX : X i = X j)
    {s : Set E} (hs : MeasurableSet s) : P s = 0 ∨ P s = 1 := by
  have hind := (indepFun_iff_measure_inter_preimage_eq_mul.1 (h.indepFun hij)) s s hs hs
  rw [← hX, Set.inter_self] at hind
  rw [← h.map_eq i, Measure.map_apply (h.measurable i) hs]
  -- `a = a * a` with `a` finite forces `a = 0` or `a = 1`.
  have hfin : μ (X i ⁻¹' s) ≠ ∞ := measure_ne_top μ _
  rcases eq_or_ne (μ (X i ⁻¹' s)) 0 with h0 | h0
  · exact Or.inl h0
  · refine Or.inr ?_
    have := congrArg (· / μ (X i ⁻¹' s)) hind
    simp only [ENNReal.div_self h0 hfin, ENNReal.mul_div_cancel_right h0 hfin] at this
    exact this.symm

end IsIndependentIdenticallyDistributed

/-- A family with measurable members is i.i.d. with a σ-finite law `P` if and only if its joint law
is the product `Measure.pi (fun _ ↦ P)`. -/
theorem isIndependentIdenticallyDistributed_iff_map_eq_pi [Fintype ι] [IsProbabilityMeasure μ]
    [SigmaFinite P] (hX : ∀ i, Measurable (X i)) :
    IsIndependentIdenticallyDistributed μ X P ↔
      μ.map (fun ω i ↦ X i ω) = Measure.pi fun _ : ι ↦ P := by
  classical
  refine ⟨IsIndependentIdenticallyDistributed.map_pi, fun hpi ↦ ?_⟩
  have hmeas : Measurable fun ω i ↦ X i ω := Measurable.of_eval hX
  have hmap (i : ι) : μ.map (X i) = P := by
    -- The total mass `1 = P univ ^ card ι` makes `P` a probability measure.
    have : IsProbabilityMeasure P := by
      have h1 : μ.map (fun ω i ↦ X i ω) Set.univ = Measure.pi (fun _ : ι ↦ P) Set.univ := by
        rw [hpi]
      rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ,
        Measure.pi_univ, prod_const] at h1
      have hn : #(univ : Finset ι) ≠ 0 := (card_pos.2 ⟨i, mem_univ i⟩).ne'
      exact ⟨le_antisymm ((pow_le_one_iff hn).1 h1.ge) ((one_le_pow_iff hn).1 h1.le)⟩
    rw [show X i = (fun x : ι → E ↦ x i) ∘ fun ω i ↦ X i ω from rfl,
      ← Measure.map_map (measurable_pi_apply i) hmeas, hpi, Measure.pi_map_eval]
    simp
  refine ⟨hX, (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable).2 ?_, hmap⟩
  simp_rw [hmap, hpi]

/-- The coordinates of a finite product `Measure.pi (fun _ ↦ P)` of a probability measure are
i.i.d. with law `P`. -/
theorem isIndependentIdenticallyDistributed_eval_pi [Fintype ι] (P : Measure E)
    [IsProbabilityMeasure P] :
    IsIndependentIdenticallyDistributed (Measure.pi fun _ : ι ↦ P) (fun i x ↦ x i) P :=
  ⟨fun i ↦ measurable_pi_apply i,
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id,
    fun i ↦ (measurePreserving_eval _ i).map_eq⟩

/-- The coordinates of a countable product `Measure.infinitePi (fun _ ↦ P)` of a probability
measure are i.i.d. with law `P`. -/
theorem isIndependentIdenticallyDistributed_eval_infinitePi (P : Measure E)
    [IsProbabilityMeasure P] :
    IsIndependentIdenticallyDistributed (Measure.infinitePi fun _ : ι ↦ P) (fun i x ↦ x i) P :=
  ⟨fun i ↦ measurable_pi_apply i, Probability.iIndepFun_eval_infinitePi _,
    fun i ↦ Measure.infinitePi_map_eval _ i⟩

/-- **The strong law for an i.i.d. sequence**: the sample mean `n⁻¹ ∑_{i<n} s (X i)` of a
`P`-integrable statistic `s` converges almost surely to `∫ s dP`. -/
theorem ae_tendsto_sampleMean_of_iid {X : ℕ → Ω → E}
    (hiid : IsIndependentIdenticallyDistributed μ X P) {s : E → ℝ} (hint : Integrable s P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ range n, s (X i ω)) atTop
      (𝓝 (∫ x, s x ∂P)) := by
  -- Replace `s` by a measurable function `s'` equal to it `P`-almost everywhere.
  obtain ⟨s', hs, hss'⟩ : ∃ s' : E → ℝ, Measurable s' ∧ s =ᵐ[P] s' :=
    ⟨_, hint.1.stronglyMeasurable_mk.measurable, hint.1.ae_eq_mk⟩
  have hcongr : ∀ᵐ ω ∂μ, ∀ i, s (X i ω) = s' (X i ω) := ae_all_iff.2 fun i ↦
    ae_of_ae_map (hiid.measurable i).aemeasurable (by rw [hiid.map_eq]; exact hss')
  rw [integral_congr_ae hss']
  replace hint := hint.congr hss'
  suffices hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ range n, s' (X i ω))
      atTop (𝓝 (∫ x, s' x ∂P)) by
    filter_upwards [hlim, hcongr] with ω h1 h2
    simpa only [h2] using h1
  have h := hiid.comp hs
  have hint0 : Integrable (s' ∘ X 0) μ := by
    rw [← hiid.map_eq 0] at hint
    exact (integrable_map_measure hs.aestronglyMeasurable (hiid.measurable 0).aemeasurable).1 hint
  have hmean : ∫ ω, s' (X 0 ω) ∂μ = ∫ x, s' x ∂P := by
    rw [← hiid.map_eq 0, integral_map (hiid.measurable 0).aemeasurable
      hs.aestronglyMeasurable]
  -- If `s' ∘ X 0` vanishes almost everywhere, so do all `s' ∘ X i` and the mean; otherwise
  -- independence forces `μ` to be a probability measure.
  by_cases h0 : ∀ᵐ ω ∂μ, (s' ∘ X 0) ω = 0
  · have I : ∀ᵐ ω ∂μ, ∀ i, s' (X i ω) = 0 :=
      ae_all_iff.2 fun i ↦ (h.identDistrib 0 i).ae_snd (p := fun x ↦ x = 0) measurableSet_eq h0
    filter_upwards [I] with ω hω
    rw [← hmean, show ∫ ω, s' (X 0 ω) ∂μ = 0 from integral_eq_zero_of_ae h0]
    simp [hω]
  have := hint0.isProbabilityMeasure_of_indepFun _ _ h0 (h.indepFun zero_ne_one)
  have hlaw := strong_law_ae (fun i ↦ s' ∘ X i) hint0 (fun i j hij ↦ h.indepFun hij)
    fun i ↦ h.identDistrib i 0
  simpa only [hmean, smul_eq_mul, Function.comp_apply] using hlaw

/-- **The weak law of large numbers**: the sample mean `n⁻¹ ∑_{i<n} s (X i)` of an integrable
measurable statistic `s` of an i.i.d. sequence converges in probability to `∫ s dP`. -/
theorem tendstoInMeasure_sampleMean_of_iid (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : Measure E) (X : ℕ → Ω → E)
    (hiid : IsIndependentIdenticallyDistributed μ X P) (s : E → ℝ) (hs : Measurable s)
    (hint : Integrable s P) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, s (X i ω)) atTop
      (fun _ ↦ ∫ x, s x ∂P) :=
  tendstoInMeasure_of_tendsto_ae (fun _ ↦ (Measurable.const_mul (Finset.measurable_sum _
    fun i _ ↦ hs.comp (hiid.measurable i)) _).aestronglyMeasurable)
    (ae_tendsto_sampleMean_of_iid hiid hint)

/-- If `∑ₖ E[Z_k²]/b_k² < ∞` then `Z_k/b_k → 0` almost surely (Chebyshev's inequality and the
Borel–Cantelli lemma). Indices with `b_k = 0` contribute `0` on both sides. -/
theorem ae_tendsto_div_of_summable_integral_sq_div {Z : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hZ : ∀ k, MemLp (Z k) 2 μ) (hsum : Summable fun k ↦ (∫ ω, Z k ω ^ 2 ∂μ) / b k ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Z k ω / b k) atTop (𝓝 0) := by
  have key (m : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, (Z k ω / b k) ^ 2 < (((m : ℝ) + 1)⁻¹) ^ 2 := by
    set ε : ℝ := (((m : ℝ) + 1)⁻¹) ^ 2
    have hε : 0 < ε := by positivity
    -- Chebyshev: `μ {ε ≤ (Z_k/b_k)²} ≤ E[Z_k²]/b_k²/ε`.
    have hle (k : ℕ) : μ {ω | ε ≤ (Z k ω / b k) ^ 2} ≤
        ENNReal.ofReal ((∫ ω, Z k ω ^ 2 ∂μ) / b k ^ 2 / ε) := by
      have hi : Integrable (fun ω ↦ (Z k ω / b k) ^ 2) μ := by
        simp_rw [div_pow]
        exact (hZ k).integrable_sq.div_const _
      have hm := mul_meas_ge_le_lintegral₀ (μ := μ)
        (hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal) (ENNReal.ofReal ε)
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)] at hm
      simp_rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hm
      rw [ENNReal.ofReal_div_of_pos hε, ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.2 hε).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      convert hm using 2
      simp_rw [div_pow]
      exact (integral_div _ _).symm
    have hfin : ∑' k, μ {ω | ε ≤ (Z k ω / b k) ^ 2} ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hsum.div_const ε)]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hfin] with ω hω
    filter_upwards [hω] with k hk
    simpa using hk
  rw [← ae_all_iff] at key
  filter_upwards [key] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω m)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  refine lt_of_lt_of_le (abs_lt_of_sq_lt_sq (hN k hk) (by positivity)) ?_
  rw [one_div] at hm
  exact hm.le

end TauCeti
