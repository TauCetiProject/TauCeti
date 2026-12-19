/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.IndependentSeries.PartialSum
import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.IndependentSeries.LevyOttaviani

/-!
# Lévy's equivalence theorem: convergence in probability

For the partial sums `S n = ∑ i < n, X i` of independent random variables, convergence in
probability already implies almost sure convergence, to the same limit. This fails for general
sequences of random variables, where convergence in probability only gives an almost surely
convergent subsequence; independence of the summands upgrades it to the whole sequence.

The variables take values in a seminormed group `E`, so the statements cover real random
variables as well as Banach-space-valued ones. The key estimate is the Lévy–Ottaviani
inequality `ProbabilityTheory.iIndepFun.mul_measureReal_exists_two_mul_lt_norm_partialSum_le`,
applied to the shifted family `X m, X (m + 1), …`: if all increments `S l - S k` with
`m ≤ k ≤ l` exceed `ε` in norm with probability at most `δ ≤ 1 / 2`, then the probability that
some `S k` with `k ≥ m` lies more than `2 * ε` away from `S m` is at most `2 * δ`. For partial
sums that are Cauchy in probability, the oscillation of `S` beyond time `m` therefore tends to
`0` in probability as `m → ∞`, so almost every path is Cauchy. The limit in probability is then
identified along an almost surely convergent subsequence. No completeness of `E` and no
measurability of the limit is needed.

## Main results

* `ProbabilityTheory.iIndepFun.ae_cauchySeq_partialSum_of_tendsto_measure`: if the partial sums
  of independent summands are Cauchy in probability, almost every path of partial sums is a
  Cauchy sequence; `ProbabilityTheory.iIndepFun.ae_exists_tendsto_partialSum_of_tendsto_measure`
  is the resulting almost sure convergence of the series when `E` is complete.
* `ProbabilityTheory.iIndepFun.ae_tendsto_partialSum_of_tendstoInMeasure`: if the partial sums
  of independent summands converge in probability to `g`, they converge to `g` almost surely.
* `ProbabilityTheory.iIndepFun.ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable`:
  the same implication for a.e. strongly measurable summands, without jointly measurable
  addition on the ambient space; the limit's strong measurability follows from convergence.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition (version of 11 January 2019),
  Exercise 2.5.10, p. 91.
* Kiyosi Itô and Makiko Nisio, *On the convergence of sums of independent Banach space valued
  random variables*, Osaka J. Math. 5 (1968), 35–48, doi:10.18910/11410; Theorem 3.1, p. 37,
  and its proof, p. 38.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open TauCeti.Probability (partialSum partialSum_apply)

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableAdd₂ E]
  {X : ℕ → Ω → E}

namespace ProbabilityTheory.iIndepFun

/-- The Lévy–Ottaviani inequality for the tail beyond time `m`: if every increment `S l - S k`
with `m ≤ k ≤ l` exceeds `ε > 0` in norm with probability at most `δ ≤ 1 / 2`, then the
probability that some `S k` with `k ≥ m` is more than `2 * ε` away from `S m` is at most
`2 * δ`. -/
private theorem measure_exists_two_mul_lt_norm_partialSum_sub_le (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ) {m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ≤ 1 / 2)
    (h : ∀ k, m ≤ k → ∀ l, k ≤ l →
      μ.real {ω | ε < ‖partialSum X l ω - partialSum X k ω‖} ≤ δ) :
    μ {ω | ∃ k, m ≤ k ∧ 2 * ε < ‖partialSum X k ω - partialSum X m ω‖} ≤
      ENNReal.ofReal (2 * δ) := by
  have := hind.isProbabilityMeasure
  -- `Y` is the shifted family `X m, X (m + 1), …`, whose partial sums are increments of `S`.
  let Y : ℕ → Ω → E := fun i ↦ X (m + i)
  have hindY : iIndepFun Y μ := hind.precomp (add_right_injective m)
  have hYS (k : ℕ) (ω : Ω) : partialSum Y k ω = partialSum X (m + k) ω - partialSum X m ω := by
    simp only [partialSum_apply]
    exact (Finset.sum_range_add_sub_sum_range (X · ω) m k).symm
  -- `A n`: the event of the Lévy–Ottaviani inequality for `Y` with horizon `n`.
  let A (n : ℕ) : Set Ω := {ω | ∃ k ∈ Finset.Icc 1 n, 2 * ε < ‖partialSum Y k ω‖}
  have hA : Monotone A := fun n n' hnn' ω ⟨k, hk, hω⟩ ↦
    ⟨k, Finset.Icc_subset_Icc_right hnn' hk, hω⟩
  have hsub : {ω | ∃ k, m ≤ k ∧ 2 * ε < ‖partialSum X k ω - partialSum X m ω‖} ⊆ ⋃ n, A n := by
    rintro ω ⟨k, hk, hω⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    -- The time `k = m` is excluded, since the increment vanishes there and `0 < ε`.
    have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 fun hj ↦ by
      subst hj
      simp only [add_zero, sub_self, norm_zero] at hω
      linarith
    exact Set.mem_iUnion.2 ⟨j, j, Finset.mem_Icc.2 ⟨hj, le_rfl⟩, by rwa [hYS]⟩
  refine (measure_mono hsub).trans ?_
  rw [hA.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hLO := hindY.mul_measureReal_exists_two_mul_lt_norm_partialSum_le (n := n)
    (fun i _ ↦ hX (m + i)) (a := ε) (c := 1 - δ) fun k hk ↦ by
      have hkn := (Finset.mem_Icc.1 hk).2
      -- The good event `‖S (m + n) - S (m + k)‖ ≤ ε` and its complement cover the space.
      have hcover := ENNReal.toReal_mono (by simp) (measure_univ_le_add_compl (μ := μ)
        {ω | ‖partialSum X (m + n) ω - partialSum X (m + k) ω‖ ≤ ε})
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Set.compl_ofPred] at hcover
      simp only [not_le, ← measureReal_def, probReal_univ] at hcover
      simp only [hYS, sub_sub_sub_cancel_right]
      linarith [h (m + k) (Nat.le_add_right m k) (m + n) (by omega)]
  have hlast : μ.real {ω | ε < ‖partialSum Y n ω‖} ≤ δ := by
    simpa only [hYS] using h m le_rfl (m + n) (Nat.le_add_right m n)
  nlinarith [mul_nonneg (sub_nonneg.2 hδ) (measureReal_nonneg (μ := μ) (s := A n))]

/-- If the partial sums are Cauchy in probability, then for every `ε > 0` almost every path of
partial sums eventually stays within `2 * ε` of `S m`, for some time `m`. -/
private theorem ae_exists_forall_norm_partialSum_sub_le (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hC : ∀ ε, 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      μ {ω | ε ≤ dist (partialSum X p.1 ω) (partialSum X p.2 ω)}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ m, ∀ k, m ≤ k → ‖partialSum X k ω - partialSum X m ω‖ ≤ 2 * ε := by
  have := hind.isProbabilityMeasure
  -- `O m`: some partial sum beyond time `m` is more than `2 * ε` away from `S m`.
  let O (m : ℕ) : Set Ω := {ω | ∃ k, m ≤ k ∧ 2 * ε < ‖partialSum X k ω - partialSum X m ω‖}
  have hnull : μ (⋂ m, O m) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_) bot_le
    rw [zero_add]
    set δ : ℝ := min ((η : ℝ) / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) one_half_pos
    -- Beyond some time `N`, every increment exceeds `ε` with probability at most `δ`.
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 <|
      ENNReal.tendsto_nhds_zero.1 (hC ε hε) (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
    have hN' (k : ℕ) (hk : N ≤ k) (l : ℕ) (hkl : k ≤ l) :
        μ.real {ω | ε < ‖partialSum X l ω - partialSum X k ω‖} ≤ δ := by
      refine (measureReal_mono fun ω hω ↦ ?_).trans
        (ENNReal.toReal_le_of_le_ofReal hδ.le (hN l k (hk.trans hkl) hk))
      rw [Set.mem_ofPred_eq, dist_eq_norm] at *
      exact hω.le
    calc μ (⋂ m, O m) ≤ μ (O N) := measure_mono (Set.iInter_subset _ N)
      _ ≤ ENNReal.ofReal (2 * δ) :=
          measure_exists_two_mul_lt_norm_partialSum_sub_le hind hX hε (min_le_right _ _) hN'
      _ ≤ η := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left ((η : ℝ) / 2) (1 / 2)])
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  simp only [Set.mem_iInter, not_forall] at hω
  obtain ⟨m, hm⟩ := hω
  refine ⟨m, fun k hk ↦ ?_⟩
  by_contra! hk'
  exact hm ⟨k, hk, hk'⟩

/-- **Partial sums that are Cauchy in probability are almost surely Cauchy.** Let `X` be an
independent family of almost everywhere measurable random variables in a seminormed group, with
partial sums `S n = ∑ i < n, X i`. If for every `ε > 0` the probability that `S k` and `S l` are
at least `ε` apart tends to `0` as `k, l → ∞`, then almost every sequence `n ↦ S n ω` is a Cauchy
sequence. -/
theorem ae_cauchySeq_partialSum_of_tendsto_measure (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hC : ∀ ε, 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      μ {ω | ε ≤ dist (partialSum X p.1 ω) (partialSum X p.2 ω)}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, CauchySeq fun n ↦ partialSum X n ω := by
  have h := ae_all_iff.2 fun j : ℕ ↦
    ae_exists_forall_norm_partialSum_sub_le hind hX hC (Nat.one_div_pos_of_nat (n := j))
  filter_upwards [h] with ω hω
  refine Metric.cauchySeq_iff'.2 fun r hr ↦ ?_
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hr)
  obtain ⟨m, hm⟩ := hω j
  refine ⟨m, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  linarith [hm k hk]

/-- Partial sums of independent summands in a complete seminormed group that are Cauchy in
probability converge almost surely: for almost every `ω` the series `∑ X i ω` converges. -/
theorem ae_exists_tendsto_partialSum_of_tendsto_measure [CompleteSpace E]
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hC : ∀ ε, 0 < ε → Tendsto (fun p : ℕ × ℕ ↦
      μ {ω | ε ≤ dist (partialSum X p.1 ω) (partialSum X p.2 ω)}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l) :=
  (hind.ae_cauchySeq_partialSum_of_tendsto_measure hX hC).mono fun _ ↦ cauchySeq_tendsto_of_complete

/-- **Lévy's equivalence theorem, convergence in probability.** Let `X` be an independent family
of almost everywhere measurable random variables in a seminormed group, with partial sums
`S n = ∑ i < n, X i`. If `S n` converges in probability to `g`, then `S n → g` almost surely.
No measurability of `g` is assumed. -/
theorem ae_tendsto_partialSum_of_tendstoInMeasure (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ) {g : Ω → E}
    (h : TendstoInMeasure μ (partialSum X) atTop g) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 (g ω)) := by
  have hC := hind.ae_cauchySeq_partialSum_of_tendsto_measure hX fun ε hε ↦ by
    simpa only [prod_atTop_atTop_eq] using h.tendsto_measure_dist_ge_prod hε
  obtain ⟨ns, hns, hlim⟩ := h.exists_seq_tendsto_ae
  filter_upwards [hC, hlim] with ω hωC hωlim
  exact tendsto_nhds_of_cauchySeq_of_subseq hωC hns.tendsto_atTop hωlim

/-- Convergence in probability of independent partial sums implies almost sure convergence
in an arbitrary seminormed group, for a.e. strongly measurable summands.
No jointly measurable addition or separability assumption on the ambient space is needed. -/
theorem ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable
    {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} {g : Ω → E}
    (hind : iIndepFun X μ) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (h : TendstoInMeasure μ (partialSum X) atTop g) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 (g ω)) := by
  have hg := h.aestronglyMeasurable
    (fun n ↦ TauCeti.Probability.aestronglyMeasurable_partialSum (fun i _ ↦ hX i))
  -- All representatives lie in one separable closed subgroup, viewed as a ℤ-submodule.
  let t := Set.range (hg.mk g) ∪ ⋃ i, Set.range ((hX i).mk (X i))
  have ht : TopologicalSpace.IsSeparable t :=
    hg.stronglyMeasurable_mk.isSeparable_range.union
      (.iUnion fun i ↦ (hX i).stronglyMeasurable_mk.isSeparable_range)
  let V := (Submodule.span ℤ t).topologicalClosure
  have hV : IsClosed (V : Set E) := Submodule.isClosed_topologicalClosure _
  have hsep : TopologicalSpace.IsSeparable (V : Set E) := by
    simpa only [V, Submodule.topologicalClosure_coe] using (ht.span (R := ℤ)).closure
  have : SecondCountableTopology V := hsep.secondCountableTopology
  have hmem : ∀ x ∈ t, x ∈ V := fun x hx ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
  obtain ⟨r, hr, hfix⟩ := hV.measurableSet.exists_measurable_proj ⟨0, V.zero_mem⟩
  have hfix_ae {f : Ω → E} (hf : AEStronglyMeasurable f μ)
      (hft : Set.range (hf.mk f) ⊆ t) : ∀ᵐ ω ∂μ, (r (f ω) : E) = f ω := by
    filter_upwards [hf.ae_eq_mk] with ω hω
    rw [hω]
    exact congrArg Subtype.val (hfix ⟨_, hmem _ (hft (Set.mem_range_self ω))⟩)
  have hx (i : ℕ) : ∀ᵐ ω ∂μ, (r (X i ω) : E) = X i ω :=
    hfix_ae (hX i) fun _ hx ↦ Or.inr (Set.mem_iUnion.2 ⟨i, hx⟩)
  have hgv : ∀ᵐ ω ∂μ, (r (g ω) : E) = g ω :=
    hfix_ae hg fun _ hx ↦ Or.inl hx
  have heq : ∀ᵐ ω ∂μ, ∀ n,
      ((partialSum (fun i ↦ r ∘ X i) n ω : V) : E) = partialSum X n ω := by
    filter_upwards [ae_all_iff.2 hx] with ω hω n
    simp only [partialSum_apply, Function.comp_apply, Submodule.coe_sum, hω]
  -- Apply Lévy in the separable subspace and transfer along its isometric inclusion.
  have hv : TendstoInMeasure μ (partialSum (fun i ↦ r ∘ X i)) atTop (r ∘ g) := by
    rw [tendstoInMeasure_iff_dist] at h ⊢
    intro ε hε
    convert h ε hε using 1
    ext n
    apply measure_congr
    filter_upwards [heq, hgv] with ω hω hgω
    simp only [Subtype.dist_eq, hω, Function.comp_apply, hgω]
  have hiV := hind.comp (fun _ ↦ r) (fun _ ↦ hr)
  have ha := hiV.ae_tendsto_partialSum_of_tendstoInMeasure
    (fun i ↦ hr.comp_aemeasurable (hX i).aemeasurable) hv
  filter_upwards [ha, heq, hgv] with ω hω heω hgω
  simpa only [Function.comp_apply, hgω] using
    ((continuous_subtypeVal.tendsto _).comp hω).congr' (.of_forall heω)

end ProbabilityTheory.iIndepFun
