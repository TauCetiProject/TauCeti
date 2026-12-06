/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Series in mixed norms

Let `gᵢ : β → Lᵖ(α, μ)`, `i ∈ ι`, be countably many almost everywhere strongly measurable families
of `Lᵖ` functions, and let `1 ≤ q` and `1 ≤ r`. If their mixed norms are summable,

`∑ᵢ ‖gᵢ‖_{L^q_b L^r_x} < ∞`, where `‖gᵢ‖_{L^q_b L^r_x} = ‖b ↦ ‖gᵢ(b)‖_{L^r(μ)}‖_{L^q(ρ)}`,

then the series `∑ᵢ gᵢ` converges, although its terms need not lie in `L^r` at every `b` and the
series need not converge in `Lᵖ`: there is `U : β → L^r(α, μ)` such that

* for almost every `b`, the partial sums `∑_{i ∈ s} gᵢ(b)` converge to `U(b)` in `L^r(μ)` along the
  finite sets `s` of indices;
* the partial sums converge to `U` in the mixed norm `L^q_b L^r_x`;
* `‖U‖_{L^q_b L^r_x} ≤ ∑ᵢ ‖gᵢ‖_{L^q_b L^r_x}`

(`MeasureTheory.exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_tsum_ne_top`). This is how a solution
of an evolution equation is assembled from frequency-localized pieces `gⱼ(t) = T(t) fⱼ` once each
piece is controlled in a mixed norm: the data `∑ⱼ fⱼ` may lie only in a completed space of
distributions, with no meaning of `T(t)` on it, while the series of the pieces converges.

Minkowski's inequality for series (`eLpNorm_tsum_le`) bounds the mixed norm of
`b ↦ ∑ᵢ ‖gᵢ(b)‖_{L^r}` by `∑ᵢ ‖gᵢ‖_{L^q_b L^r_x}`, so `∑ᵢ ‖gᵢ(b)‖_{L^r}` is finite for almost every
`b`; at such `b` the series converges absolutely in the Banach space `L^r(μ)`, with tails
`‖U(b) - ∑_{i ∈ s} gᵢ(b)‖_{L^r} ≤ ∑_{i ∉ s} ‖gᵢ(b)‖_{L^r}`
(`MeasureTheory.exists_eLpNorm_sub_sum_le_tsum_compl`). Minkowski's inequality again bounds the
mixed norm of the tails by `∑_{i ∉ s} ‖gᵢ‖_{L^q_b L^r_x}`, which tends to zero.

A square-function estimate controls the partial sums of a series without making the mixed norms of
its terms summable. If `‖∑_{i ∈ t} gᵢ‖_{L^q_b L^r_x} ≤ τ s` for the finite sets `t` disjoint from
`s`, with `τ s → 0` as `s` grows, the partial sums are Cauchy in mixed norm, and they converge in
mixed norm to some `U` with `‖U - ∑_{i ∈ s} gᵢ‖_{L^q_b L^r_x} ≤ τ s`
(`MeasureTheory.exists_eLpNorm_eLpNorm_sub_sum_le_of_disjoint`). Along an increasing sequence of
finite sets on which `τ ≤ 2^{-k}` the increments have summable mixed norms, so the first part gives
the limit, and Fatou's lemma in `b` the bounds. The typical `τ s` is `K (∑_{i ∉ s} aᵢ²)^{1/2}`
for a square-summable family `aᵢ`
(`MeasureTheory.exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_le_tsum_sq_rpow`).

## Main declarations

* `MeasureTheory.exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_tsum_ne_top`: a series of families
  with summable mixed norms converges almost everywhere in the parameter and in mixed norm.
* `MeasureTheory.exists_eLpNorm_eLpNorm_sub_sum_le_of_disjoint`: a series whose partial sums are
  Cauchy in mixed norm converges in mixed norm, and its sum is determined by the tail bounds.
* `MeasureTheory.exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_le_tsum_sq_rpow`: the same when the
  partial sums are controlled by a square sum.

## References

* A. Benedek and R. Panzone, *The space `Lᴾ`, with mixed norm*, Duke Math. J. 28 (1961), 301–324.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {α ι F : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup F]
  {p r : ℝ≥0∞} [Fact (1 ≤ r)]

variable [Fact (1 ≤ p)] {β : Type*} {mβ : MeasurableSpace β} {ρ : Measure β} {q : ℝ≥0∞}

/-- For families with summable mixed norms, `∑ᵢ ‖gᵢ(b)‖_{L^r}` is finite for almost every `b`, and
at such `b` the series `∑ᵢ gᵢ(b)` has a sum `U(b)` in `L^r` as in
`MeasureTheory.exists_eLpNorm_sub_sum_le_tsum_compl`. -/
private theorem exists_ae_tsum_lt_top_and_eLpNorm_sub_sum_le [CompleteSpace F] [Countable ι]
    (hq : 1 ≤ q) {g : ι → β → Lp F p μ} (hg : ∀ i, AEStronglyMeasurable (g i) ρ)
    (hsum : ∑' i, eLpNorm (fun b ↦ eLpNorm (g i b) r μ) q ρ ≠ ∞) :
    ∃ U : β → Lp F r μ, ∀ᵐ b ∂ρ, ∑' i, eLpNorm (g i b) r μ < ∞ ∧
      (∀ s : Finset ι, eLpNorm (⇑(U b) - ⇑(∑ i ∈ s, g i b)) r μ ≤
        ∑' i : ↥(s : Set ι)ᶜ, eLpNorm (g i b) r μ) ∧
      ∀ s : Finset ι, Tendsto
        (fun t : Finset ι ↦ eLpNorm (⇑(∑ i ∈ t, g i b) - ⇑(∑ i ∈ s, g i b)) r μ) atTop
          (𝓝 (eLpNorm (⇑(U b) - ⇑(∑ i ∈ s, g i b)) r μ)) := by
  -- Minkowski's inequality: `b ↦ ∑ᵢ ‖gᵢ(b)‖_{L^r}` has finite mixed norm, so it is finite at
  -- almost every `b`.
  have hfin : ∀ᵐ b ∂ρ, ∑' i, eLpNorm (g i b) r μ < ∞ :=
    TauCeti.ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le hq).ne'
      ((eLpNorm_tsum_le (fun i ↦ (hg i).aemeasurable_eLpNorm_Lp .rfl r) hq).trans_lt
        hsum.lt_top).ne
  have hex (b : β) : ∃ v : Lp F r μ, ∑' i, eLpNorm (g i b) r μ ≠ ∞ →
      (∀ s : Finset ι, eLpNorm (⇑v - ⇑(∑ i ∈ s, g i b)) r μ ≤
        ∑' i : ↥(s : Set ι)ᶜ, eLpNorm (g i b) r μ) ∧
      ∀ s : Finset ι, Tendsto
        (fun t : Finset ι ↦ eLpNorm (⇑(∑ i ∈ t, g i b) - ⇑(∑ i ∈ s, g i b)) r μ) atTop
          (𝓝 (eLpNorm (⇑v - ⇑(∑ i ∈ s, g i b)) r μ)) := by
    by_cases hb : ∑' i, eLpNorm (g i b) r μ ≠ ∞
    · obtain ⟨v, hv⟩ := exists_eLpNorm_sub_sum_le_tsum_compl hb
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨0, fun h ↦ absurd h hb⟩
  choose U hU using hex
  exact ⟨U, by filter_upwards [hfin] with b hb using ⟨hb, hU b hb.ne⟩⟩

/-- **Series with summable mixed norms.** Let `1 ≤ q`, let `1 ≤ r`, and let `gᵢ : β → Lᵖ(μ)`,
`i ∈ ι`, be countably many almost everywhere strongly measurable families whose mixed norms
`‖gᵢ‖_{L^q_b L^r_x} = ‖b ↦ ‖gᵢ(b)‖_{L^r(μ)}‖_{L^q(ρ)}` are summable. Then there is
`U : β → L^r(μ)` such that the partial sums `∑_{i ∈ s} gᵢ` converge to `U` in `L^r(μ)` at almost
every `b`, and in the mixed norm `L^q_b L^r_x`, and `‖U‖_{L^q_b L^r_x} ≤ ∑ᵢ ‖gᵢ‖_{L^q_b L^r_x}`. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_tsum_ne_top [CompleteSpace F] [Countable ι]
    (hq : 1 ≤ q) {g : ι → β → Lp F p μ} (hg : ∀ i, AEStronglyMeasurable (g i) ρ)
    (hsum : ∑' i, eLpNorm (fun b ↦ eLpNorm (g i b) r μ) q ρ ≠ ∞) :
    ∃ U : β → Lp F r μ,
      (∀ᵐ b ∂ρ, Tendsto (fun s : Finset ι ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ s, g i b)) r μ) atTop
        (𝓝 0)) ∧
      Tendsto (fun s : Finset ι ↦
        eLpNorm (fun b ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ s, g i b)) r μ) q ρ) atTop (𝓝 0) ∧
      eLpNorm (fun b ↦ ‖U b‖ₑ) q ρ ≤ ∑' i, eLpNorm (fun b ↦ eLpNorm (g i b) r μ) q ρ := by
  obtain ⟨U, hgood⟩ := exists_ae_tsum_lt_top_and_eLpNorm_sub_sum_le hq hg hsum
  -- The tails are almost everywhere measurable in `b`, as limits of the measurable functions
  -- `b ↦ ‖∑_{i ∈ t} gᵢ(b) - ∑_{i ∈ s} gᵢ(b)‖_{L^r}`.
  have hmeas (s : Finset ι) :
      AEMeasurable (fun b ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ s, g i b)) r μ) ρ := by
    refine aemeasurable_of_tendsto_metrizable_ae (atTop : Filter (Finset ι)) (fun t ↦ ?_)
      (by filter_upwards [hgood] with b hb using hb.2.2 s)
    have hG : AEStronglyMeasurable (fun b ↦ ∑ i ∈ t, g i b - ∑ i ∈ s, g i b) ρ :=
      (t.aestronglyMeasurable_fun_sum fun i _ ↦ hg i).sub
        (s.aestronglyMeasurable_fun_sum fun i _ ↦ hg i)
    exact (hG.aemeasurable_eLpNorm_Lp .rfl r).congr
      (ae_of_all _ fun b ↦ eLpNorm_congr_ae (Lp.coeFn_sub _ _))
  -- The mixed norm of the tail beyond `s` is at most `∑_{i ∉ s} ‖gᵢ‖_{L^q_b L^r_x}`.
  have htail (s : Finset ι) :
      eLpNorm (fun b ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ s, g i b)) r μ) q ρ ≤
        ∑' i : ↥(s : Set ι)ᶜ, eLpNorm (fun b ↦ eLpNorm (g i b) r μ) q ρ := by
    refine (eLpNorm_mono_eNorm_ae (hmeas s).aestronglyMeasurable ?_).trans
      (eLpNorm_tsum_le (ι := ↥(s : Set ι)ᶜ) (fun i ↦ (hg i).aemeasurable_eLpNorm_Lp .rfl r) hq)
    filter_upwards [hgood] with b hb
    simpa only [eNorm_eq_self] using hb.2.1 s
  refine ⟨U, ?_, ?_, ?_⟩
  · filter_upwards [hgood] with b hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_tsum_compl_atTop_zero hb.1.ne) (fun _ ↦ zero_le) hb.2.1
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_tsum_compl_atTop_zero hsum) (fun _ ↦ zero_le) htail
  · -- The partial sum over `∅` is `0`, and the tail beyond `∅` is the whole series.
    have hzero (b : β) :
        eLpNorm (⇑(U b) - ⇑(∑ i ∈ (∅ : Finset ι), g i b)) r μ = ‖U b‖ₑ := by
      rw [Finset.sum_empty, Lp.eNorm_def]
      exact eLpNorm_congr_ae (by
        filter_upwards [Lp.coeFn_zero (E := F) (p := p) (μ := μ)] with a ha
        rw [Pi.sub_apply, ha, Pi.zero_apply, sub_zero])
    refine le_of_eq_of_le ?_ ((htail ∅).trans (tsum_comp_le_tsum_of_injective
      Subtype.val_injective fun i ↦ eLpNorm (fun b ↦ eLpNorm (g i b) r μ) q ρ))
    simp only [hzero]

/-- If `τ` tends to `0` along the finite sets of a countable type, there is an increasing sequence
of finite sets `S k`, tending to the whole type, such that each `S k` contains a set `s` with
`τ s ≤ 2^{-k}`. -/
private theorem exists_monotone_tendsto_exists_subset_le [Countable ι] {τ : Finset ι → ℝ≥0∞}
    (hτ : Tendsto τ atTop (𝓝 0)) :
    ∃ S : ℕ → Finset ι, Monotone S ∧ Tendsto S atTop atTop ∧
      ∀ k, ∃ s ⊆ S k, τ s ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
  classical
  obtain ⟨u, hu⟩ := (atTop : Filter (Finset ι)).exists_seq_tendsto
  have hev (k : ℕ) : ∀ᶠ n : ℕ in atTop, τ (u n) ≤ (2⁻¹ : ℝ≥0∞) ^ k :=
    (hτ.comp hu).eventually
      (ge_mem_nhds (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k))
  obtain ⟨N, hN, hNτ⟩ := Filter.extraction_forall_of_eventually hev
  have haS (k : ℕ) : u (N k) ⊆ (Finset.range (k + 1)).sup fun l ↦ u (N l) :=
    Finset.le_sup (f := fun l ↦ u (N l)) (Finset.self_mem_range_succ k)
  exact ⟨fun k ↦ (Finset.range (k + 1)).sup fun l ↦ u (N l),
    fun k l hkl ↦ Finset.sup_mono (Finset.range_subset_range.2 (by omega)),
    tendsto_atTop_mono haS (hu.comp hN.tendsto_atTop), fun k ↦ ⟨_, haS k, hNτ k⟩⟩

/-- Under the hypotheses of `MeasureTheory.exists_eLpNorm_eLpNorm_sub_sum_le_of_disjoint`, along
some increasing sequence of finite sets `S k` tending to the whole type, the partial sums
`∑_{i ∈ S k} gᵢ(b)` converge in `L^r(μ)` at almost every `b`. -/
private theorem exists_ae_tendsto_eLpNorm_sub_sum_of_disjoint [CompleteSpace F] [Countable ι]
    (hq : 1 ≤ q) {g : ι → β → Lp F p μ} (hg : ∀ i, AEStronglyMeasurable (g i) ρ)
    {τ : Finset ι → ℝ≥0∞} (hτ : Tendsto τ atTop (𝓝 0)) (hτ₀ : τ ∅ ≠ ∞)
    (hdisj : ∀ t s : Finset ι, Disjoint t s →
      eLpNorm (fun b ↦ eLpNorm (⇑(∑ i ∈ t, g i b)) r μ) q ρ ≤ τ s) :
    ∃ (S : ℕ → Finset ι) (U : β → Lp F r μ), Tendsto S atTop atTop ∧
      ∀ᵐ b ∂ρ, Tendsto (fun k ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ S k, g i b)) r μ) atTop (𝓝 0) := by
  classical
  obtain ⟨S, hS_mono, hS, ha⟩ := exists_monotone_tendsto_exists_subset_le hτ
  -- The increments `G k = ∑_{i ∈ S k \ S (k - 1)} gᵢ` have summable mixed norms.
  set prev : ℕ → Finset ι := fun k ↦ if k = 0 then ∅ else S (k - 1)
  set G : ℕ → β → Lp F p μ := fun k b ↦ ∑ i ∈ S k \ prev k, g i b
  have hG_le (k : ℕ) : eLpNorm (fun b ↦ eLpNorm (G k b) r μ) q ρ ≤
      (τ ∅ + 2) * (2⁻¹ : ℝ≥0∞) ^ k := by
    rcases k with _ | k
    · simp only [G, prev, ↓reduceIte, pow_zero, mul_one]
      exact (hdisj _ ∅ (Finset.disjoint_empty_right _)).trans le_self_add
    · simp only [G, prev, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      obtain ⟨s, hsS, hsτ⟩ := ha k
      calc _ ≤ τ s := hdisj _ _ (Finset.disjoint_of_subset_right hsS Finset.sdiff_disjoint)
        _ ≤ (2⁻¹ : ℝ≥0∞) ^ k := hsτ
        _ = 2 * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
          rw [pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero
            ENNReal.ofNat_ne_top, mul_one]
        _ ≤ (τ ∅ + 2) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by gcongr; exact le_add_self
  have hsum : ∑' k, eLpNorm (fun b ↦ eLpNorm (G k b) r μ) q ρ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hG_le)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hτ₀, ENNReal.ofNat_ne_top⟩)
      (ENNReal.inv_ne_top.2 (by norm_num))
  have hpartial (k : ℕ) (b : β) : ∑ l ∈ Finset.range (k + 1), G l b = ∑ i ∈ S k, g i b := by
    induction k with
    | zero => simp [G, prev]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [G, prev, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [add_comm, Finset.sum_sdiff (hS_mono k.le_succ)]
  obtain ⟨U, hae, -, -⟩ := exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_tsum_ne_top (r := r) hq
    (fun k ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hg i) hsum
  refine ⟨S, U, hS, ?_⟩
  filter_upwards [hae] with b hb
  exact ((hb.comp tendsto_finset_range).comp (tendsto_add_atTop_nat 1)).congr fun k ↦
    congrArg (fun z : Lp F p μ ↦ eLpNorm (⇑(U b) - ⇑z) r μ) (hpartial k b)

omit [Fact (1 ≤ r)] in
/-- If `U` is the almost everywhere limit of the partial sums `∑_{i ∈ S k} gᵢ` along a sequence of
finite sets tending to the whole type, and `τ s` bounds the mixed norms of the partial sums over
the sets disjoint from `s`, then `‖U - ∑_{i ∈ s₀} gᵢ‖_{L^q_b L^r_x} ≤ τ s₀` for every finite `s₀`,
by Fatou's lemma. -/
private theorem eLpNorm_eLpNorm_sub_sum_le_of_disjoint {g : ι → β → Lp F p μ}
    (hg : ∀ i, AEStronglyMeasurable (g i) ρ) {τ : Finset ι → ℝ≥0∞}
    (hdisj : ∀ t s : Finset ι, Disjoint t s →
      eLpNorm (fun b ↦ eLpNorm (⇑(∑ i ∈ t, g i b)) r μ) q ρ ≤ τ s)
    {S : ℕ → Finset ι} {U : β → Lp F r μ} (hS : Tendsto S atTop atTop)
    (hU : ∀ᵐ b ∂ρ, Tendsto (fun k ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ S k, g i b)) r μ) atTop (𝓝 0))
    (s₀ : Finset ι) :
    eLpNorm (fun b ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ s₀, g i b)) r μ) q ρ ≤ τ s₀ := by
  classical
  refine TauCeti.eLpNorm_ennreal_le_of_ae_tendsto
    (f := fun k b ↦ eLpNorm (⇑(∑ i ∈ S k \ s₀, g i b)) r μ) (u := atTop)
    (fun k ↦ ((Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hg i).aemeasurable_eLpNorm_Lp
      .rfl r)) ?_ (Eventually.frequently (.of_forall fun k ↦ hdisj _ _ Finset.sdiff_disjoint))
  filter_upwards [hU] with b hb
  refine (TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub hb).congr' ?_
  filter_upwards [hS.eventually (eventually_ge_atTop s₀)] with k hk
  rw [← Finset.sum_sdiff hk]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_add (∑ i ∈ S k \ s₀, g i b) (∑ i ∈ s₀, g i b)] with a ha
  simp only [Pi.sub_apply, ha, Pi.add_apply, add_sub_cancel_right]

/-- If `U` is the almost everywhere limit of the partial sums `∑_{i ∈ S k} gᵢ` along a sequence of
finite sets, and both `‖U - ∑_{i ∈ s₀} gᵢ‖_{L^q_b L^r_x}` and `‖w - ∑_{i ∈ s₀} gᵢ‖_{L^q_b L^r_x}`
are bounded by `τ s₀ → 0`, then `U(b) = w(b)` for almost every `b`. -/
private theorem ae_ae_eq_of_eLpNorm_eLpNorm_sub_sum_le (hq : 1 ≤ q) {g : ι → β → Lp F p μ}
    (hg : ∀ i, AEStronglyMeasurable (g i) ρ) {τ : Finset ι → ℝ≥0∞} (hτ : Tendsto τ atTop (𝓝 0))
    {S : ℕ → Finset ι} {U : β → Lp F r μ}
    (hU : ∀ᵐ b ∂ρ, Tendsto (fun k ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ S k, g i b)) r μ) atTop (𝓝 0))
    (hfin : ∀ s₀ : Finset ι,
      eLpNorm (fun b ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ s₀, g i b)) r μ) q ρ ≤ τ s₀)
    {w : β → Lp F p μ} (hw : AEStronglyMeasurable w ρ)
    (hwτ : ∀ s₀ : Finset ι,
      eLpNorm (fun b ↦ eLpNorm (⇑(w b - ∑ i ∈ s₀, g i b)) r μ) q ρ ≤ τ s₀) :
    ∀ᵐ b ∂ρ, ⇑(U b) =ᵐ[μ] ⇑(w b) := by
  -- `‖U - w‖ ≤ ‖U - ∑_{i ∈ s₀} gᵢ‖ + ‖w - ∑_{i ∈ s₀} gᵢ‖ ≤ 2 τ s₀`, which tends to `0`.
  set H : β → ℝ≥0∞ := fun b ↦ eLpNorm (⇑(U b) - ⇑(w b)) r μ
  have hH_meas : AEMeasurable H ρ := ENNReal.aemeasurable_of_tendsto
    (f := fun k b ↦ eLpNorm (⇑(∑ i ∈ S k, g i b) - ⇑(w b)) r μ)
    (fun k ↦ (((Finset.aestronglyMeasurable_fun_sum (S k) fun i _ ↦ hg i).sub hw
      ).aemeasurable_eLpNorm_Lp .rfl r).congr <|
        .of_forall fun b ↦ eLpNorm_congr_ae (Lp.coeFn_sub _ _))
    (by filter_upwards [hU] with b hb using
      TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub hb)
  have hH : eLpNorm H q ρ = 0 := by
    refine le_antisymm (ge_of_tendsto' (by simpa using hτ.add hτ) fun s₀ ↦ ?_) zero_le
    calc eLpNorm H q ρ
        ≤ eLpNorm ((fun b ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ s₀, g i b)) r μ) +
            fun b ↦ eLpNorm (⇑(w b - ∑ i ∈ s₀, g i b)) r μ) q ρ := by
          refine eLpNorm_mono_eNorm hH_meas.aestronglyMeasurable fun b ↦ ?_
          simp only [eNorm_eq_self, Pi.add_apply, H]
          calc eLpNorm (⇑(U b) - ⇑(w b)) r μ
              = eLpNorm ((⇑(U b) - ⇑(∑ i ∈ s₀, g i b)) +
                  (⇑(∑ i ∈ s₀, g i b) - ⇑(w b))) r μ := by
                rw [sub_add_sub_cancel]
            _ ≤ eLpNorm (⇑(U b) - ⇑(∑ i ∈ s₀, g i b)) r μ +
                eLpNorm (⇑(∑ i ∈ s₀, g i b) - ⇑(w b)) r μ :=
                eLpNorm_add_le Fact.out
            _ = _ := by
                rw [eLpNorm_sub_comm (⇑(∑ i ∈ s₀, g i b))]
                exact congrArg _ (eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm)
      _ ≤ τ s₀ + τ s₀ := (eLpNorm_add_le hq).trans (add_le_add (hfin s₀) (hwτ s₀))
  filter_upwards [(eLpNorm_eq_zero_iff (zero_lt_one.trans_le hq).ne').1 hH] with b hb
  simp only [Pi.zero_apply, H] at hb
  filter_upwards [(eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').1 hb] with a ha
  exact sub_eq_zero.1 ha

/-- **Series whose partial sums are Cauchy in mixed norm.** Let `1 ≤ q`, let `1 ≤ r`, and let
`gᵢ : β → Lᵖ(μ)`, `i ∈ ι`, be countably many almost everywhere strongly measurable families. Let `τ`
be a function of the finite sets of indices, tending to `0` along them with `τ ∅ < ∞`, that bounds
the mixed norms of the partial sums over the finite sets `t` disjoint from `s`:

`‖∑_{i ∈ t} gᵢ‖_{L^q_b L^r_x} ≤ τ s`.

Then there is `U : β → L^r(μ)` with `‖U - ∑_{i ∈ s} gᵢ‖_{L^q_b L^r_x} ≤ τ s` for every finite set
`s`, so that the partial sums converge to `U` in the mixed norm `L^q_b L^r_x`. Moreover
`U(b) = w(b)` for almost every `b`, for every almost everywhere strongly measurable
`w : β → Lᵖ(μ)` with the same bounds `‖w - ∑_{i ∈ s} gᵢ‖_{L^q_b L^r_x} ≤ τ s`. Unlike in
`MeasureTheory.exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_tsum_ne_top`, the mixed norms of the terms
need not be summable. -/
theorem exists_eLpNorm_eLpNorm_sub_sum_le_of_disjoint [CompleteSpace F] [Countable ι]
    (hq : 1 ≤ q) {g : ι → β → Lp F p μ} (hg : ∀ i, AEStronglyMeasurable (g i) ρ)
    {τ : Finset ι → ℝ≥0∞} (hτ : Tendsto τ atTop (𝓝 0)) (hτ₀ : τ ∅ ≠ ∞)
    (hdisj : ∀ t s : Finset ι, Disjoint t s →
      eLpNorm (fun b ↦ eLpNorm (⇑(∑ i ∈ t, g i b)) r μ) q ρ ≤ τ s) :
    ∃ U : β → Lp F r μ,
      (∀ s : Finset ι,
        eLpNorm (fun b ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ s, g i b)) r μ) q ρ ≤ τ s) ∧
      ∀ w : β → Lp F p μ, AEStronglyMeasurable w ρ →
        (∀ s : Finset ι,
          eLpNorm (fun b ↦ eLpNorm (⇑(w b - ∑ i ∈ s, g i b)) r μ) q ρ ≤ τ s) →
        ∀ᵐ b ∂ρ, ⇑(U b) =ᵐ[μ] ⇑(w b) := by
  obtain ⟨S, U, hS, hU⟩ := exists_ae_tendsto_eLpNorm_sub_sum_of_disjoint hq hg hτ hτ₀ hdisj
  have hfin := eLpNorm_eLpNorm_sub_sum_le_of_disjoint hg hdisj hS hU
  exact ⟨U, hfin, fun w hw hwτ ↦ ae_ae_eq_of_eLpNorm_eLpNorm_sub_sum_le hq hg hτ hU hfin hw hwτ⟩

/-- The tail `(∑_{i ∉ s} aᵢ²)^{1/2}` of a square-summable family in `[0, ∞]` tends to `0` as the
finite set `s` grows. -/
private theorem tendsto_tsum_indicator_compl_sq_rpow {a : ι → ℝ≥0∞} (ha : ∑' i, a i ^ 2 ≠ ∞) :
    Tendsto (fun s : Finset ι ↦ (∑' i, ((s : Set ι)ᶜ).indicator a i ^ 2) ^ (2⁻¹ : ℝ)) atTop
      (𝓝 0) := by
  have hind (A : Set ι) (i : ι) : A.indicator a i ^ 2 = A.indicator (fun i ↦ a i ^ 2) i := by
    by_cases h : i ∈ A <;> simp [h]
  have h0 : Tendsto (fun s : Finset ι ↦ ∑' i, ((s : Set ι)ᶜ).indicator a i ^ 2) atTop (𝓝 0) :=
    (ENNReal.tendsto_tsum_compl_atTop_zero ha).congr fun s ↦ by
      simp_rw [hind]
      exact tsum_subtype ((s : Set ι)ᶜ) fun i ↦ a i ^ 2
  have h := ((ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).tendsto 0).comp h0
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h

/-- **Series controlled by a square sum.** Let `1 ≤ q`, let `1 ≤ r`, let `gᵢ : β → Lᵖ(μ)`,
`i ∈ ι`, be countably many almost everywhere strongly measurable families, and let `aᵢ ∈ [0, ∞]`
be square-summable. Suppose that the partial sums over finite sets `t` of indices satisfy

`‖∑_{i ∈ t} gᵢ‖_{L^q_b L^r_x} ≤ K (∑_{i ∈ t} aᵢ²)^{1/2}`

with `K < ∞`. Then the partial sums `∑_{i ∈ s} gᵢ` converge in the mixed norm `L^q_b L^r_x`, along
the finite sets `s`, to some `U : β → L^r(μ)`, with `‖U‖_{L^q_b L^r_x} ≤ K (∑ᵢ aᵢ²)^{1/2}`. Moreover
`U(b) = w(b)` for almost every `b`, for every almost everywhere strongly measurable
`w : β → Lᵖ(μ)` whose differences with the partial sums obey the tail bounds
`‖w - ∑_{i ∈ s} gᵢ‖_{L^q_b L^r_x} ≤ K (∑_{i ∉ s} aᵢ²)^{1/2}`. This is the form in which a
square-function estimate for frequency-localized pieces makes their series converge. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_le_tsum_sq_rpow [CompleteSpace F]
    [Countable ι] (hq : 1 ≤ q) {g : ι → β → Lp F p μ} (hg : ∀ i, AEStronglyMeasurable (g i) ρ)
    {K : ℝ≥0∞} (hK : K ≠ ∞) {a : ι → ℝ≥0∞} (ha : ∑' i, a i ^ 2 ≠ ∞)
    (hpart : ∀ t : Finset ι, eLpNorm (fun b ↦ eLpNorm (⇑(∑ i ∈ t, g i b)) r μ) q ρ ≤
      K * (∑' i, (t : Set ι).indicator a i ^ 2) ^ (2⁻¹ : ℝ)) :
    ∃ U : β → Lp F r μ,
      Tendsto (fun s : Finset ι ↦
        eLpNorm (fun b ↦ eLpNorm (⇑(U b) - ⇑(∑ i ∈ s, g i b)) r μ) q ρ) atTop (𝓝 0) ∧
      eLpNorm (fun b ↦ ‖U b‖ₑ) q ρ ≤ K * (∑' i, a i ^ 2) ^ (2⁻¹ : ℝ) ∧
      ∀ w : β → Lp F p μ, AEStronglyMeasurable w ρ →
        (∀ s : Finset ι, eLpNorm (fun b ↦ eLpNorm (⇑(w b - ∑ i ∈ s, g i b)) r μ) q ρ ≤
          K * (∑' i, ((s : Set ι)ᶜ).indicator a i ^ 2) ^ (2⁻¹ : ℝ)) →
        ∀ᵐ b ∂ρ, ⇑(U b) =ᵐ[μ] ⇑(w b) := by
  -- `τ s` is `K` times the tail of the square sum outside `s`.
  set τ : Finset ι → ℝ≥0∞ := fun s ↦ K * (∑' i, ((s : Set ι)ᶜ).indicator a i ^ 2) ^ (2⁻¹ : ℝ)
  have hτ_empty : τ ∅ = K * (∑' i, a i ^ 2) ^ (2⁻¹ : ℝ) := by
    simp only [τ, Finset.coe_empty, Set.compl_empty, Set.indicator_univ]
  have hτ : Tendsto τ atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_tsum_indicator_compl_sq_rpow ha) (Or.inr hK)
  have hdisj (t s : Finset ι) (h : Disjoint t s) :
      eLpNorm (fun b ↦ eLpNorm (⇑(∑ i ∈ t, g i b)) r μ) q ρ ≤ τ s := by
    refine (hpart t).trans (mul_le_mul_right ?_ K)
    have hsub : (t : Set ι) ⊆ (s : Set ι)ᶜ := fun i hi his ↦ Finset.disjoint_left.1 h hi his
    exact ENNReal.rpow_le_rpow (tsum_le_tsum fun i ↦ pow_le_pow_left₀ zero_le
      (Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le) i) 2) (by norm_num)
  obtain ⟨U, hfin, hU⟩ := exists_eLpNorm_eLpNorm_sub_sum_le_of_disjoint hq hg hτ
    (by
      rw [hτ_empty]
      exact ENNReal.mul_ne_top hK (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ha)) hdisj
  refine ⟨U, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hτ
    (fun _ ↦ zero_le) hfin, le_of_eq_of_le ?_ ((hfin ∅).trans_eq hτ_empty), hU⟩
  congr 1
  ext b
  rw [Lp.eNorm_def]
  refine eLpNorm_congr_ae ?_
  rw [Finset.sum_empty]
  filter_upwards [Lp.coeFn_zero F p μ] with x hx
  rw [Pi.sub_apply, hx, Pi.zero_apply, sub_zero]

end MeasureTheory
