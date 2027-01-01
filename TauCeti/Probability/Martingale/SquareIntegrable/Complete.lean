/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareIntegrable.Space
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Topology.Order.Cadlag.UniformLimit

/-!
# Completeness of the space of square-integrable martingales

The space `ℳ²(E)` of square-integrable martingales with values in a Banach space `E` is complete,
for a finite measure and a filtration containing the null sets. With the inner product of
`TauCeti.Probability.Martingale.SquareIntegrable.InnerProduct`, it is a Hilbert space when `E` is.

The point is that the limit of a Cauchy sequence has càdlàg paths. By Doob's inequality, a series
which converges absolutely in `ℳ²(E)` converges almost surely, uniformly in time. The same argument
shows that a sequence converging in `ℳ²(E)` has a subsequence whose paths converge almost surely,
uniformly in time. Properties of paths which pass to uniform limits therefore define closed subsets
of `ℳ²(E)`, for instance the continuity of paths.

## Main statements

* `TauCeti.SquareIntegrable.ae_tsum_iSup_eNorm_lt_top`: if `∑ ‖Z n‖ < ∞` in `ℳ²(E)`, then almost
  surely `∑ sup_t ‖Z n t‖ < ∞`.
* `Filter.Tendsto.exists_subseq_ae_tendstoUniformly`: a convergent sequence of `ℳ²(E)` has a
  subsequence whose paths converge almost surely uniformly in time.
* `HasSum.exists_finset_ae_tendstoUniformly`: the partial sums of a series in `ℳ²(E)`, along a
  suitable sequence of finite sets of indices, converge almost surely uniformly in time.
* `HasSum.ae_apply_eq_of_hasSum`: almost surely, the value of the sum of a series in `ℳ²(E)` at a
  time `t` is the sum of the values at `t`, for every `t` at which the series of values has a sum.
* `HasSum.ae_apply_eq_of_forall_eq`: almost surely, the sums of two series in `ℳ²(E)` coincide at
  the times at which all their terms coincide.
* `TauCeti.SquareIntegrable.isClosed_setOf_ae`: a property of paths which passes to uniform limits
  defines a closed subset of `ℳ²(E)`.
* `TauCeti.SquareIntegrable.instCompleteSpace`: `ℳ²(E)` is complete.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §17.
* S.-W. He, J.-G. Wang, J.-A. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press
  and CRC Press, 1992, Chapter VI.

## Provenance

The comparison of two series, `HasSum.ae_apply_eq_of_forall_eq`, is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: lemma
`ae_coe_tsum_toSquareIntegrable_eq_of_lt` of file
`BrownianMotion/MartingaleStructure/MaximalInequality.lean` by Rémy Degenne. There two series of
single jumps are compared strictly before a random time.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace TauCeti.SquareIntegrable

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If a countable family of square-integrable martingales has summable norms in `ℳ²(E)`, then
almost surely the suprema over time of their paths are summable. -/
theorem ae_tsum_iSup_eNorm_lt_top {κ : Type*} [Countable κ] {Z : κ → SquareIntegrable E P 𝓕}
    (hZ : ∑' n, ‖Z n‖ₑ ≠ ∞) : ∀ᵐ ω ∂P, ∑' n, ⨆ t, ‖Z n t ω‖ₑ < ∞ :=
  ae_tsum_lt_top_of_eLpNorm_le one_le_two (b := fun n ↦ 2 * ‖Z n‖ₑ)
    (by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hZ)
    fun n ↦ (Z n).eLpNorm_iSup_eNorm_le

/-- A sequence of square-integrable martingales whose distances to `Y` in `ℳ²(E)` are summable
converges to `Y` almost surely, uniformly in time. -/
theorem ae_tendstoUniformly_of_tsum_ne_top {X : ℕ → SquareIntegrable E P 𝓕}
    {Y : SquareIntegrable E P 𝓕} (h : ∑' n, ‖X n - Y‖ₑ ≠ ∞) :
    ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ X n t ω) (Y · ω) atTop := by
  filter_upwards [ae_tsum_iSup_eNorm_lt_top h, ae_all_iff.2 fun n ↦ coeFn_sub (X n) Y]
    with ω hω hsub
  refine EMetric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [(ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne).eventually_lt_const hε]
    with n hn t
  refine lt_of_le_of_lt ?_ hn
  rw [edist_comm, eDist_eq_eNorm_sub]
  simpa [hsub n t] using le_iSup (fun t ↦ ‖(X n - Y) t ω‖ₑ) t

/-- A convergent sequence of `ℳ²(E)` has a subsequence whose paths converge almost surely, uniformly
in time. -/
theorem _root_.Filter.Tendsto.exists_subseq_ae_tendstoUniformly
    {X : ℕ → SquareIntegrable E P 𝓕} {Y : SquareIntegrable E P 𝓕} (h : Tendsto X atTop (𝓝 Y)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ X (φ n) t ω) (Y · ω) atTop := by
  obtain ⟨φ, hφ, hφX⟩ := extraction_forall_of_eventually' (P := fun n k ↦ ‖X k - Y‖ₑ < 2⁻¹ ^ n)
    fun n ↦ eventually_atTop.1 <|
      (tendsto_iff_eNorm_sub_tendsto_zero.1 h).eventually_lt_const
        (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n)
  exact ⟨φ, hφ, ae_tendstoUniformly_of_tsum_ne_top <|
    ((tsum_le_tsum fun n ↦ (hφX n).le).trans_lt
      (tsum_geometric_lt_top.2 (ENNReal.inv_lt_one.2 ENNReal.one_lt_two))).ne⟩

/-- **Series in `ℳ²(E)` converge uniformly along a sequence of partial sums.** If a countable family
of square-integrable martingales has sum `w` in `ℳ²(E)`, there is an increasing exhausting sequence
of finite sets of indices along which the partial sums of the paths converge almost surely to those
of `w`, uniformly in time. -/
theorem _root_.HasSum.exists_finset_ae_tendstoUniformly {κ : Type*} [Countable κ]
    {Z : κ → SquareIntegrable E P 𝓕} {w : SquareIntegrable E P 𝓕} (h : HasSum Z w) :
    ∃ s : ℕ → Finset κ, Monotone s ∧ Tendsto s atTop atTop ∧
      ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ ∑ k ∈ s n, Z k t ω) (w · ω) atTop := by
  obtain ⟨u, hum, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset κ)
  obtain ⟨φ, hφ, hunif⟩ := (Tendsto.comp h hu).exists_subseq_ae_tendstoUniformly
  refine ⟨u ∘ φ, hum.comp hφ.monotone, hu.comp hφ.tendsto_atTop, ?_⟩
  filter_upwards [hunif, ae_all_iff.2 fun n ↦ coeFn_finsetSum (u (φ n)) Z] with ω hω hsum
  refine (tendstoUniformly_congr (.of_forall fun n ↦ funext fun t ↦ ?_)).1 hω
  simpa using hsum n t

/-- **The values of a series of square-integrable martingales.** Let `w` be the sum of the series of
the `Z k` in `ℳ²(E)`. Almost surely, at every time `t` at which the values of the `Z k` have sum
`D`, the value of `w` is `D`. -/
theorem _root_.HasSum.ae_apply_eq_of_hasSum {κ : Type*} [Countable κ]
    {Z : κ → SquareIntegrable E P 𝓕} {w : SquareIntegrable E P 𝓕} (hw : HasSum Z w) :
    ∀ᵐ ω ∂P, ∀ (t : ι) (D : E), HasSum (Z · t ω) D → w t ω = D := by
  obtain ⟨s, -, hs, hunif⟩ := hw.exists_finset_ae_tendstoUniformly
  filter_upwards [hunif] with ω hω t D hD
  have hD' : Tendsto (fun s ↦ ∑ k ∈ s, Z k t ω) atTop (𝓝 D) := hD
  exact tendsto_nhds_unique (hω.tendsto_at t) (hD'.comp hs)

/-- **Two series of square-integrable martingales coincide where their terms do.** Let `w` and `w'`
be the sums in `ℳ²(E)` of the series of the `Z k` and of the `Z' k`. Almost surely, `w` and `w'`
have the same value at every time at which `Z k` and `Z' k` have the same value for every `k`. -/
theorem _root_.HasSum.ae_apply_eq_of_forall_eq {κ : Type*} [Countable κ]
    {Z Z' : κ → SquareIntegrable E P 𝓕} {w w' : SquareIntegrable E P 𝓕} (hw : HasSum Z w)
    (hw' : HasSum Z' w') :
    ∀ᵐ ω ∂P, ∀ t, (∀ k, Z k t ω = Z' k t ω) → w t ω = w' t ω := by
  filter_upwards [(hw.sub hw').ae_apply_eq_of_hasSum, coeFn_sub w w',
    ae_all_iff.2 fun k ↦ coeFn_sub (Z k) (Z' k)] with ω hω hsub hsubZ t ht
  have h := hω t 0 (by simp [hsubZ _ t, ht])
  rwa [hsub t, Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at h

/-- If a property `p` of paths passes to uniform limits of sequences, then the square-integrable
martingales whose paths almost surely satisfy `p` form a closed subset of `ℳ²(E)`. -/
theorem isClosed_setOf_ae {p : (ι → E) → Prop}
    (hp : ∀ (f : ℕ → ι → E) (g : ι → E), (∀ n, p (f n)) → TendstoUniformly f g atTop → p g) :
    IsClosed {X : SquareIntegrable E P 𝓕 | ∀ᵐ ω ∂P, p (X · ω)} := by
  refine IsSeqClosed.isClosed fun X Y hX hXY ↦ ?_
  obtain ⟨φ, -, hφ⟩ := hXY.exists_subseq_ae_tendstoUniformly
  filter_upwards [hφ, ae_all_iff.2 fun n ↦ hX (φ n)] with ω hω hpω
  exact hp _ _ hpω hω

/-- The square-integrable martingales with almost surely continuous paths form a closed subset of
`ℳ²(E)`. -/
theorem isClosed_setOf_ae_continuous :
    IsClosed {X : SquareIntegrable E P 𝓕 | ∀ᵐ ω ∂P, Continuous (X · ω)} :=
  isClosed_setOf_ae fun _ _ hf h ↦ h.continuous (.of_forall hf)

/-! ### Completeness -/

/-- If `∑ ‖Z n‖ < ∞` in `ℳ²(E)`, there is an adapted process with càdlàg paths to which the partial
sums converge almost surely, at every time. -/
private theorem exists_stronglyAdapted_isCadlag_hasSum [𝓕.IsComplete P]
    {Z : ℕ → SquareIntegrable E P 𝓕} (hZ : ∑' n, ‖Z n‖ₑ ≠ ∞) :
    ∃ Y : ι → Ω → E, StronglyAdapted 𝓕 Y ∧ (∀ ω, IsCadlag (Y · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, HasSum (fun n ↦ Z n t ω) (Y t ω) := by
  classical
  let N : Set Ω := {ω | ¬ ∑' n, ⨆ t, ‖Z n t ω‖ₑ < ∞}
  have hN : P N = 0 := ae_iff.1 (ae_tsum_iSup_eNorm_lt_top hZ)
  -- The null set `N` belongs to every `𝓕 t`, and the process is set to `0` there.
  -- Off `N`, the series converges uniformly in time by the Weierstrass criterion.
  have hsum {ω : Ω} (hω : ω ∉ N) : Summable fun n ↦ (⨆ t, ‖Z n t ω‖ₑ).toReal :=
    ENNReal.summable_toReal (not_not.1 hω).ne
  have hle {ω : Ω} (hω : ω ∉ N) (n : ℕ) (t : ι) : ‖Z n t ω‖ ≤ (⨆ t, ‖Z n t ω‖ₑ).toReal := by
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (ne_top_of_tsum_ne_top (not_not.1 hω).ne n)
      (le_iSup (fun t ↦ ‖Z n t ω‖ₑ) t)
  refine ⟨fun t ω ↦ if ω ∈ N then 0 else ∑' n, Z n t ω, fun t ↦ ?_, fun ω ↦ ?_, ?_⟩
  · have hNt : MeasurableSet[𝓕 t] N := Filtration.IsComplete.measurableSet_of_null hN t
    let := 𝓕 t -- measurability is for `𝓕 t`, not for the ambient σ-algebra
    exact stronglyMeasurable_zero.ite hNt <| StronglyMeasurable.tsum fun n ↦
      (Z n).isSquareIntegrable.martingale.stronglyAdapted t
  · by_cases hω : ω ∈ N
    · simp [hω]
    · simp only [hω, ite_false]
      refine (tendstoUniformly_tsum_nat (hsum hω) (hle hω)).tendstoLocallyUniformly.isCadlag
        (.of_forall fun k ↦ ?_)
      simp only [← Finset.sum_fn]
      exact Finset.sum_induction _ IsCadlag (fun _ _ ↦ .add) .const
        fun n _ ↦ (Z n).isSquareIntegrable.isCadlag ω
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω t
    simpa [hω] using ((hsum hω).of_norm_bounded (hle hω · t)).hasSum

/-- If `∑ ‖Z n‖ < ∞` in `ℳ²(E)`, and if the partial sums converge almost surely, at every time, to
some adapted process with càdlàg paths, then they have a limit in `ℳ²(E)`. -/
private theorem exists_tendsto_of_ae_hasSum {Z : ℕ → SquareIntegrable E P 𝓕}
    (hZ : Summable (‖Z ·‖)) {Y : ι → Ω → E} (hYa : StronglyAdapted 𝓕 Y)
    (hYc : ∀ ω, IsCadlag (Y · ω)) (hY : ∀ᵐ ω ∂P, ∀ t, HasSum (fun n ↦ Z n t ω) (Y t ω)) :
    ∃ X : SquareIntegrable E P 𝓕, Tendsto (fun k ↦ ∑ n ∈ range k, Z n) atTop (𝓝 X) := by
  -- At each time `t`, the series converges in `L²` to `Y t`, with a tail bound uniform in `t`.
  have hle (t : ι) (n : ℕ) : ‖evalL2 E P 𝓕 t (Z n)‖ ≤ ‖Z n‖ := norm_evalL2_apply_le t (Z n)
  have hv (t : ι) : Summable fun n ↦ evalL2 E P 𝓕 t (Z n) := .of_norm_bounded hZ (hle t)
  have hvY (t : ι) : ∑' n, evalL2 E P 𝓕 t (Z n) =ᵐ[P] Y t :=
    Lp.ae_eq_of_hasSum_of_ae_hasSum (hv t).hasSum <| by
      filter_upwards [hY, ae_all_iff.2 fun n ↦ coeFn_evalL2 t (Z n)] with ω hω hω'
      simpa only [hω'] using hω t
  have htail (t : ι) (k : ℕ) : ‖evalL2 E P 𝓕 t (∑ n ∈ range k, Z n) -
      ∑' n, evalL2 E P 𝓕 t (Z n)‖ ≤ ∑' n, ‖Z (n + k)‖ := by
    rw [← (hv t).sum_add_tsum_nat_add k, map_sum, sub_add_cancel_left, norm_neg]
    exact tsum_of_norm_bounded ((summable_nat_add_iff k).2 hZ).hasSum fun n ↦ hle t _
  have hlim : Tendsto (fun k ↦ ∑' n, ‖Z (n + k)‖) atTop (𝓝 0) :=
    tendsto_sum_nat_add (‖Z ·‖)
  -- Hence `Y` is a martingale bounded in `L²`.
  have hYm : Martingale Y 𝓕 P := by
    refine martingale_of_tendsto_eLpNorm_one
      (fun k ↦ (∑ n ∈ range k, Z n).isSquareIntegrable.martingale) hYa fun t ↦
        MeasureTheory.tendsto_eLpNorm_zero_of_exponent_le one_le_two ?_
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 <| tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (htail t) hlim).congr fun k ↦ ?_
    exact eLpNorm_congr_ae ((coeFn_evalL2 t _).sub (hvY t))
  have hYs : IsSquareIntegrable Y 𝓕 P :=
    hYm.isSquareIntegrable_of_eLpNorm_le hYc (C := ENNReal.ofReal (∑' n, ‖Z n‖))
      ENNReal.ofReal_ne_top fun t ↦ by
        rw [← eLpNorm_congr_ae (hvY t), ← Lp.eNorm_def, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (tsum_of_norm_bounded hZ.hasSum (hle t))
  refine ⟨mk Y hYs.isAESquareIntegrable, tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim⟩
  refine (norm_le_iff (tsum_nonneg fun _ ↦ norm_nonneg _)).2 fun t ↦ ?_
  rw [map_sub, evalL2_mk, ← Lp.ext ((hvY t).trans (hYs.memLp_two t).coeFn_toLp.symm)]
  exact htail t k

/-- **The space of square-integrable martingales is complete.** The values lie in a Banach space,
the measure is finite, the filtration contains the null sets, and the times form a second-countable
linear order with its order topology. -/
instance instCompleteSpace [𝓕.IsComplete P] : CompleteSpace (SquareIntegrable E P 𝓕) :=
  NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun _ hZ ↦
    let ⟨_, hYa, hYc, hY⟩ :=
      exists_stronglyAdapted_isCadlag_hasSum (tsum_eNorm_ne_top_iff_summable_norm.2 hZ)
    exists_tendsto_of_ae_hasSum hZ hYa hYc hY

end TauCeti.SquareIntegrable
