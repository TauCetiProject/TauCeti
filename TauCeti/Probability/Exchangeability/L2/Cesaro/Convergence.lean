/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Exchangeability.L2.BlockAverages
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Exchangeability.Map
import TauCeti.Probability.Moments.Covariance.Sum
import Mathlib.MeasureTheory.Function.L2Space

/-!
# L¹ convergence of Cesàro averages of a contractable process

For a measurable real-valued observable `f` of a contractable process `X` with
`f ∘ X 0` square-integrable — in particular for any bounded `f` — the block averages

```text
(m + 1)⁻¹ ∑_{i ≤ m} f(X_{k m i})
```

converge in `L¹` to the same measurable limit, for **every** selection `k` that is injective for
all sufficiently large lengths. The selection may *move* with the length: fixed-start windows
`k m i = r + i` are one instance, and disjoint windows `k m i = c * (m + 1) + i` — which fixed
starts cannot express — are another.

The proof bounds the `L²` distance between two block averages by their lengths alone. For disjoint
blocks `Contractable.integral_sq_blockAverage_sub_of_disjoint` gives this distance exactly, and a
coordinate shared by the blocks only decreases it. The bound makes the prefixes Cauchy in Mathlib's
complete `L²` space, and shows that every such selection converges to the prefix limit, because it
depends on the block *lengths* and not on their positions. Finally,
`eLpNorm_le_eLpNorm_mul_rpow_measure_univ` turns the `L²` convergence into `L¹`
convergence, at the cost of the fixed factor `μ univ ^ (1 - 1/2)`.

The mathematical argument follows the elementary `L²` route around Theorem 1.1 in Kallenberg,
*Probabilistic Symmetries and Invariance Principles* (2005). The theorem statement is adapted
from `weighted_sums_converge_L1` in `cameronfreer/exchangeability` at commit
`e0532e59ceff23edab44dda9ab0655debbc9cc22`; the proof is rewritten around Tau Ceti's
closed-form block-average covariance API.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti

namespace Probability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The square of the distance between two `L²` representatives is the integral of the square
of their pointwise difference. -/
private theorem dist_toLp_sq_eq_integral_sq {μ : Measure Ω} {g h : Ω → ℝ}
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    dist (hg.toLp g) (hh.toLp h) ^ 2 = ∫ ω, (g ω - h ω) ^ 2 ∂μ := by
  rw [dist_eq_norm, norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hg.toLp g) (hh.toLp h), hg.coeFn_toLp, hh.coeFn_toLp]
    with ω hsub hgω hhω
  rw [hsub]
  simp [Pi.sub_apply, hgω, hhω, pow_two]

/-- For a contractable `L²` sequence the lag-one covariance never exceeds the variance. -/
private theorem zero_le_variance_sub_covariance_of_contractable {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : Contractable μ Y) (hY_L2 : ∀ i, MemLp (Y i) 2 μ) :
    0 ≤ Var[Y 0; μ] - cov[Y 0, Y 1; μ] := by
  have hvar := hY.variance_coord_eq (hY_L2 1).aestronglyMeasurable.aemeasurable
    (hY_L2 0).aestronglyMeasurable.aemeasurable
  linarith [le_abs_self cov[Y 0, Y 1; μ], abs_covariance_le_add_variance (hY_L2 0) (hY_L2 1)]

/-- The covariance of two block averages is at least the common off-diagonal covariance: a
coordinate shared by the blocks contributes its variance, which is no smaller. -/
private theorem covariance_le_covariance_blockAverage {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : Contractable μ Y) (hY_L2 : ∀ i, MemLp (Y i) 2 μ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (k : Fin n → ℕ) (k' : Fin m → ℕ) :
    cov[Y 0, Y 1; μ] ≤ cov[blockAverage Y k, blockAverage Y k'; μ] := by
  have hmeas (i : ℕ) : AEMeasurable (Y i) μ := (hY_L2 i).aestronglyMeasurable.aemeasurable
  have hle (i : Fin n) (j : Fin m) : cov[Y 0, Y 1; μ] ≤ cov[Y (k i), Y (k' j); μ] := by
    obtain h | h := eq_or_ne (k i) (k' j)
    · rw [h, covariance_self (hmeas _), hY.variance_coord_eq (hmeas _) (hmeas 0)]
      linarith [zero_le_variance_sub_covariance_of_contractable hY hY_L2]
    · exact (hY.covariance_eq_of_ne (hmeas _) (hmeas _) (hmeas 0) (hmeas 1) h zero_ne_one).ge
  rw [blockAverage_eq_smul_sum ℝ, blockAverage_eq_smul_sum ℝ, covariance_smul_left,
    covariance_smul_right, covariance_sum_sum (fun i ↦ hY_L2 (k i)) fun j ↦ hY_L2 (k' j)]
  calc
    cov[Y 0, Y 1; μ] = (n : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ _i : Fin n, ∑ _j : Fin m, cov[Y 0, Y 1; μ]) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ ≤ _ := by gcongr with i _ j _; exact hle i j

/-- Bound the `L²` distance between two block averages by the lengths of the blocks alone. The
blocks may overlap: this only decreases the distance. -/
private theorem dist_blockAverages_toLp_le {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ} (hY : Contractable μ Y)
    (hY_L2 : ∀ i, MemLp (Y i) 2 μ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {k : Fin n → ℕ} {k' : Fin m → ℕ}
    (hk : Function.Injective k) (hk' : Function.Injective k') :
    dist
        ((memLp_blockAverage k fun i ↦ hY_L2 (k i)).toLp (blockAverage Y k))
        ((memLp_blockAverage k' fun i ↦ hY_L2 (k' i)).toLp (blockAverage Y k')) ≤
      Real.sqrt ((Var[Y 0; μ] - cov[Y 0, Y 1; μ]) / n +
        (Var[Y 0; μ] - cov[Y 0, Y 1; μ]) / m) := by
  have hA := memLp_blockAverage k fun i ↦ hY_L2 (k i)
  have hB := memLp_blockAverage k' fun i ↦ hY_L2 (k' i)
  have hint (i : ℕ) : Integrable (Y i) μ := (hY_L2 i).integrable one_le_two
  have hmean : μ[blockAverage Y k - blockAverage Y k'] = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (hA.integrable one_le_two) (hB.integrable one_le_two),
      hY.integral_blockAverage (hint 0) hn fun i ↦ hint (k i),
      hY.integral_blockAverage (hint 0) hm fun i ↦ hint (k' i), sub_self]
  have hvar := variance_of_integral_eq_zero (hA.sub hB).aestronglyMeasurable.aemeasurable hmean
  rw [variance_sub hA hB, hY.variance_blockAverage hY_L2 hn hk,
    hY.variance_blockAverage hY_L2 hm hk'] at hvar
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_toLp_sq_eq_integral_sq hA hB]
  simp only [Pi.sub_apply] at hvar
  linarith [covariance_le_covariance_blockAverage hY hY_L2 hn hm k k']

/-- The prefix block averages of a contractable `L²` sequence are Cauchy in `L²`. -/
private theorem cauchySeq_blockAverage_prefix_toLp {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : ℕ → Ω → ℝ} (hY : Contractable μ Y) (hY_L2 : ∀ i, MemLp (Y i) 2 μ) :
    CauchySeq fun m : ℕ ↦
      (memLp_blockAverage (fun i : Fin (m + 1) ↦ (i : ℕ)) fun i ↦ hY_L2 i).toLp
        (blockAverage Y fun i : Fin (m + 1) ↦ (i : ℕ)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hquot : Tendsto (fun n : ℕ ↦ (Var[Y 0; μ] - cov[Y 0, Y 1; μ]) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat
      (Var[Y 0; μ] - cov[Y 0, Y 1; μ])).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hquot (Iio_mem_nhds (half_pos (sq_pos_of_pos hε))))
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  refine (dist_blockAverages_toLp_le hY hY_L2 (Nat.succ_pos n) (Nat.succ_pos m)
    Fin.val_injective Fin.val_injective).trans_lt ((Real.sqrt_lt' hε).mpr ?_)
  have hn_lt : _ < _ := hN n hn
  have hm_lt : _ < _ := hN m hm
  simp only [Nat.cast_succ]
  linarith

/-- **Compare a moving injective selection with the prefix in `L²`.** The selection `k n` may move
with the length `n + 1`; injectivity is needed only for all sufficiently large lengths, since
the conclusion is a limit.

This is where the length-only bound of `dist_blockAverages_toLp_le` earns its keep:
that bound is `√((v−c)/n + (v−c)/m)`, depending on the two block *lengths* and not on where
the blocks sit, so it applies at every length, whatever the selection does. -/
private theorem tendsto_dist_blockAverage_moving_prefix_toLp {μ : Measure Ω}
    [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ} (hY : Contractable μ Y)
    (hY_L2 : ∀ i, MemLp (Y i) 2 μ) {k : ∀ n : ℕ, Fin (n + 1) → ℕ}
    (hk : ∀ᶠ n in atTop, Function.Injective (k n)) :
    Tendsto (fun m : ℕ ↦
        dist ((memLp_blockAverage (k m) fun j ↦ hY_L2 (k m j)).toLp (blockAverage Y (k m)))
          ((memLp_blockAverage (fun i : Fin (m + 1) ↦ (i : ℕ)) fun i ↦ hY_L2 i).toLp
            (blockAverage Y fun i : Fin (m + 1) ↦ (i : ℕ))))
      atTop (𝓝 0) := by
  have hquot : Tendsto (fun m : ℕ ↦ (Var[Y 0; μ] - cov[Y 0, Y 1; μ]) / ((m : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat
      (Var[Y 0; μ] - cov[Y 0, Y 1; μ])).comp (Filter.tendsto_add_atTop_nat 1)
  have hsqrt := (hquot.add hquot).sqrt
  rw [add_zero, Real.sqrt_zero] at hsqrt
  refine squeeze_zero' (Eventually.of_forall fun m ↦ dist_nonneg) ?_ hsqrt
  filter_upwards [hk] with m hkm
  simpa only [Nat.cast_succ] using
    dist_blockAverages_toLp_le hY hY_L2 (Nat.succ_pos m) (Nat.succ_pos m) hkm Fin.val_injective

/-- A measurable observable of a contractable process whose composite with a *single* coordinate is
square-integrable has moving injective block averages converging in `L¹` to one common measurable
limit.

The selection `k m` may **move** with the length `m + 1`, and need only be injective
*eventually* — finitely many degenerate initial selections cannot affect a limit. This costs
nothing because the underlying `L²` comparison is bounded in terms of the block lengths and not
their positions. Fixed starts are the instance `fixedStart r`, with
`fixedStart_eventually_injective`.
Disjoint windows are the instance `k m j = c * (m + 1) + j`, which fixed starts cannot give:
windows from distinct fixed starts overlap once the common length exceeds the gap between them.

The limit `a` does not depend on the selection: it is the prefix limit, so every moving selection
converges to the *same* function. The successor in the length avoids assigning any special meaning
to an empty average.

Contractability makes the mapped coordinates identically distributed, so square-integrability at
coordinate `0` carries to all of them. -/
theorem weighted_sums_converge_L1_of_memLp {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} (hX : Contractable μ X) (hX_ae : ∀ i, AEMeasurable (X i) μ)
    {f : α → ℝ} (hf : Measurable f) (hf_L2 : MemLp (fun ω ↦ f (X 0 ω)) 2 μ) :
    ∃ a : Ω → ℝ, Measurable a ∧ MemLp a 1 μ ∧
      ∀ k : ∀ n : ℕ, Fin (n + 1) → ℕ, (∀ᶠ n in atTop, Function.Injective (k n)) →
        Tendsto
          (fun m ↦ ∫ ω, |blockAverage (fun i ω ↦ f (X i ω)) (k m) ω - a ω| ∂μ)
          atTop (𝓝 0) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ f (X i ω)
  have hY : Contractable μ Y := hX.map_values hf hX_ae
  have hY_ae : ∀ i, AEMeasurable (Y i) μ := fun i ↦ hf.comp_aemeasurable (hX_ae i)
  have hY_L2 : ∀ i, MemLp (Y i) 2 μ := fun i ↦
    (hY.identDistrib_coord (hY_ae 0) (hY_ae i)).memLp_snd hf_L2
  have hA_L2 : ∀ m : ℕ, MemLp (blockAverage Y fun i : Fin (m + 1) ↦ (i : ℕ)) 2 μ := fun m ↦
    memLp_blockAverage (fun i : Fin (m + 1) ↦ (i : ℕ)) fun i ↦ hY_L2 i
  let A₂ : ℕ → Lp ℝ 2 μ := fun m ↦
    (hA_L2 m).toLp (blockAverage Y fun i : Fin (m + 1) ↦ (i : ℕ))
  -- Completeness of `L²` turns the Cauchy prefixes into a limit with a measurable representative.
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : Lp ℝ 2 μ, Tendsto A₂ atTop (𝓝 a₂) :=
    cauchySeq_tendsto_of_complete (cauchySeq_blockAverage_prefix_toLp hY hY_L2)
  let a : Ω → ℝ := (Lp.aestronglyMeasurable a₂).mk a₂
  have ha₂_ae : a₂ =ᵐ[μ] a := (Lp.aestronglyMeasurable a₂).ae_eq_mk
  have ha_meas : Measurable a := (Lp.aestronglyMeasurable a₂).measurable_mk
  have ha_L2 : MemLp a 2 μ := (memLp_congr_ae ha₂_ae).mp (Lp.memLp a₂)
  have ha_toLp : ha_L2.toLp a = a₂ :=
    Lp.ext (ha_L2.coeFn_toLp.trans ha₂_ae.symm)
  refine ⟨a, ha_meas, ha_L2.mono_exponent one_le_two, fun k hk ↦ ?_⟩
  have hW_L2 : ∀ m : ℕ, MemLp (blockAverage Y (k m)) 2 μ := fun m ↦
    memLp_blockAverage (k m) fun j ↦ hY_L2 (k m j)
  let W₂ : ℕ → Lp ℝ 2 μ := fun m ↦ (hW_L2 m).toLp (blockAverage Y (k m))
  -- Every injective selection tracks the same-length prefix, so it shares the prefix limit.
  have hW₂_tendsto : Tendsto W₂ atTop (𝓝 a₂) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
      (Eventually.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall fun m ↦
        dist_triangle _ (A₂ m) _) ?_)
    simpa only [zero_add] using
      (tendsto_dist_blockAverage_moving_prefix_toLp hY hY_L2 hk).add
        (tendsto_iff_dist_tendsto_zero.mp ha₂)
  have hL2 : Tendsto (fun m : ℕ ↦
      eLpNorm (blockAverage Y (k m) - a) 2 μ) atTop (𝓝 0) := by
    rw [← Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hW_L2 a ha_L2]
    simpa only [ha_toLp] using hW₂_tendsto
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm one_le_two hL2

/-- **Bounded-observable form.** A uniform bound on `f` gives square-integrability of the composite
on a finite measure space, so this is the direct entry point for bounded observables. -/
theorem weighted_sums_converge_L1 {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} (hX : Contractable μ X) (hX_ae : ∀ i, AEMeasurable (X i) μ)
    {f : α → ℝ} (hf : Measurable f) (hf_bdd : ∃ C, ∀ x, ‖f x‖ ≤ C) :
    ∃ a : Ω → ℝ, Measurable a ∧ MemLp a 1 μ ∧
      ∀ k : ∀ n : ℕ, Fin (n + 1) → ℕ, (∀ᶠ n in atTop, Function.Injective (k n)) →
        Tendsto
          (fun m ↦ ∫ ω, |blockAverage (fun i ω ↦ f (X i ω)) (k m) ω - a ω| ∂μ)
          atTop (𝓝 0) :=
  let ⟨C, hC⟩ := hf_bdd
  weighted_sums_converge_L1_of_memLp hX hX_ae hf
    (MemLp.of_bound (hf.comp_aemeasurable (hX_ae 0)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ hC (X 0 ω)))

end Probability

end TauCeti
