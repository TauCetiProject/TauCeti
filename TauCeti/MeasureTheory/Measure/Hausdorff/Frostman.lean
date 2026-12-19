/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import TauCeti.MeasureTheory.Measure.PowerBound

/-!
# Frostman's lemma

Let `K` be a compact subset of a finite-dimensional real normed space and `s ≥ 0` with
`μH[s] K ≠ 0`. **Frostman's lemma** (`TauCeti.exists_frostman_measure`) provides a finite Borel
measure `μ` carried by `K`, with `μ K ≠ 0`, such that `μ (closedBall x r) ≤ r ^ s` for every
center `x` and every radius `r`. Such a measure is the input of the lower bounds for Hausdorff
dimension by energies: a power bound on balls makes the `t`-energy of `μ` finite for every
`0 ≤ t < s` (`TauCeti.lintegral_lintegral_edist_rpow_neg_ne_top`), the converse of the energy
criterion for compact sets.

The construction takes place in `ι → ℝ` with the sup norm, through the dyadic cubes
`TauCeti.dyadicCube`, and is transported to a general space by a linear isomorphism.

* *Finite levels.* Fix `m`, choose one point of `K` in each cube of level `-m` meeting `K`, and
  consider weights on these points giving every dyadic cube of level `k ∈ [-m, 0]` total weight
  at most `(2ᵏ) ^ s`. A weight of maximal total mass, which exists by compactness, saturates at
  every point the constraint of some cube containing it, since otherwise the weight of that point
  could be raised. The maximal saturated cubes are disjoint and cover `K`, so the total mass is at
  least the sum of `(2ᵏ) ^ s` over a cover of `K` by cubes. By the lower bound for covers of any
  size (`TauCeti.exists_pos_forall_le_tsum_ediam_rpow`), this is at least a constant `c > 0`
  independent of `m`.
* *The limit.* The resulting measures are carried by `K` and have bounded mass, so by Prokhorov's
  theorem they have a weak limit point `μ`, carried by `K`, of mass at least `c`. A closed ball of
  radius `r` lies in an open ball meeting at most `2ⁿ` cubes of a level `k` with `2ᵏ ≤ 8 r`, so
  testing against a continuous function between the indicators of the two balls bounds
  `μ (closedBall x r)` by a constant times `r ^ s`. Rescaling `μ` removes the constant.

The lemma is stated for compact sets; for Borel or analytic sets, Frostman measures need a
further capacitability argument, which is not made here.

No max-flow min-cut theorem is used: the maximality of the weight takes the place of the flow
argument of Bishop and Peres, and of the explicit top-down construction of Mattila.

## Main results

* `TauCeti.exists_frostman_measure`: Frostman's lemma for compact subsets of finite-dimensional
  real normed spaces.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Lemma 3.1.1.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Theorem 8.8.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section Dyadic

variable {ι : Type*} [Fintype ι] {Z : Type*} [Fintype Z]

/-- The total weight `w` puts on the points `p z` in the dyadic cube of level `k` at
position `y`. -/
private noncomputable def cubeWeight (p : Z → ι → ℝ) (w : Z → ℝ) (k : ℤ) (y : ι → ℤ) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z => dyadicIndex k (p z) = y), w z

/-- Among the nonnegative weights on finitely many points `p z` giving every dyadic cube of a
level `k ∈ L` total weight at most `b k`, one of maximal total mass saturates, at every point,
the constraint of some cube of a level of `L` containing it. -/
private lemma exists_weight_saturated (p : Z → ι → ℝ) {L : Finset ℤ} (hL : L.Nonempty)
    {b : ℤ → ℝ} (hb : ∀ k, 0 ≤ b k) :
    ∃ w : Z → ℝ, (∀ z, 0 ≤ w z) ∧ (∀ k ∈ L, ∀ y, cubeWeight p w k y ≤ b k) ∧
      ∀ z, ∃ k ∈ L, cubeWeight p w k (dyadicIndex k (p z)) = b k := by
  classical
  set S : Set (Z → ℝ) := {w | (∀ z, 0 ≤ w z) ∧ ∀ k ∈ L, ∀ y, cubeWeight p w k y ≤ b k}
  have hcont (k : ℤ) (y : ι → ℤ) : Continuous fun w : Z → ℝ => cubeWeight p w k y :=
    continuous_finsetSum _ fun z _ => continuous_apply z
  have hclosed : IsClosed S := by
    simp only [S, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)).inter
      (isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun y =>
        isClosed_le (hcont k y) continuous_const)
  have hsingle (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (k : ℤ) (z : Z) :
      w z ≤ cubeWeight p w k (dyadicIndex k (p z)) :=
    Finset.single_le_sum (f := w) (fun z' _ => hw z') (by simp)
  obtain ⟨k₀, hk₀⟩ := hL
  -- the weights are bounded by the constraint of level `k₀`
  have hbdd : Bornology.IsBounded S := (isBounded_closedBall (x := 0) (r := b k₀)).subset
    fun w hw => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (hb k₀)).2 fun z => by
      rw [Real.norm_of_nonneg (hw.1 z)]
      exact (hsingle w hw.1 k₀ z).trans (hw.2 k₀ hk₀ _))
  obtain ⟨w, hwS, hmax⟩ := (isCompact_of_isClosed_isBounded hclosed hbdd).exists_isMaxOn
    ⟨0, fun _ => le_rfl, fun k _ y => by simp [cubeWeight, hb k]⟩
    (continuous_finsetSum Finset.univ fun z _ => continuous_apply z).continuousOn
  refine ⟨w, hwS.1, hwS.2, fun z => ?_⟩
  by_contra! hz
  -- every constraint at `z` is strict: raise the weight of `z` by the least slack `δ`
  obtain ⟨k₁, hk₁, hmin⟩ := L.exists_min_image
    (fun k => b k - cubeWeight p w k (dyadicIndex k (p z))) ⟨k₀, hk₀⟩
  set δ := b k₁ - cubeWeight p w k₁ (dyadicIndex k₁ (p z))
  have hδ : 0 < δ := sub_pos.2 ((hwS.2 k₁ hk₁ _).lt_of_ne (hz k₁ hk₁))
  have hadd (k : ℤ) (y : ι → ℤ) : cubeWeight p (w + Pi.single z δ) k y =
      cubeWeight p w k y + if dyadicIndex k (p z) = y then δ else 0 := by
    simp [cubeWeight, Finset.sum_add_distrib, Finset.sum_pi_single']
  have hmem : w + Pi.single z δ ∈ S := by
    refine ⟨fun z' => add_nonneg (hwS.1 z') ?_, fun k hk y => ?_⟩
    · by_cases h : z' = z
      · subst h
        simpa using hδ.le
      · simp [h]
    · rw [hadd]
      split_ifs with h
      · subst h
        linarith [hmin k hk]
      · simpa using hwS.2 k hk y
  have := hmax hmem
  simp [Finset.sum_add_distrib] at this
  linarith

/-- For a saturating weight, the maximal saturated cubes are disjoint and contain all the points,
so finitely many cubes of levels in `L` contain all the points and have bounds `b k` adding up
to at most the total weight. -/
private lemma exists_finset_sum_le_of_saturated (p : Z → ι → ℝ) (L : Finset ℤ) (b : ℤ → ℝ)
    {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hsat : ∀ z, ∃ k ∈ L, cubeWeight p w k (dyadicIndex k (p z)) = b k) :
    ∃ F : Finset (ℤ × (ι → ℤ)), (∀ q ∈ F, q.1 ∈ L) ∧
      (∀ z, ∃ q ∈ F, dyadicIndex q.1 (p z) = q.2) ∧ ∑ q ∈ F, b q.1 ≤ ∑ z, w z := by
  classical
  set T : Set (ℤ × (ι → ℤ)) :=
    {q | q.1 ∈ L ∧ (∃ z, dyadicIndex q.1 (p z) = q.2) ∧ cubeWeight p w q.1 q.2 = b q.1}
  have hTfin : T.Finite := ((L ×ˢ (Finset.univ : Finset Z)).image
      fun kz => (kz.1, dyadicIndex kz.1 (p kz.2))).finite_toSet.subset <| by
    rintro ⟨k, y⟩ ⟨hk, ⟨z, hz⟩, -⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(k, z), Finset.mem_product.2 ⟨hk, Finset.mem_univ _⟩, Prod.ext rfl hz⟩)
  obtain ⟨N, hN⟩ := L.bddAbove
  obtain ⟨T', hT'T, hdisj, hcov⟩ :=
    exists_subset_pairwiseDisjoint_forall_dyadicCube_subset (T := T) (N := N) fun q hq => hN hq.1
  have hT'fin := hTfin.subset hT'T
  have hF (q : ℤ × (ι → ℤ)) : q ∈ hT'fin.toFinset ↔ q ∈ T' := Set.Finite.mem_toFinset _
  refine ⟨hT'fin.toFinset, fun q hq => (hT'T ((hF q).1 hq)).1, fun z => ?_, ?_⟩
  · obtain ⟨k, hk, hkz⟩ := hsat z
    obtain ⟨q', hq', hsub⟩ := hcov (k, dyadicIndex k (p z)) ⟨hk, ⟨z, rfl⟩, hkz⟩
    exact ⟨q', (hF q').2 hq', mem_dyadicCube.1 (hsub (mem_dyadicCube_dyadicIndex k (p z)))⟩
  · -- each maximal cube is saturated, and distinct maximal cubes contain distinct points
    calc ∑ q ∈ hT'fin.toFinset, b q.1
        = ∑ q ∈ hT'fin.toFinset,
            ∑ z ∈ Finset.univ.filter (fun z => dyadicIndex q.1 (p z) = q.2), w z :=
          Finset.sum_congr rfl fun q hq => (hT'T ((hF q).1 hq)).2.2.symm
      _ = ∑ z ∈ hT'fin.toFinset.biUnion
            (fun q => Finset.univ.filter (fun z => dyadicIndex q.1 (p z) = q.2)), w z := by
          refine (Finset.sum_biUnion fun q hq q' hq' hne => ?_).symm
          exact Finset.disjoint_filter.2 fun z _ h h' => Set.disjoint_left.1
            (hdisj ((hF q).1 hq) ((hF q').1 hq') hne) (mem_dyadicCube.2 h) (mem_dyadicCube.2 h')
      _ ≤ ∑ z, w z :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hw z

omit [Fintype ι] in
/-- **Finite-level Frostman measures.** If every finite cover of a bounded set `K` by dyadic
cubes has `∑ (2ᵏ) ^ s ≥ c`, then for every `m` there is a finite measure carried by `K`, of mass
at least `c`, giving every dyadic cube of level `k ∈ [-m, 0]` measure at most `(2ᵏ) ^ s`. -/
private lemma exists_measure_dyadicCube_le [Finite ι] {K : Set (ι → ℝ)}
    (hK : Bornology.IsBounded K) {s : ℝ} {c : ℝ≥0}
    (hc : ∀ F : Finset (ℤ × (ι → ℤ)), K ⊆ ⋃ q ∈ F, dyadicCube q.1 q.2 →
      (c : ℝ≥0∞) ≤ ∑ q ∈ F, ENNReal.ofReal ((2 ^ q.1 : ℝ) ^ s)) (m : ℕ) :
    ∃ μ : Measure (ι → ℝ), IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ (c : ℝ≥0∞) ≤ μ univ ∧
      ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ 0 → ∀ y,
        μ (dyadicCube k y) ≤ ENNReal.ofReal ((2 ^ k : ℝ) ^ s) := by
  classical
  have := Fintype.ofFinite ι
  -- one point of `K` in each cube of level `-m` meeting `K`
  set Y := (hK.finite_image_dyadicIndex (-(m : ℤ))).toFinset
  have hY (y : Y) : ∃ x ∈ K, dyadicIndex (-(m : ℤ)) x = y :=
    (Set.Finite.mem_toFinset _).1 y.property
  choose p hpK hpy using hY
  set L : Finset ℤ := Finset.Icc (-(m : ℤ)) 0
  obtain ⟨w, hw0, hwL, hsat⟩ := exists_weight_saturated p (L := L) ⟨0, by simp [L]⟩
    (b := fun k => (2 ^ k : ℝ) ^ s) fun k => (Real.rpow_pos_of_pos (zpow_pos two_pos k) s).le
  set μ : Measure (ι → ℝ) := ∑ y : Y, ENNReal.ofReal (w y) • Measure.dirac (p y)
  have hμ (A : Set (ι → ℝ)) :
      μ A = ∑ y ∈ Finset.univ.filter (fun y => p y ∈ A), ENNReal.ofReal (w y) := by
    simp [μ, Measure.dirac_apply, Set.indicator_apply,
      Finset.sum_filter]
  have huniv : μ univ = ENNReal.ofReal (∑ y, w y) := by
    rw [hμ, ENNReal.ofReal_sum_of_nonneg fun y _ => hw0 y]
    simp
  refine ⟨μ, ⟨by simp [huniv]⟩, ?_, ?_, fun k hmk hk0 y => ?_⟩
  · rw [hμ]
    simp [hpK]
  · -- the maximal saturated cubes cover `K`
    obtain ⟨F, hFL, hFcov, hFsum⟩ := exists_finset_sum_le_of_saturated p L _ hw0 hsat
    have hcov : K ⊆ ⋃ q ∈ F, dyadicCube q.1 q.2 := fun x hx => by
      set y : Y := ⟨_, (Set.Finite.mem_toFinset _).2 (mem_image_of_mem _ hx)⟩
      obtain ⟨q, hq, hqx⟩ := hFcov y
      refine mem_iUnion₂.2 ⟨q, hq, mem_dyadicCube.2 ?_⟩
      rw [← hqx]
      exact dyadicIndex_eq_of_le (Finset.mem_Icc.1 (hFL q hq)).1 (hpy y).symm
    calc (c : ℝ≥0∞) ≤ ∑ q ∈ F, ENNReal.ofReal ((2 ^ q.1 : ℝ) ^ s) := hc F hcov
      _ = ENNReal.ofReal (∑ q ∈ F, (2 ^ q.1 : ℝ) ^ s) :=
          (ENNReal.ofReal_sum_of_nonneg fun q _ => (Real.rpow_pos_of_pos
            (zpow_pos two_pos _) s).le).symm
      _ ≤ μ univ := huniv ▸ ENNReal.ofReal_le_ofReal hFsum
  · rw [hμ, ← ENNReal.ofReal_sum_of_nonneg fun y _ => hw0 y]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [cubeWeight, mem_dyadicCube] using hwL k (Finset.mem_Icc.2 ⟨hmk, hk0⟩) y)

/-- A weak limit, along a filter `L ≤ atTop`, of finite measures `μs m` giving every dyadic cube of
level `k ∈ [-m, 0]` measure at most `(2ᵏ) ^ s` gives every closed ball of radius `r` with
`0 < 4 r < 1` measure at most `2ⁿ (8 r) ^ s`. -/
private lemma measure_closedBall_le_of_tendsto {s : ℝ} (hs : 0 ≤ s) {L : Filter ℕ} [L.NeBot]
    (hL : L ≤ atTop) {μs : ℕ → FiniteMeasure (ι → ℝ)} {μ : FiniteMeasure (ι → ℝ)}
    (hlim : Tendsto μs L (𝓝 μ))
    (hμs : ∀ (m : ℕ) (k : ℤ), -(m : ℤ) ≤ k → k ≤ 0 → ∀ y,
      (μs m : Measure (ι → ℝ)) (dyadicCube k y) ≤ ENNReal.ofReal ((2 ^ k : ℝ) ^ s))
    (x : ι → ℝ) {r : ℝ} (hr : 0 < r) (hr4 : 4 * r < 1) :
    (μ : Measure (ι → ℝ)) (closedBall x r) ≤
      2 ^ Fintype.card ι * ENNReal.ofReal ((8 * r) ^ s) := by
  -- a level `k ≤ 0` with `4 r < 2ᵏ ≤ 8 r`
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (by positivity : (0 : ℝ) < 4 * r) one_lt_two
  have hk0 : n + 1 ≤ 0 := by
    have : (2 : ℝ) ^ n < 2 ^ (0 : ℤ) := by simpa using hn1.trans_lt hr4
    have := (zpow_lt_zpow_iff_right₀ one_lt_two).1 this
    omega
  have hk8 : (2 : ℝ) ^ (n + 1) ≤ 8 * r := by
    rw [zpow_add_one₀ two_ne_zero]
    linarith
  obtain ⟨Y, hYcard, hY⟩ :=
    exists_card_le_ball_subset_biUnion_dyadicCube x (ρ := 2 * r) (k := n + 1) (by linarith)
  -- test against a continuous function between the indicators of the two balls
  set f := thickenedIndicator hr (closedBall x r)
  have hf (y : ι → ℝ) : (f y : ℝ≥0∞) ≤ (ball x (2 * r)).indicator 1 y := by
    by_cases hy : y ∈ ball x (2 * r)
    · rw [indicator_of_mem hy, Pi.one_apply, ENNReal.coe_le_one_iff]
      exact thickenedIndicator_le_one hr (closedBall x r) y
    · rw [indicator_of_notMem hy, thickenedIndicator_zero hr _ (by
        rwa [thickening_closedBall hr hr.le, ← two_mul]), ENNReal.coe_zero]
  have hbound : ∀ᶠ m in L, ∫⁻ y, (f y : ℝ≥0∞) ∂(μs m : Measure (ι → ℝ)) ≤
      2 ^ Fintype.card ι * ENNReal.ofReal ((8 * r) ^ s) := by
    filter_upwards [hL (eventually_ge_atTop (-(n + 1)).toNat)] with m hm
    calc ∫⁻ y, (f y : ℝ≥0∞) ∂(μs m : Measure (ι → ℝ))
        ≤ ∫⁻ y, (ball x (2 * r)).indicator 1 y ∂(μs m : Measure (ι → ℝ)) := lintegral_mono hf
      _ ≤ ∑ y ∈ Y, (μs m : Measure (ι → ℝ)) (dyadicCube (n + 1) y) := by
          rw [lintegral_indicator_one measurableSet_ball]
          exact (measure_mono hY).trans (measure_biUnion_finset_le Y _)
      _ ≤ ∑ _ ∈ Y, ENNReal.ofReal ((2 ^ (n + 1) : ℝ) ^ s) :=
          Finset.sum_le_sum fun y _ => hμs m (n + 1) (by omega) hk0 y
      _ ≤ 2 ^ Fintype.card ι * ENNReal.ofReal ((8 * r) ^ s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast hYcard
  calc (μ : Measure (ι → ℝ)) (closedBall x r)
      = ∫⁻ y, (closedBall x r).indicator 1 y ∂(μ : Measure (ι → ℝ)) :=
        (lintegral_indicator_one measurableSet_closedBall).symm
    _ ≤ ∫⁻ y, (f y : ℝ≥0∞) ∂(μ : Measure (ι → ℝ)) := lintegral_mono fun y => by
        by_cases hy : y ∈ closedBall x r
        · simp [hy, f, thickenedIndicator_one hr _ hy]
        · simp [hy]
    _ ≤ 2 ^ Fintype.card ι * ENNReal.ofReal ((8 * r) ^ s) :=
        le_of_tendsto (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hlim f) hbound

/-- If `μH[s] K ≠ 0`, the sums `∑ (2ᵏ) ^ s` over the finite covers of `K` by dyadic cubes
are bounded below by a positive constant, a dyadic cube of level `k` having diameter at most
`2ᵏ`. -/
private lemma exists_pos_le_sum_of_subset_biUnion_dyadicCube {K : Set (ι → ℝ)} {s : ℝ}
    (hs : 0 ≤ s) (h : μH[s] K ≠ 0) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ F : Finset (ℤ × (ι → ℤ)), K ⊆ ⋃ q ∈ F, dyadicCube q.1 q.2 →
      (c : ℝ≥0∞) ≤ ∑ q ∈ F, ENNReal.ofReal ((2 ^ q.1 : ℝ) ^ s) := by
  obtain ⟨c, hc0, hc⟩ := exists_pos_forall_le_tsum_ediam_rpow hs h
  refine ⟨c, hc0, fun F hF => ?_⟩
  calc (c : ℝ≥0∞) ≤ ∑' q : F, ediam (dyadicCube q.val.1 q.val.2) ^ s :=
        hc F (fun q => dyadicCube q.val.1 q.val.2) (by simpa [iUnion_subtype] using hF)
    _ = ∑ q ∈ F, ediam (dyadicCube q.1 q.2) ^ s :=
        Finset.tsum_subtype F fun q => ediam (dyadicCube q.1 q.2) ^ s
    _ ≤ ∑ q ∈ F, ENNReal.ofReal ((2 ^ q.1 : ℝ) ^ s) := Finset.sum_le_sum fun q _ => by
        rw [← ENNReal.ofReal_rpow_of_nonneg (zpow_pos two_pos _).le hs]
        exact ENNReal.rpow_le_rpow (ediam_le_of_forall_dist_le fun x hx y hy =>
          (dist_lt_of_mem_dyadicCube hx hy).le) hs

omit [Fintype ι] in
/-- **The weak limit.** Finite measures carried by a compact set `K`, of mass at least `c`, giving
every dyadic cube of level `0` measure at most `1`, have a weak limit point along the hyperfilter
on `ℕ`, which is carried by `K` and has mass at least `c`. -/
private lemma exists_tendsto_hyperfilter [Finite ι] {K : Set (ι → ℝ)} (hK : IsCompact K) {c : ℝ≥0}
    {ν : ℕ → FiniteMeasure (ι → ℝ)} (hK0 : ∀ m, (ν m : Measure (ι → ℝ)) Kᶜ = 0)
    (hmass : ∀ m, (c : ℝ≥0∞) ≤ (ν m : Measure (ι → ℝ)) univ)
    (hcube : ∀ m y, (ν m : Measure (ι → ℝ)) (dyadicCube 0 y) ≤ 1) :
    ∃ μ : FiniteMeasure (ι → ℝ), Tendsto ν (hyperfilter ℕ) (𝓝 μ) ∧
      (μ : Measure (ι → ℝ)) Kᶜ = 0 ∧ (c : ℝ≥0∞) ≤ (μ : Measure (ι → ℝ)) univ := by
  have := Fintype.ofFinite ι
  -- the masses are bounded by the number of cubes of level `0` meeting `K`
  set Y := (hK.isBounded.finite_image_dyadicIndex 0).toFinset
  have hmass_le (m : ℕ) : (ν m : Measure (ι → ℝ)) univ ≤ Y.card := by
    calc (ν m : Measure (ι → ℝ)) univ
        ≤ (ν m : Measure (ι → ℝ)) K + (ν m : Measure (ι → ℝ)) Kᶜ := measure_univ_le_add_compl K
      _ ≤ ∑ y ∈ Y, (ν m : Measure (ι → ℝ)) (dyadicCube 0 y) := by
          rw [hK0 m, add_zero]
          refine (measure_mono fun x hx => mem_iUnion₂.2 ⟨_, (Set.Finite.mem_toFinset _).2
            (mem_image_of_mem _ hx), mem_dyadicCube_dyadicIndex 0 x⟩).trans
            (measure_biUnion_finset_le _ _)
      _ ≤ Y.card := (Finset.sum_le_sum fun y _ => hcube m y).trans (by simp)
  -- Prokhorov: measures of bounded mass carried by `K` form a compact set
  obtain ⟨μ, ⟨-, hμK⟩, hle⟩ := (isCompact_setOfPred_finiteMeasure_le_of_isCompact
    (Y.card : ℝ≥0) hK).ultrafilter_le_nhds (Ultrafilter.map ν (hyperfilter ℕ)) <| by
      rw [Ultrafilter.coe_map, le_principal_iff]
      refine Filter.mem_map.2 (Filter.univ_mem' fun m => ⟨?_, ?_⟩)
      · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
        exact hmass_le m
      · exact (FiniteMeasure.null_iff_toMeasure_null _ _).2 (hK0 m)
  rw [Ultrafilter.coe_map] at hle
  refine ⟨μ, hle, (FiniteMeasure.null_iff_toMeasure_null _ _).1 hμK, ?_⟩
  -- the mass is continuous for the weak topology
  rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_le_coe]
  refine ge_of_tendsto ((FiniteMeasure.continuous_mass.tendsto μ).comp hle)
    (Eventually.of_forall fun m => ?_)
  rw [Function.comp_apply, ← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
  exact hmass m

/-- **Frostman's lemma in `ι → ℝ`, up to a constant.** -/
private lemma exists_frostman_measure_pi {K : Set (ι → ℝ)} (hK : IsCompact K) {s : ℝ}
    (hs : 0 ≤ s) (h : μH[s] K ≠ 0) :
    ∃ μ : Measure (ι → ℝ), IsFiniteMeasure μ ∧ μ K ≠ 0 ∧ μ Kᶜ = 0 ∧
      ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ x r, μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ s := by
  obtain ⟨c, hc0, hcF⟩ := exists_pos_le_sum_of_subset_biUnion_dyadicCube hs h
  choose μs hfin hK0 hmass hcube using exists_measure_dyadicCube_le hK.isBounded hcF
  set ν : ℕ → FiniteMeasure (ι → ℝ) := fun m => ⟨μs m, hfin m⟩
  obtain ⟨μ, hlim, hμK, hcμ⟩ := exists_tendsto_hyperfilter (ν := ν) hK hK0 hmass
    fun m y => by simpa [ν] using hcube m 0 (by simp) le_rfl y
  refine ⟨μ, inferInstance, fun h0 => ?_, hμK, ?_⟩
  · have := (measure_univ_le_add_compl (μ := (μ : Measure (ι → ℝ))) K).trans_eq (by
      rw [h0, hμK, add_zero])
    exact (ENNReal.coe_pos.2 hc0).ne' (le_antisymm (hcμ.trans this) zero_le)
  -- the constant: small balls by the dyadic count, large balls by the total mass
  set M := (μ : Measure (ι → ℝ)) univ
  have hsplit (a : ℝ) (ha : 0 ≤ a) {r : ℝ} (hr : 0 < r) :
      ENNReal.ofReal ((a * r) ^ s) = ENNReal.ofReal (a ^ s) * ENNReal.ofReal r ^ s := by
    rw [Real.mul_rpow ha hr.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hr.le hs]
  have hC0 : (2 : ℝ≥0∞) ^ Fintype.card ι * ENNReal.ofReal (8 ^ s) ≠ 0 :=
    mul_ne_zero (by simp) (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hCtop : (2 : ℝ≥0∞) ^ Fintype.card ι * ENNReal.ofReal (8 ^ s) + M * ENNReal.ofReal (4 ^ s)
      ≠ ∞ := by simp [ENNReal.mul_eq_top, M]
  refine ⟨_, fun h0 => hC0 (add_eq_zero.1 h0).1, hCtop,
    measure_closedBall_le_mul_rpow_of_forall_pos hCtop fun x r hr => ?_⟩
  rcases lt_or_ge (4 * r) 1 with hr4 | hr4
  · calc (μ : Measure (ι → ℝ)) (closedBall x r)
        ≤ 2 ^ Fintype.card ι * ENNReal.ofReal ((8 * r) ^ s) :=
          measure_closedBall_le_of_tendsto hs Nat.hyperfilter_le_atTop hlim hcube x hr hr4
      _ ≤ _ := by
          rw [hsplit 8 (by norm_num) hr, ← mul_assoc, add_mul]
          exact le_self_add
  · calc (μ : Measure (ι → ℝ)) (closedBall x r) ≤ M * ENNReal.ofReal ((4 * r) ^ s) :=
          (measure_mono (subset_univ _)).trans (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2
            (Real.one_le_rpow hr4 hs)))
      _ ≤ _ := by
          rw [hsplit 4 (by norm_num) hr, ← mul_assoc, add_mul]
          exact le_add_self

end Dyadic

/-- **Frostman's lemma.** Let `K` be a compact subset of a finite-dimensional real normed space and
`s ≥ 0` with `μH[s] K ≠ 0`. Then there is a finite measure `μ` carried by `K`, with `μ K ≠ 0`,
such that `μ (closedBall x r) ≤ r ^ s` for every center `x` and every radius `r`. -/
theorem exists_frostman_measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsCompact K)
    {s : ℝ} (hs : 0 ≤ s) (h : μH[s] K ≠ 0) :
    ∃ μ : Measure E, IsFiniteMeasure μ ∧ μ K ≠ 0 ∧ μ Kᶜ = 0 ∧
      ∀ x r, μ (closedBall x r) ≤ ENNReal.ofReal r ^ s := by
  -- transport to `Fin n → ℝ` by a linear isomorphism `T`
  let T : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h' : μH[s] (T '' K) ≠ 0 := fun h0 => h <| by
    have := T.symm.lipschitzWith.hausdorffMeasure_image_le hs (T '' K)
    rw [T.symm_image_image, h0, mul_zero] at this
    exact le_antisymm this zero_le
  obtain ⟨ν, hνfin, hνK, hνKc, C, hC0, hCtop, hball⟩ :=
    exists_frostman_measure_pi (hK.image T.continuous) hs h'
  -- pull `ν` back to `E` and normalize by `D = C * a ^ s`, where `a` bounds the norm of `T`
  set a : ℝ := max ‖(T : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ 1
  have ha : 0 < a := lt_max_of_lt_right one_pos
  set D : ℝ≥0∞ := C * ENNReal.ofReal a ^ s
  have hD0 : D ≠ 0 :=
    mul_ne_zero hC0 (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ha) ENNReal.ofReal_ne_top).ne'
  have hDtop : D ≠ ∞ := ENNReal.mul_ne_top hCtop (ENNReal.rpow_ne_top_of_nonneg hs (by simp))
  have hmap (A : Set E) (hA : MeasurableSet A) : ν.map T.symm A = ν (T '' A) := by
    rw [Measure.map_apply T.symm.continuous.measurable hA, T.image_eq_preimage_symm]
  refine ⟨D⁻¹ • ν.map T.symm, Measure.smul_finite _ (ENNReal.inv_ne_top.2 hD0), ?_, ?_,
    fun x r => ?_⟩
  · rw [smul_apply, hmap K hK.measurableSet, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 hDtop) hνK
  · rw [smul_apply, hmap _ hK.measurableSet.compl, image_compl_eq T.bijective, hνKc, smul_zero]
  · -- `T` maps `closedBall x r` into `closedBall (T x) (a * r)`
    have hsub : T '' closedBall x r ⊆ closedBall (T x) (a * r) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_closedBall, dist_eq_norm, ← map_sub]
      have hy' : ‖y - x‖ ≤ r := mem_closedBall_iff_norm.1 hy
      calc ‖T (y - x)‖ ≤ ‖(T : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))‖ * ‖y - x‖ :=
            (T : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)).le_opNorm _
        _ ≤ a * r := mul_le_mul (le_max_left _ _) hy' (norm_nonneg _) ha.le
    rw [smul_apply, hmap _ measurableSet_closedBall, smul_eq_mul]
    calc D⁻¹ * ν (T '' closedBall x r) ≤ D⁻¹ * (C * ENNReal.ofReal (a * r) ^ s) :=
          by gcongr; exact (measure_mono hsub).trans (hball _ _)
      _ = D⁻¹ * D * ENNReal.ofReal r ^ s := by
          rw [ENNReal.ofReal_mul ha.le, ENNReal.mul_rpow_of_nonneg _ _ hs]
          ring
      _ = ENNReal.ofReal r ^ s := by rw [ENNReal.inv_mul_cancel hD0 hDtop, one_mul]

end TauCeti
