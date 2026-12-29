/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Expansive.EntropyExpansive
import TauCeti.Dynamics.Entropy.Pressure.LowerBound
import TauCeti.Dynamics.TopologicalEntropy.OrbitTracking

/-!
# Pressure of entropy-expansive maps at a single scale

Let `T` be a continuous map of a compact pseudometric space which is entropy-expansive at scale
`ε`. At every positive scale `δ` with `2 * δ ≤ ε`, the topological pressure of any potential
`φ : X → ℝ` equals the exponential growth rate of the pressure sums at the closed entourage
`{p | dist p.1 p.2 ≤ δ}` (`TauCeti.IsEntropyExpansive.topologicalPressure_eq_netPressureEntourage`).

From any finite `(n, η)`-net `E`, a greedy selection ordered by decreasing Birkhoff sum extracts an
`(n, δ)`-net `M ⊆ E` such that every `y ∈ E` stays within `2 * δ ≤ ε` of some `z ∈ M` of at least as
large weight. By `TauCeti.exists_forall_coverMincard_le_mul_exp_pow`, for every `b > 0` each fiber
about `z ∈ M` has cardinality at most `C * exp b ^ n`, independent of `n` and `z`. Thus the pressure
sum at scale `η` is at most `C * exp b ^ n` times that at scale `δ`, and letting `b → 0` identifies
the growth rates.

Together with `TauCeti.exists_le_pressureNetSum_of_forall_eq_netPressureEntourage`, this yields
uniform exponential lower bounds for pressure sums and net cardinalities of continuous potentials
with the Bowen property.

## Main results

* `TauCeti.IsEntropyExpansive.topologicalPressure_eq_netPressureEntourage`: the pressure of an
  entropy-expansive map at scale `ε` is computed at every closed scale `0 < δ` with `2 * δ ≤ ε`.
* `TauCeti.IsEntropyExpansive.exists_le_pressureNetSum`: uniform exponential lower bound
  `exp (n P) ≤ C * pressureNetSum T φ {p | dist p.1 p.2 ≤ δ} n` for small `δ`.
* `TauCeti.IsEntropyExpansive.exists_le_netMaxcard`: the case `φ = 0`, bounding `netMaxcard` below
  by `C⁻¹ * exp (n h)`.

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331.
-/

public section

open Dynamics ExpGrowth Filter Set
open scoped ENNReal

namespace TauCeti

section Helpers

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- From a finite set `E`, greedily select a subset `M` forming an `(n, δ)`-net such that every
`y ∈ E` has a representative `z ∈ M` whose orbit stays `2 * δ`-close to that of `y` for `n` steps
and whose weight satisfies `w y ≤ w z`. -/
private theorem exists_subset_isDynNetIn_of_finset (w : X → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (E : Finset X) :
    ∃ M ⊆ E, IsDynNetIn T univ {p | dist p.1 p.2 ≤ δ} n M ∧
      ∀ y ∈ E, ∃ z ∈ M, (∀ k < n, dist (T^[k] z) (T^[k] y) ≤ 2 * δ) ∧ w y ≤ w z := by
  classical
  set B : X → Set X := fun x ↦ (dynEntourage T {p | dist p.1 p.2 ≤ δ} n).inv.ball x
  have hmem_self (x : X) : x ∈ B x := by
    simp [B, SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, hδ]
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | ind m ih =>
    rcases E.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.Subset.refl _, ⟨by simp, by simp⟩,
        fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    obtain ⟨z, hzE, hzmax⟩ := E.exists_max_image w hne
    let E' : Finset X := E.filter fun y ↦ Disjoint (B z) (B y)
    have hzE' : z ∉ E' := by
      simp only [E', Finset.mem_filter, not_and]
      intro _ hd
      exact Set.disjoint_left.1 hd (hmem_self z) (hmem_self z)
    have hlt : E'.card < m := by
      rw [← hcard]
      exact Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h ↦ hzE' (h ▸ hzE)⟩)
    obtain ⟨M', hM'sub, hM'net, hM'cov⟩ := ih E'.card hlt E' rfl
    refine ⟨insert z M', Finset.insert_subset hzE (hM'sub.trans (Finset.filter_subset _ _)),
      ⟨subset_univ _, ?_⟩, fun y hy ↦ ?_⟩
    · rw [Finset.coe_insert]
      exact hM'net.2.insert fun y hy _ ↦
        (Finset.mem_filter.1 (hM'sub hy)).2
    · by_cases hy' : y ∈ E'
      · obtain ⟨z', hz', hdist, hwy⟩ := hM'cov y hy'
        exact ⟨z', Finset.mem_insert_of_mem hz', hdist, hwy⟩
      · refine ⟨z, Finset.mem_insert_self z M', ?_, hzmax y hy⟩
        have hnd : ¬ Disjoint (B z) (B y) := fun hd ↦ hy' (Finset.mem_filter.2 ⟨hy, hd⟩)
        obtain ⟨u, huz, huy⟩ := Set.not_disjoint_iff.1 hnd
        simp only [B, SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_ofPred_eq] at huz huy
        intro k hk
        linarith [dist_triangle_right (T^[k] z) (T^[k] y) (T^[k] u), huz k hk, huy k hk]

/-- For an entropy-expansive map at scale `ε`, the pressure sum at any scale `η > 0` is bounded by
`C * exp b ^ n` times the pressure sum at any scale `δ > 0` with `2 * δ ≤ ε`, for every `b > 0`. -/
private theorem pressureNetSum_le_mul_exp_pow_mul [CompactSpace X] (φ : X → ℝ) {ε δ η b : ℝ}
    (h : IsEntropyExpansive T ε) (hT : Continuous T) (hδ : 0 < δ) (hδε : 2 * δ ≤ ε) (hη : 0 < η)
    (hb : 0 < b) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ,
      pressureNetSum T φ {p | dist p.1 p.2 ≤ η} n ≤
        (C : ℝ≥0∞) * (EReal.exp (b : EReal) ^ n * pressureNetSum T φ {p | dist p.1 p.2 ≤ δ} n) := by
  classical
  have hε : 0 ≤ ε := by linarith
  obtain ⟨C, hC₀, hC⟩ := exists_forall_coverMincard_le_mul_exp_pow hT hε (b := (b : EReal))
    (fun y ↦ by rw [isEntropyExpansive_def.1 h y]; exact EReal.coe_pos.2 hb) hη
  refine ⟨C, hC₀, fun n ↦ pressureNetSum_le_iff.2 fun E hE ↦ ?_⟩
  obtain ⟨M, -, hMnet, hMcov⟩ := exists_subset_isDynNetIn_of_finset (birkhoffSum T φ n) hδ.le n E
  choose f hfM hfdist hfw using fun y : {y // y ∈ E} ↦ hMcov y y.property
  let g (y : X) : X := if hy : y ∈ E then f ⟨y, hy⟩ else y
  have hgM : ∀ y ∈ E, g y ∈ M := fun y hy ↦ by simp [g, hy, hfM ⟨y, hy⟩]
  let w (y : X) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (birkhoffSum T φ n y))
  have hfiber (z : X) : ∑ y ∈ E with g y = z, w y ≤
      (C : ℝ≥0∞) * EReal.exp (b : EReal) ^ n * w z := by
    let F : Finset X := E.filter fun y ↦ g y = z
    have hFsub : (F : Set X) ⊆ {y | ∀ k < n, dist (T^[k] z) (T^[k] y) ≤ ε} := by
      intro y hy k hk
      obtain ⟨hyE, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      simp only [g, hyE, ↓reduceDIte]
      exact (hfdist ⟨y, hyE⟩ k hk).trans hδε
    have hsub : {p : X × X | dist p.1 p.2 < η} ⊆ {p | dist p.1 p.2 ≤ η} :=
      fun _ (hp : _ < _) ↦ hp.le
    have hFnet : IsDynNetIn T {y | ∀ k < n, dist (T^[k] z) (T^[k] y) ≤ ε}
        {p | dist p.1 p.2 < η} n F :=
      ⟨hFsub, (hE.of_entourage_subset hsub).2.subset
        (Finset.coe_subset.2 (Finset.filter_subset _ _))⟩
    have hFcard : (F.card : ℝ≥0∞) ≤ (C : ℝ≥0∞) * EReal.exp (b : EReal) ^ n :=
      (ENat.toENNReal_mono
        (hFnet.card_le_netMaxcard.trans (netMaxcard_le_coverMincard _ _ n))).trans (hC n z)
    calc ∑ y ∈ F, w y
        ≤ ∑ _y ∈ F, w z := Finset.sum_le_sum fun y hy ↦ by
          obtain ⟨hyE, rfl⟩ := Finset.mem_filter.1 hy
          simp only [w, g, hyE, ↓reduceDIte]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hfw ⟨y, hyE⟩))
      _ = (F.card : ℝ≥0∞) * w z := by simp
      _ ≤ (C : ℝ≥0∞) * EReal.exp (b : EReal) ^ n * w z := by gcongr
  calc ∑ y ∈ E, w y
      = ∑ z ∈ M, ∑ y ∈ E with g y = z, w y := (Finset.sum_fiberwise_of_maps_to hgM w).symm
    _ ≤ ∑ z ∈ M, (C : ℝ≥0∞) * EReal.exp (b : EReal) ^ n * w z :=
        Finset.sum_le_sum fun z _ ↦ hfiber z
    _ = (C : ℝ≥0∞) * (EReal.exp (b : EReal) ^ n * ∑ z ∈ M, w z) := by
        rw [← Finset.mul_sum, mul_assoc]
    _ ≤ (C : ℝ≥0∞) * (EReal.exp (b : EReal) ^ n * pressureNetSum T φ {p | dist p.1 p.2 ≤ δ} n) := by
        gcongr
        exact hMnet.sum_le_pressureNetSum

end Helpers

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {T : X → X}

/-- **Pressure of an entropy-expansive map at a single scale.** If `T` is a continuous map of a
compact pseudometric space which is entropy-expansive at scale `ε`, then for every `0 < δ` with
`2 * δ ≤ ε` the topological pressure of any potential `φ` is the growth rate of its pressure sums at
the closed entourage `{p | dist p.1 p.2 ≤ δ}`. -/
theorem IsEntropyExpansive.topologicalPressure_eq_netPressureEntourage {ε δ : ℝ}
    (h : IsEntropyExpansive T ε) (hT : Continuous T) (φ : X → ℝ) (hδ : 0 < δ) (hδε : 2 * δ ≤ ε) :
    topologicalPressure T φ = netPressureEntourage T φ {p | dist p.1 p.2 ≤ δ} := by
  refine le_antisymm ?_
    (netPressureEntourage_le_topologicalPressure (Metric.uniformity_basis_dist_le.mem_of_mem hδ))
  have hadd (b : ℝ) (hb : 0 < b) :
      topologicalPressure T φ ≤ (b : EReal) + netPressureEntourage T φ {p | dist p.1 p.2 ≤ δ} := by
    rw [topologicalPressure_eq_iSup_basis Metric.uniformity_basis_dist_le]
    refine iSup₂_le fun η hη ↦ ?_
    obtain ⟨C, _, hC⟩ := pressureNetSum_le_mul_exp_pow_mul φ h hT hδ hδε hη hb
    calc netPressureEntourage T φ {p | dist p.1 p.2 ≤ η}
        ≤ expGrowthSup ((fun n ↦ EReal.exp (b : EReal) ^ n) *
            pressureNetSum T φ {p | dist p.1 p.2 ≤ δ}) := by
          rw [netPressureEntourage_def]
          exact expGrowthSup_le_of_eventually_le (ENNReal.natCast_ne_top C) (.of_forall hC)
      _ ≤ expGrowthSup (fun n ↦ EReal.exp (b : EReal) ^ n) +
            netPressureEntourage T φ {p | dist p.1 p.2 ≤ δ} := by
          rw [netPressureEntourage_def]
          exact expGrowthSup_mul_le
            (.inl (by rw [expGrowthSup_pow, EReal.log_exp]; exact EReal.coe_ne_bot b))
            (.inl (by rw [expGrowthSup_pow, EReal.log_exp]; exact EReal.coe_ne_top b))
      _ = (b : EReal) + netPressureEntourage T φ {p | dist p.1 p.2 ≤ δ} := by
          rw [expGrowthSup_pow, EReal.log_exp]
  cases hN : netPressureEntourage T φ {p | dist p.1 p.2 ≤ δ} with
  | top => exact le_top
  | bot =>
    have := hadd 1 one_pos
    simpa [hN] using this
  | coe r =>
    refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
    cases a with
    | bot => exact absurd ha not_lt_bot
    | top => exact le_top
    | coe s =>
      have hrs : r < s := by exact_mod_cast ha
      have := hadd (s - r) (sub_pos.2 hrs)
      rw [hN, ← EReal.coe_add, sub_add_cancel] at this
      exact this

/-- **Lower bound for pressure sums of entropy-expansive maps.** Let `T` be a continuous map of a
nonempty compact pseudometric space which is entropy-expansive at scale `ε > 0`, and `φ` a
continuous potential with the Bowen property and pressure `P`. At every small scale `δ`, the
pressure sums over the `(n, δ)`-nets are at least `C⁻¹ * exp (n * P)`, with `C` independent of `n`
and `δ`. -/
theorem IsEntropyExpansive.exists_le_pressureNetSum [Nonempty X] {ε : ℝ}
    (h : IsEntropyExpansive T ε) (hε : 0 < ε) (hT : Continuous T) (φ : C(X, ℝ))
    (hφ : HasBowenProperty T φ) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (topologicalPressure T φ).toReal)) ≤
        ENNReal.ofReal C * pressureNetSum T φ {p | dist p.1 p.2 ≤ δ} n :=
  exists_le_pressureNetSum_of_forall_eq_netPressureEntourage hT φ hφ (h.coverEntropy_lt_top hT hε)
    (half_pos hε) fun _ hδ hδε ↦
      h.topologicalPressure_eq_netPressureEntourage hT φ hδ (by linarith)

/-- **Lower bound for the cardinality of nets of entropy-expansive maps.** For a continuous map of a
nonempty compact pseudometric space which is entropy-expansive at a positive scale and has
topological entropy `h`, at every small scale `δ` the largest cardinality of an `(n, δ)`-net is at
least `C⁻¹ * exp (n * h)`, with `C` independent of `n` and `δ`. -/
theorem IsEntropyExpansive.exists_le_netMaxcard [Nonempty X] {ε : ℝ}
    (h : IsEntropyExpansive T ε) (hε : 0 < ε) (hT : Continuous T) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ ε₀ → ∀ n : ℕ,
      ENNReal.ofReal (Real.exp (n * (coverEntropy T univ).toReal)) ≤
        ENNReal.ofReal C * (netMaxcard T univ {p | dist p.1 p.2 ≤ δ} n : ℝ≥0∞) := by
  simpa only [FunLike.coe_zero, pressureNetSum_zero, topologicalPressure_zero] using
    h.exists_le_pressureNetSum hε hT 0 (hasBowenProperty_const T 0)

end TauCeti
