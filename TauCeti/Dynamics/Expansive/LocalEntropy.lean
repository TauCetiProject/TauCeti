/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Dynamics.TopologicalEntropy.Subset
public import TauCeti.Dynamics.Expansive
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Dynamics.Entropy.Equicontinuous
import TauCeti.Dynamics.TopologicalEntropy.Basic
import TauCeti.Dynamics.TopologicalEntropy.CoverRefinement
import TauCeti.Dynamics.TopologicalEntropy.Iterate
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Entropy-expansive maps

A map is entropy-expansive at a positive scale when every infinite forward Bowen ball at that
scale has zero topological entropy. On a compact space, Bowen's theorem computes the full
entropy from covers at that single scale. The proof uses compactness to choose uniformly
bounded blocks with arbitrarily small covering growth, then concatenates their covers to
compare the fixed scale with finer entourages.

For homeomorphisms, the two-sided criterion follows by applying the block estimate after a
fixed initial segment. This accommodates systems whose two-sided Bowen balls contain
nontrivial zero-entropy subsets, such as orbit segments of expansive flows.

## References

* R. Bowen, *Entropy-expansive maps*, Trans. Amer. Math. Soc. 164 (1972), 323–331,
  Theorems 2.1 and 2.4 and Corollary 2.3.
-/

public section

open Dynamics ENNReal EReal ExpGrowth Filter Function Set
open scoped ENNReal SetRel Uniformity

namespace TauCeti

section Uniform

variable {X : Type*} [UniformSpace X]
variable {T : X → X} {U V : SetRel X X}

variable [CompactSpace X]

private theorem exists_uniform_block_covers {B : ℕ → SetRel X X} (hB : Antitone B)
    (hBc : ∀ n, IsClosed (B n)) (hT : Continuous T) (hU : U ∈ 𝓤 X) (hUo : IsOpen U)
    {a : ℝ} (ha : 0 < a) (hzero : ∀ x, coverEntropy T (SetRel.ball (⋂ n, B n) x) ≤ 0) :
    ∃ N L : ℕ, ∀ x, ∃ m : ℕ, 0 < m ∧ m ≤ L ∧ ∃ s : Finset X,
      IsDynCoverOf T ((B N).ball x) U m s ∧ (s.card : ℝ≥0∞) ≤ exp ((a : EReal) * m) := by
  classical
  have hlocal (x : X) : ∃ N m : ℕ, 0 < m ∧ ∃ s : Finset X,
      (s.card : ℝ≥0∞) ≤ exp ((a : EReal) * m) ∧ ∃ G : Set X, IsOpen G ∧ x ∈ G ∧
      ∀ z ∈ G, IsDynCoverOf T ((B N).ball z) U m s := by
    have hlt : coverEntropyEntourage T (SetRel.ball (⋂ n, B n) x) U < (a : EReal) :=
      (coverEntropyEntourage_le_coverEntropy T _ hU |>.trans (hzero x)).trans_lt
        (by exact_mod_cast ha)
    obtain ⟨m, hbound, hm⟩ :=
      ((eventually_le_exp hlt).and (eventually_gt_atTop (0 : ℕ))).exists
    have hfin : coverMincard T (SetRel.ball (⋂ n, B n) x) U m < ⊤ :=
      coverMincard_finite_of_isCompact_uniformContinuous
        ((UniformSpace.isClosed_ball x (isClosed_iInter hBc)).isCompact)
        (CompactSpace.uniformContinuous_of_continuous hT) hU m
    obtain ⟨s, hs, hcard⟩ := (coverMincard_finite_iff ..).1 hfin
    let O : Set X := ⋃ y ∈ (s : Set X), (dynEntourage T U m).ball y
    have hOo : IsOpen O := isOpen_biUnion fun y _ ↦
      UniformSpace.isOpen_ball y (isOpen.dynEntourage hT hUo m)
    have hsub : SetRel.ball (⋂ n, B n) x ⊆ O :=
      SetRel.isCover_iff_subset_iUnion_ball.1 hs
    have hdisj : Disjoint Oᶜ (⋂ n, (B n).ball x) := by
      apply disjoint_compl_left_iff.2
      simpa only [SetRel.ball_iInter] using hsub
    have hballs : Antitone fun n : ℕ ↦ (B n).ball x :=
      fun _ _ h ↦ SetRel.ball_mono (hB h) x
    obtain ⟨N, hN⟩ := hOo.isClosed_compl.isCompact.elim_directed_family_closed
      (fun n ↦ (B n).ball x) (fun n ↦ UniformSpace.isClosed_ball x (hBc n)) hdisj
      hballs.directed_ge
    let G := (Prod.snd '' (B N ∩ (Oᶜ ×ˢ univ)))ᶜ
    have hGo : IsOpen G :=
      (isClosedMap_snd_of_compactSpace _ ((hBc N).inter
        (hOo.isClosed_compl.prod isClosed_univ))).isOpen_compl
    have hG (z : X) : z ∈ G ↔ (B N).ball z ⊆ O := by
      simp [G, Set.subset_def, and_comm]
    exact ⟨N, m, hm, s, by simpa only [← hcard, ENat.toENNReal_coe] using hbound, G, hGo,
      (hG x).2 (disjoint_compl_left_iff.1 hN), fun z hz ↦
        SetRel.isCover_iff_subset_iUnion_ball.2 ((hG z).1 hz)⟩
  choose N m hm s hs G hGo hxG hcov using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover G hGo
    (fun x _ ↦ mem_iUnion.2 ⟨x, hxG x⟩)
  refine ⟨t.sup N, t.sup m, fun x ↦ ?_⟩
  obtain ⟨z, hz, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact ⟨m z, hm z, Finset.le_sup hz, s z, (hcov z x hx).monotone_subset
    (SetRel.ball_mono (hB (Finset.le_sup hz)) x), hs z⟩

end Uniform

section Combinatorics

variable {X : Type*} {T : X → X} {U V : SetRel X X}

private theorem exists_block_refinement [U.IsSymm] {S : X → X} (hST : Function.Commute S T)
    {N L : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hblock : ∀ x, ∃ m : ℕ, 0 < m ∧ m ≤ L ∧ ∃ s : Finset X,
      IsDynCoverOf T (S ⁻¹' (dynEntourage T V N).ball (S x)) U m s ∧
        (s.card : ℝ≥0∞) ≤ exp ((a : EReal) * m)) (n : ℕ) (x : X) :
    ∃ s : Finset (Set X),
      (∀ y, S y ∈ (dynEntourage T V (n + N)).ball (S x) → ∃ A ∈ s, y ∈ A) ∧
      (∀ A ∈ s, ∀ y ∈ A, ∀ z ∈ A, (y, z) ∈ dynEntourage T (U ○ U) n) ∧
      (s.card : ℝ≥0∞) ≤ exp ((a : EReal) * (n + L : ℕ)) := by
  classical
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    obtain ⟨m, hm, hL, s, hs, hcard⟩ := hblock x
    let A : X → Set X := fun y ↦ (dynEntourage T U m).ball y
    have hA {w y z : X} (hy : y ∈ A w) (hz : z ∈ A w) :
        (y, z) ∈ dynEntourage T (U ○ U) m :=
      dynEntourage_comp_subset T U U m
        (SetRel.prodMk_mem_comp hy ((dynEntourage T U m).symm hz))
    have hw : ∀ y, S y ∈ (dynEntourage T V (n + N)).ball (S x) → ∃ w ∈ s, y ∈ A w := by
      intro y hy
      obtain ⟨w, hw, hwy⟩ := hs (dynEntourage_antitone T V (Nat.le_add_left N n) hy)
      exact ⟨w, hw, hwy⟩
    by_cases hnm : n ≤ m
    · refine ⟨s.image A, ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨w, hw, hyw⟩ := hw y hy
        exact ⟨A w, Finset.mem_image_of_mem A hw, hyw⟩
      · intro C hC y hy z hz
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hC
        exact dynEntourage_antitone T (U ○ U) hnm (hA hy hz)
      · exact (Nat.cast_le.2 Finset.card_image_le).trans (hcard.trans
          (exp_monotone (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega))
            (by exact_mod_cast ha))))
    · obtain ⟨t, ht, hdiam, htc⟩ := ih (n - m) (by omega) (T^[m] x)
      have hs' : IsDynCoverOf T (S ⁻¹' (dynEntourage T V (n + N)).ball (S x)) U m s :=
        hs.monotone_subset (preimage_mono (SetRel.ball_mono
          (dynEntourage_antitone T V (Nat.le_add_left N n)) (S x)))
      have htail (y : X) (hy : S y ∈ (dynEntourage T V (n + N)).ball (S x)) :
          ∃ B ∈ t, T^[m] y ∈ B := by
        apply ht
        rw [(hST.iterate_right m).eq y, (hST.iterate_right m).eq x]
        rw [mem_ball_dynEntourage] at hy ⊢
        intro k hk
        simpa only [← iterate_add_apply] using hy (k + m) (by omega)
      obtain ⟨r, hr, hrd, hrc⟩ := hs'.exists_refinement_add htail hdiam
      have heq : m + (n - m) = n := by omega
      refine ⟨r, hr, heq ▸ hrd, ?_⟩
      calc
        _ ≤ (s.card : ℝ≥0∞) * t.card := by exact_mod_cast hrc
        _ ≤ exp ((a : EReal) * m) * exp ((a : EReal) * (n - m + L : ℕ)) := mul_le_mul' hcard htc
        _ = _ := by
          have heq : m + (n - m + L) = n + L := by omega
          rw [← exp_add, ← EReal.coe_natCast, ← EReal.coe_natCast, ← EReal.coe_natCast,
            ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← mul_add, ← Nat.cast_add, heq,
            EReal.coe_mul, EReal.coe_natCast]

private theorem coverMincard_le_mul_of_block_covers [U.IsSymm] {N L : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hblock : ∀ x, ∃ m : ℕ, 0 < m ∧ m ≤ L ∧ ∃ s : Finset X,
      IsDynCoverOf T ((dynEntourage T V N).ball x) U m s ∧
        (s.card : ℝ≥0∞) ≤ exp ((a : EReal) * m)) (n : ℕ) :
    (coverMincard T univ (U ○ U) n : ℝ≥0∞) ≤
      exp ((a : EReal) * (n + L : ℕ)) * coverMincard T univ V (n + N) := by
  classical
  by_cases hfin : coverMincard T univ V (n + N) < ⊤
  · obtain ⟨t, ht, hcard⟩ := (coverMincard_finite_iff ..).1 hfin
    choose s hs hdiam hb using fun x ↦
      exists_block_refinement (Function.Commute.id_left (f := T)) ha hblock n x
    refine (ENat.toENNReal_mono (coverMincard_le_card_of_pairwise_mem
      (s := t.biUnion s) ?_ ?_)).trans ?_
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := ht hx
      obtain ⟨A, hA, hxA⟩ := hs y x hxy
      exact ⟨A, Finset.mem_biUnion.2 ⟨y, hy, hA⟩, hxA⟩
    · intro A hA
      obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.1 hA
      exact hdiam y A hy
    · rw [← hcard]
      simp only [ENat.toENNReal_coe]
      rw [mul_comm, ← _root_.nsmul_eq_mul, ← Finset.sum_const]
      exact (by exact_mod_cast Finset.card_biUnion_le : ((t.biUnion s).card : ℝ≥0∞) ≤
        ∑ x ∈ t, ((s x).card : ℝ≥0∞)).trans (Finset.sum_le_sum fun x _ ↦ hb x)
  · rw [not_lt_top_iff.1 hfin, ENat.toENNReal_top,
      ENNReal.mul_top (by
        rw [ne_eq, EReal.exp_eq_zero_iff, ← EReal.coe_natCast, ← EReal.coe_mul]
        exact EReal.coe_ne_bot _)]
    exact le_top

end Combinatorics

section FixedScale

variable {X : Type*} [UniformSpace X] [CompactSpace X] {T : X → X} {V : SetRel X X}

/-- Bowen's fixed-scale entropy theorem. If every infinite forward ball of a closed
entourage has zero entropy, covers at that entourage compute the full topological entropy. -/
theorem coverEntropy_eq_coverEntropyEntourage_of_forall_zero (hT : Continuous T)
    (hV : V ∈ 𝓤 X) (hVc : IsClosed V)
    (hzero : ∀ x, coverEntropy T (SetRel.ball (⋂ n, dynEntourage T V n) x) = 0) :
    coverEntropy T univ = coverEntropyEntourage T univ V := by
  refine le_antisymm ?_ (coverEntropyEntourage_le_coverEntropy T univ hV)
  refine EReal.le_of_forall_lt_iff_le.1 fun b hb ↦ ?_
  obtain ⟨c, hc, hcb⟩ := EReal.exists_between_coe_real hb
  rw [coverEntropy_eq_iSup_basis uniformity_hasBasis_open T univ]
  refine iSup₂_le fun W hW ↦ ?_
  obtain ⟨U, hU, hUo, hUs, hUW⟩ := comp_open_symm_mem_uniformity_sets hW.1
  have := hUs
  have ha : 0 < b - c := sub_pos.2 (EReal.coe_lt_coe_iff.1 hcb)
  obtain ⟨N, L, hblock⟩ := exists_uniform_block_covers (dynEntourage_antitone T V)
    (hVc.dynEntourage hT) hT hU hUo ha (fun x ↦ (hzero x).le)
  have hmono : Monotone fun n ↦ (coverMincard T univ V n : ℝ≥0∞) :=
    ENat.toENNReal_mono.comp (coverMincard_monotone_time T univ V)
  calc
    coverEntropyEntourage T univ W ≤ coverEntropyEntourage T univ (U ○ U) :=
      coverEntropyEntourage_antitone T univ hUW
    _ ≤ expGrowthSup (fun n ↦ exp (((b - c : ℝ) : EReal) * (n + L : ℕ)) *
          coverMincard T univ V (n + N)) :=
      expGrowthSup_monotone (coverMincard_le_mul_of_block_covers ha.le hblock)
    _ = ((b - c : ℝ) : EReal) + coverEntropyEntourage T univ V := by
      have hsplit (n : ℕ) : ((b - c : ℝ) : EReal) * (n + L : ℕ) =
          ((b - c : ℝ) : EReal) * L + ((b - c : ℝ) : EReal) * n := by
        simp only [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_add, Nat.cast_add,
          mul_add, add_comm]
      simp_rw [hsplit, exp_add, mul_assoc]
      rw [expGrowthSup_const_mul, expGrowthSup_exp_mul, hmono.expGrowthSup_comp_add,
        coverEntropyEntourage]
      · rw [ne_eq, EReal.exp_eq_zero_iff, ← EReal.coe_natCast, ← EReal.coe_mul]
        exact EReal.coe_ne_bot _
      · rw [ne_eq, EReal.exp_eq_top_iff, ← EReal.coe_natCast, ← EReal.coe_mul]
        exact EReal.coe_ne_top _
    _ ≤ b := by
      simpa only [← EReal.coe_add, _root_.sub_add_cancel] using
        add_le_add_right hc.le ((b - c : ℝ) : EReal)

end FixedScale

section Metric

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {ε δ : ℝ}

/-- A map is entropy-expansive at a positive scale if each closed infinite forward Bowen ball
at that scale has zero topological entropy. -/
def IsEntropyExpansive (T : X → X) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ x, coverEntropy T {y | ∀ k : ℕ, dist (T^[k] x) (T^[k] y) ≤ ε} = 0

/-- Characterization by the positive scale and the entropy of the infinite forward Bowen balls. -/
theorem isEntropyExpansive_iff :
    IsEntropyExpansive T ε ↔
      0 < ε ∧ ∀ x, coverEntropy T {y | ∀ k : ℕ, dist (T^[k] x) (T^[k] y) ≤ ε} = 0 :=
  (Iff.rfl)

/-- Entropy-expansiveness persists at smaller positive scales. -/
theorem IsEntropyExpansive.mono (h : IsEntropyExpansive T ε) (hδ : 0 < δ) (hδε : δ ≤ ε) :
    IsEntropyExpansive T δ := by
  obtain ⟨_, h⟩ := isEntropyExpansive_iff.1 h
  refine isEntropyExpansive_iff.2 ⟨hδ, fun x ↦ le_antisymm ?_ ?_⟩
  · rw [← h x]
    exact coverEntropy_monotone T fun y hy k ↦ (hy k).trans hδε
  · exact coverEntropy_nonneg T ⟨x, by simp [hδ.le]⟩

/-- The closed entourage at an entropy-expansive scale of a continuous map on a compact
space computes its topological entropy. -/
theorem IsEntropyExpansive.coverEntropy_eq_coverEntropyEntourage [CompactSpace X]
    (h : IsEntropyExpansive T ε) (hT : Continuous T) :
    coverEntropy T univ = coverEntropyEntourage T univ {p | dist p.1 p.2 ≤ ε} := by
  obtain ⟨hε, h⟩ := isEntropyExpansive_iff.1 h
  refine coverEntropy_eq_coverEntropyEntourage_of_forall_zero hT
    (Metric.uniformity_basis_dist_le.mem_of_mem hε)
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const) fun x ↦ ?_
  have heq : SetRel.ball (⋂ n, dynEntourage T {p | dist p.1 p.2 ≤ ε} n) x =
      {y | ∀ k : ℕ, dist (T^[k] x) (T^[k] y) ≤ ε} := by
    ext y
    simp only [SetRel.mem_ball, mem_iInter, mem_dynEntourage, mem_ofPred_eq]
    exact ⟨fun h k ↦ (dist_comm _ _).trans_le (h (k + 1) k (Nat.lt_succ_self k)),
      fun h _ k _ ↦ (dist_comm _ _).trans_le (h k)⟩
  rw [heq]
  exact h x

/-- A continuous entropy-expansive map of a compact space has finite topological entropy. -/
theorem IsEntropyExpansive.coverEntropy_lt_top [CompactSpace X]
    (h : IsEntropyExpansive T ε) (hT : Continuous T) : coverEntropy T univ < ⊤ := by
  rw [h.coverEntropy_eq_coverEntropyEntourage hT]
  exact coverEntropyEntourage_finite_of_isCompact_invariant isCompact_univ (mapsTo_univ _ _)
    (Metric.uniformity_basis_dist_le.mem_of_mem (isEntropyExpansive_iff.1 h).1)

/-- Every positive iterate of a uniformly continuous entropy-expansive map is entropy-expansive
at some positive scale bounded by the original scale. -/
theorem IsEntropyExpansive.exists_iterate (h : IsEntropyExpansive T ε) (hT : UniformContinuous T)
    {k : ℕ} (hk : 0 < k) : ∃ δ ∈ Ioc 0 ε, IsEntropyExpansive (T^[k]) δ := by
  obtain ⟨hε, hzero⟩ := isEntropyExpansive_iff.1 h
  obtain ⟨r, hr, hsub⟩ := Metric.uniformity_basis_dist_le.mem_iff.1
    (dynEntourage_mem_uniformity hT (Metric.uniformity_basis_dist_le.mem_of_mem hε) k)
  let δ := min r ε
  have hδ : 0 < δ := lt_min hr hε
  refine ⟨δ, ⟨hδ, min_le_right _ _⟩, isEntropyExpansive_iff.2 ⟨hδ, fun x ↦ ?_⟩⟩
  let F := {y | ∀ i : ℕ, dist ((T^[k])^[i] x) ((T^[k])^[i] y) ≤ δ}
  have hF : F ⊆ {y | ∀ j : ℕ, dist (T^[j] x) (T^[j] y) ≤ ε} := by
    intro y hy j
    have hpair : ((T^[k])^[j / k] x, (T^[k])^[j / k] y) ∈
        dynEntourage T {p | dist p.1 p.2 ≤ ε} k :=
      hsub ((hy (j / k)).trans (min_le_left _ _))
    have hj := mem_dynEntourage.1 hpair (j % k) (Nat.mod_lt _ hk)
    simpa only [mem_ofPred_eq, ← iterate_mul, ← iterate_add_apply, Nat.mod_add_div] using hj
  have hle : coverEntropy T F ≤ 0 := (coverEntropy_monotone T hF).trans_eq (hzero x)
  refine le_antisymm ((coverEntropy_iterate_le hk.ne' T F).trans ?_) ?_
  · simpa only [mul_zero] using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg' k)
  · exact coverEntropy_nonneg _ ⟨x, by simp [hδ.le]⟩

/-- The identity on a totally bounded pseudometric space is entropy-expansive at every
positive scale. -/
theorem isEntropyExpansive_id (hX : TotallyBounded (univ : Set X)) (hε : 0 < ε) :
    IsEntropyExpansive (id : X → X) ε :=
  isEntropyExpansive_iff.2 ⟨hε, fun x ↦ coverEntropy_id_eq_zero
    (hX.subset (subset_univ _)) ⟨x, by simp [hε.le]⟩⟩

section Homeomorph

private theorem mem_centered_window (e : X ≃ₜ X) (N : ℕ) (x y : X) :
    (e ^ (-(N : ℤ))) y ∈ (dynEntourage e {p | dist p.1 p.2 ≤ ε} (2 * N + 1)).ball
      ((e ^ (-(N : ℤ))) x) ↔
      ∀ i : ℤ, -(N : ℤ) ≤ i → i ≤ N → dist ((e ^ i) x) ((e ^ i) y) ≤ ε := by
  have htime (k : ℕ) (z : X) :
      (e : X → X)^[k] ((e ^ (-(N : ℤ))) z) = (e ^ ((k : ℤ) - N)) z := by
    rw [← Homeomorph.coe_pow, ← zpow_natCast, ← Homeomorph.mul_apply, ← zpow_add, sub_eq_add_neg]
  rw [mem_ball_dynEntourage]
  simp only [SetRel.mem_ball, mem_ofPred_eq, htime]
  refine ⟨fun h i hi h'i ↦ ?_, fun h k hk ↦
    (dist_comm _ _).trans_le (h ((k : ℤ) - N) (by omega) (by omega))⟩
  have hNonneg : 0 ≤ i + N := by omega
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hNonneg
  have he : (k : ℤ) - N = i := by omega
  rw [← he]
  exact (dist_comm _ _).trans_le (h k (by omega))

variable [CompactSpace X]

private theorem exists_centered_block_covers (e : X ≃ₜ X) {U : SetRel X X}
    (hU : U ∈ 𝓤 X) (hUo : IsOpen U) {a : ℝ} (ha : 0 < a)
    (hzero : ∀ x, coverEntropy e {y | ∀ i : ℤ, dist ((e ^ i) x) ((e ^ i) y) ≤ ε} = 0) :
    ∃ N L : ℕ, ∀ x, ∃ m : ℕ, 0 < m ∧ m ≤ L ∧ ∃ s : Finset X,
      IsDynCoverOf e ((e ^ (-(N : ℤ))) ⁻¹'
        (dynEntourage e {p | dist p.1 p.2 ≤ ε} (2 * N + 1)).ball ((e ^ (-(N : ℤ))) x))
        U m s ∧ (s.card : ℝ≥0∞) ≤ exp ((a : EReal) * m) := by
  let B (N : ℕ) : SetRel X X := (Prod.map (e ^ (-(N : ℤ))) (e ^ (-(N : ℤ)))) ⁻¹'
    dynEntourage e {p | dist p.1 p.2 ≤ ε} (2 * N + 1)
  have hB (N : ℕ) (x y : X) : y ∈ (B N).ball x ↔
      ∀ i : ℤ, -(N : ℤ) ≤ i → i ≤ N → dist ((e ^ i) x) ((e ^ i) y) ≤ ε :=
    mem_centered_window e N x y
  have hanti : Antitone B := by
    intro m n hmn p hp
    exact (hB m p.2 p.1).2 fun i hi hi' ↦ (hB n p.2 p.1).1 hp i (by omega) (by omega)
  have hclosed (N : ℕ) : IsClosed (B N) :=
    ((isClosed_le (continuous_fst.dist continuous_snd) continuous_const).dynEntourage
      e.continuous _).preimage ((e ^ (-(N : ℤ))).continuous.prodMap (e ^ (-(N : ℤ))).continuous)
  refine exists_uniform_block_covers hanti hclosed e.continuous hU hUo ha fun x ↦ ?_
  have heq : SetRel.ball (⋂ N, B N) x = {y | ∀ i : ℤ, dist ((e ^ i) x) ((e ^ i) y) ≤ ε} := by
    ext y
    simp only [SetRel.ball_iInter, mem_iInter, mem_ofPred_eq, hB]
    exact ⟨fun h i ↦ h i.natAbs i (by omega) (by omega), fun h _ i _ _ ↦ h i⟩
  rw [heq, hzero x]

omit [CompactSpace X] in
private theorem coverMincard_forward_le_mul (e : X ≃ₜ X) {U : SetRel X X} [U.IsSymm]
    {a : ℝ} (ha : 0 ≤ a) {N L : ℕ}
    (hblock : ∀ x, ∃ m : ℕ, 0 < m ∧ m ≤ L ∧ ∃ s : Finset X,
      IsDynCoverOf e ((e ^ (-(N : ℤ))) ⁻¹'
        (dynEntourage e {p | dist p.1 p.2 ≤ ε} (2 * N + 1)).ball ((e ^ (-(N : ℤ))) x))
        U m s ∧ (s.card : ℝ≥0∞) ≤ exp ((a : EReal) * m))
    {p : Finset X} (hp : IsDynCoverOf e univ U N p) (x : X) (n : ℕ) :
    (coverMincard e {y | ∀ k : ℕ, dist ((e : X → X)^[k] x) ((e : X → X)^[k] y) ≤ ε}
      (U ○ U) n : ℝ≥0∞) ≤ (p.card : ℝ≥0∞) * exp ((a : EReal) * (n + L : ℕ)) := by
  let S : X ≃ₜ X := e ^ (-(N : ℤ))
  have hS : Function.Commute S (e : X → X) := fun z ↦ by
    rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, (Commute.refl e).zpow_left]
  have hcancel (z : X) : S ((e : X → X)^[N] z) = z := by
    dsimp only [S]
    rw [← Homeomorph.coe_pow, ← zpow_natCast, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel]
    simp
  let F := {y | ∀ k : ℕ, dist ((e : X → X)^[k] x) ((e : X → X)^[k] y) ≤ ε}
  obtain ⟨s, hs, hdiam, hc⟩ := exists_block_refinement hS ha hblock n ((e : X → X)^[N] x)
  have htail (y : X) (hy : y ∈ F) :
      S ((e : X → X)^[N] y) ∈
        (dynEntourage e {q | dist q.1 q.2 ≤ ε} (n + (2 * N + 1))).ball
          (S ((e : X → X)^[N] x)) := by
    rw [hcancel, hcancel, mem_ball_dynEntourage]
    exact fun k _ ↦ (dist_comm _ _).trans_le (hy k)
  obtain ⟨r, hr, hrd, hrc⟩ := (hp.monotone_subset (subset_univ F)).exists_refinement_add
    (fun y hy ↦ hs _ (htail y hy)) hdiam
  refine (ENat.toENNReal_mono (coverMincard_le_card_of_pairwise_mem hr
    (fun C hC y hy z hz ↦ dynEntourage_antitone e _ (Nat.le_add_left n N)
      (hrd C hC y hy z hz)))).trans ?_
  simp only [ENat.toENNReal_coe]
  exact (by exact_mod_cast hrc : (r.card : ℝ≥0∞) ≤ (p.card : ℝ≥0∞) * s.card).trans
    (mul_le_mul' le_rfl hc)

private theorem coverEntropy_forward_le_zero (e : X ≃ₜ X)
    (hzero : ∀ x, coverEntropy e {y | ∀ i : ℤ, dist ((e ^ i) x) ((e ^ i) y) ≤ ε} = 0) (x : X) :
    coverEntropy e {y | ∀ k : ℕ, dist ((e : X → X)^[k] x) ((e : X → X)^[k] y) ≤ ε} ≤ 0 := by
  let F := {y | ∀ k : ℕ, dist ((e : X → X)^[k] x) ((e : X → X)^[k] y) ≤ ε}
  refine EReal.le_of_forall_lt_iff_le.1 fun a ha ↦ ?_
  have ha' : 0 < a := by exact_mod_cast ha
  rw [coverEntropy_eq_iSup_basis uniformity_hasBasis_open e F]
  refine iSup₂_le fun W hW ↦ ?_
  obtain ⟨U, hU, hUo, hUs, hUW⟩ := comp_open_symm_mem_uniformity_sets hW.1
  have := hUs
  obtain ⟨N, L, hblock⟩ := exists_centered_block_covers e hU hUo ha' hzero
  obtain ⟨p, hp⟩ := exists_isDynCoverOf_of_isCompact_uniformContinuous isCompact_univ
    (CompactSpace.uniformContinuous_of_continuous e.continuous) hU N
  have hbound := coverMincard_forward_le_mul e ha'.le hblock hp x
  calc
    coverEntropyEntourage e F W ≤ coverEntropyEntourage e F (U ○ U) :=
      coverEntropyEntourage_antitone e F hUW
    _ ≤ expGrowthSup (fun n ↦ (max 1 p.card : ℕ) * exp ((a : EReal) * (n + L : ℕ))) :=
      expGrowthSup_monotone fun n ↦ (hbound n).trans
        (mul_le_mul' (Nat.cast_le.2 (le_max_right 1 p.card)) le_rfl)
    _ = a := by
      have hexp : Monotone fun n : ℕ ↦ exp ((a : EReal) * n) :=
        fun _ _ h ↦ exp_monotone (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h) ha.le)
      rw [expGrowthSup_const_mul, hexp.expGrowthSup_comp_add, expGrowthSup_exp]
      · exact Nat.cast_ne_zero.2 (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
      · exact ENNReal.natCast_ne_top _

/-- For a homeomorphism of a compact pseudometric space the entropy-expansiveness criterion
can be tested with two-sided Bowen balls. -/
theorem _root_.Homeomorph.isEntropyExpansive_iff (e : X ≃ₜ X) :
    IsEntropyExpansive e ε ↔
      0 < ε ∧ ∀ x, coverEntropy e {y | ∀ i : ℤ, dist ((e ^ i) x) ((e ^ i) y) ≤ ε} = 0 := by
  rw [TauCeti.isEntropyExpansive_iff]
  refine and_congr_right fun hε ↦ ⟨fun h x ↦ le_antisymm ?_ ?_,
    fun h x ↦ le_antisymm (coverEntropy_forward_le_zero e h x) ?_⟩
  · rw [← h x]
    refine coverEntropy_monotone e fun y hy k ↦ ?_
    simpa only [zpow_natCast, Homeomorph.coe_pow] using hy (k : ℤ)
  · exact coverEntropy_nonneg e ⟨x, by simp [hε.le]⟩
  · exact coverEntropy_nonneg e ⟨x, by simp [hε.le]⟩

/-- An expansive homeomorphism of a compact pseudometric space is entropy-expansive at its
positive expansive scale. -/
theorem IsExpansive.isEntropyExpansive {e : X ≃ₜ X} (h : IsExpansive e.toEquiv ε)
    (hε : 0 < ε) : IsEntropyExpansive e ε := by
  refine e.isEntropyExpansive_iff.2 ⟨hε, fun x ↦ ?_⟩
  have heq : {y | ∀ i : ℤ, dist ((e ^ i) x) ((e ^ i) y) ≤ ε} = {x} := by
    ext y
    simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hy ↦ (h.eq_of_forall_dist_le (by simpa only [Homeomorph.coe_zpow] using hy)).symm,
      fun hy ↦ by simp [hy, hε.le]⟩
  rw [heq, coverEntropy_singleton]

end Homeomorph

/-- An expansive permutation on a totally bounded pseudometric space has only finitely many points
fixed by each positive iterate. -/
theorem IsExpansive.finite_fixedPoints_iterate {e : Equiv.Perm X} (h : IsExpansive e ε)
    (hX : TotallyBounded (univ : Set X)) (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    (fixedPoints ((e : X → X)^[n])).Finite := by
  classical
  let U : SetRel X X := {p | dist p.1 p.2 ≤ ε / 2}
  let P := fixedPoints ((e : X → X)^[n])
  have hU : U ∈ 𝓤 X := Metric.uniformity_basis_dist_le.mem_of_mem (half_pos hε)
  obtain ⟨V, hV, hVs, hVU⟩ := comp_symm_mem_uniformity_sets hU
  have := hVs
  obtain ⟨t, _, ht, hcover⟩ := hX.exists_subset hV
  have ht' : IsDynCoverOf e univ V 1 ht.toFinset :=
    .of_subset_iUnion_ball (by
      simpa only [dynEntourage_one, Set.Finite.coe_toFinset, SetRel.ball] using hcover)
  obtain ⟨s, hs, _⟩ := ht'.iterate_le_pow (mapsTo_univ _ _) n
  rw [one_mul] at hs
  replace hs := hs.of_entourage_subset hVU
  have hnear (x : P) : ∃ y : s, ((x : X), (y : X)) ∈ dynEntourage e U n := by
    obtain ⟨y, hy, hxy⟩ := hs (mem_univ (x : X))
    exact ⟨⟨y, hy⟩, hxy⟩
  choose c hc using hnear
  have hzpow (x : P) (i : ℤ) :
      (e ^ i) x = (e : X → X)^[(i % (n : ℤ)).toNat] x := by
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hrem : 0 ≤ i % (n : ℤ) := Int.emod_nonneg _ hn'.ne'
    have hx : IsFixedPt (e : X → X)^[n] (x : X) := mem_fixedPoints.1 x.property
    have hfix : IsFixedPt (⇑(e ^ n)) (x : X) := by
      simpa only [Equiv.Perm.iterate_eq_pow] using hx
    calc
      (e ^ i) x = (e ^ (i % (n : ℤ) + (n : ℤ) * (i / (n : ℤ)))) x := by
        rw [Int.emod_add_mul_ediv]
      _ = (e ^ (i % (n : ℤ))) x := by
        rw [zpow_add, Equiv.Perm.mul_apply, zpow_mul, zpow_natCast, (hfix.perm_zpow _).eq]
      _ = (e : X → X)^[(i % (n : ℤ)).toNat] x := by
        rw [Equiv.Perm.iterate_eq_pow, ← zpow_natCast, Int.toNat_of_nonneg hrem]
  have hinj : Injective c := by
    intro x y hxy
    apply Subtype.ext
    refine h.eq_of_forall_dist_le fun i ↦ ?_
    rw [hzpow x i, hzpow y i]
    have hk : (i % (n : ℤ)).toNat < n := by
      have hh := Int.emod_lt_of_pos i (by exact_mod_cast hn : (0 : ℤ) < n)
      omega
    have hx := mem_dynEntourage.1 (hc x) _ hk
    have hy := mem_dynEntourage.1 (hc y) _ hk
    rw [hxy] at hx
    have htri := dist_triangle ((e : X → X)^[(i % (n : ℤ)).toNat] x)
      ((e : X → X)^[(i % (n : ℤ)).toNat] (c y : X))
      ((e : X → X)^[(i % (n : ℤ)).toNat] y)
    exact htri.trans (by
      rw [dist_comm _ ((e : X → X)^[(i % (n : ℤ)).toNat] y)]
      exact (add_le_add hx hy).trans_eq (add_halves ε))
  exact Set.finite_coe_iff.1 (Finite.of_injective c hinj)

end Metric

end TauCeti
