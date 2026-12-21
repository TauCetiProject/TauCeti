/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import TauCeti.MeasureTheory.Covering.DyadicCubes.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Zorn

/-!
# Existence of dyadic systems on spaces of homogeneous type

Every space of homogeneous type — a pseudometric Borel space `(X, d, μ)` with a locally finite,
open-positive doubling measure `μ` with constant `D` — admits a dyadic system
(`TauCeti.DyadicSystem`) in the sense of Christ (1990) and Hytönen–Kairema (2012), with scale
parameter `δ = 1 / 8`, inner radius `c₀ = 1 / 3`, outer radius `C₀ = 2`, and small-boundary
constants `κ > 0`, `C_bd ≥ 0` depending only on `D`.

## Construction overview

1. At each level `k : ℤ`, Zorn's lemma gives a maximal `δ ^ k`-separated set `Z k ⊆ X`, which
   is countable by metric doubling (`TauCeti.IsDoubling.finite_of_pairwise_le_dist`).
2. Each `w ∈ Z (k + 1)` is assigned a parent `parent k w ∈ Z k` with
   `dist w (parent k w) < δ ^ k`, preferring the unique `z ∈ Z k` with
   `dist w z < (1 / 2) * δ ^ k` when one exists.
3. The preliminary closed cubes `qbar k z = closure (⋃ n, {w ∈ Z (k + n) | anc k n w = z})` form a
   nested closed cover satisfying `ball z ((1 / 3) δᵏ) ∩ qbar k z' = ∅` for `z' ≠ z` and
   `qbar k z ⊆ ball z (2 δᵏ)`, with every point belonging to finitely many `qbar k z`.
4. A tree-compatible strict total order `treeLT k` on `Z k` turns `qbar k z` into an exact nested
   Borel partition `cube k z = qbar k z \ ⋃_{z' < z} qbar k z'`.
5. For any cube `Q = cube k z`, every level-`(k + j)` subcube meeting the boundary layer
   `L_j = {x ∈ Q | infEDist x Qᶜ < (1 / 6) δ ^ (k + j)}` lies inside `L_{j - 2}` (since
   `(4 + 1 / 6) / 64 < 1 / 6`), while its inner ball `B(w, (1 / 6) δ ^ (k + j))` is disjoint from
   `L_j` and carries at least `(max D 2)⁻⁴` of its measure. Iterating gives Christ's
   small-boundary estimate.

## Main results

* `TauCeti.exists_dyadicSystem`: existence of a dyadic system on any space of homogeneous type
  (a pseudometric Borel space with a locally finite, open-positive doubling measure).

## References

* M. Christ, *A `T(b)` theorem with remarks on analytic capacity and the Cauchy integral*,
  Colloq. Math. 60/61 (1990), 601–628, Theorem 11.
* T. Hytönen and A. Kairema, *Systems of dyadic cubes in a doubling metric space*,
  Colloq. Math. 126 (2012), 1–33, Theorem 2.2.
-/

namespace TauCeti

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal

namespace DyadicSystem.Construction

variable {X : Type*} [PseudoMetricSpace X]

/-- Fixed scale parameter `1 / 8`. -/
noncomputable abbrev scale : ℝ := 1 / 8

lemma scale_pos : (0 : ℝ) < scale := by norm_num
lemma scale_lt_one : scale < (1 : ℝ) := by norm_num
lemma zpow_scale_pos (k : ℤ) : (0 : ℝ) < scale ^ k := zpow_pos scale_pos k

lemma tendsto_zpow_scale (k : ℤ) :
    Tendsto (fun n : ℕ ↦ scale ^ (k + (n : ℕ))) atTop (nhds 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ scale ^ k * scale ^ n) atTop (nhds (scale ^ k * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one scale_pos.le scale_lt_one).const_mul _
  simpa only [mul_zero, ← zpow_natCast, ← zpow_add₀ scale_pos.ne'] using h0

/-- Zorn's lemma produces a maximal `r`-separated subset of any pseudometric space for `r > 0`. -/
lemma exists_maximal_separated {r : ℝ} (hr : 0 < r) :
    ∃ Z : Set X, (Z.Pairwise fun a b ↦ r ≤ dist a b) ∧ ∀ x : X, ∃ z ∈ Z, dist x z < r := by
  let S : Set (Set X) := {s | s.Pairwise fun a b ↦ r ≤ dist a b}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ?_, fun s hs ↦ subset_sUnion_of_mem hs⟩
    intro a ha b hb hab
    obtain ⟨sa, hsa, hasa⟩ := mem_sUnion.1 ha
    obtain ⟨sb, hsb, hbsb⟩ := mem_sUnion.1 hb
    rcases hch.total hsa hsb with h | h
    · exact hc hsb (h hasa) hbsb hab
    · exact hc hsa hasa (h hbsb) hab
  obtain ⟨Z, hZS, hmax⟩ := zorn_subset S hchain
  refine ⟨Z, hZS, fun x ↦ ?_⟩
  by_contra! hfar
  have hmem : insert x Z ∈ S := by
    intro a ha b hb hab
    rcases mem_insert_iff.1 ha with rfl | haZ <;> rcases mem_insert_iff.1 hb with rfl | hbZ
    · exact absurd rfl hab
    · exact hfar b hbZ
    · rw [dist_comm]; exact hfar a haZ
    · exact hZS haZ hbZ hab
  have hxZ : x ∈ Z := hmax hmem (subset_insert x Z) (mem_insert x Z)
  have := hfar x hxZ
  rw [dist_self] at this
  linarith

/-- A tree of maximal `scale ^ k`-separated nets with parent assignments and local finiteness. -/
structure NetTree (X : Type*) [PseudoMetricSpace X] where
  Z : ℤ → Set X
  sep : ∀ k, (Z k).Pairwise fun a b ↦ scale ^ k ≤ dist a b
  cover : ∀ k x, ∃ z ∈ Z k, dist x z < scale ^ k
  parent : ℤ → X → X
  parent_mem : ∀ k {w}, w ∈ Z (k + 1) → parent k w ∈ Z k
  dist_parent_lt : ∀ k {w}, w ∈ Z (k + 1) → dist w (parent k w) < scale ^ k
  parent_eq_of_dist_lt : ∀ k {w z}, w ∈ Z (k + 1) → z ∈ Z k →
    dist w z < (1 / 2) * scale ^ k → parent k w = z
  finite_inter_ball : ∀ k x R, 0 ≤ R → (Z k ∩ ball x R).Finite
  countable_Z : ∀ k, (Z k).Countable

/-- Build a `NetTree` on any space of homogeneous type. -/
noncomputable def buildNetTree [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) : NetTree X := by
  classical
  have hnet : ∀ k : ℤ, ∃ Z : Set X,
      (Z.Pairwise fun a b ↦ scale ^ k ≤ dist a b) ∧ ∀ x : X, ∃ z ∈ Z, dist x z < scale ^ k :=
    fun k ↦ exists_maximal_separated (zpow_scale_pos k)
  let Z : ℤ → Set X := fun k ↦ (hnet k).choose
  have hsep : ∀ k, (Z k).Pairwise fun a b ↦ scale ^ k ≤ dist a b := fun k ↦ (hnet k).choose_spec.1
  have hcov : ∀ k x, ∃ z ∈ Z k, dist x z < scale ^ k := fun k ↦ (hnet k).choose_spec.2
  let parent : ℤ → X → X := fun k w ↦
    if h : ∃ z ∈ Z k, dist w z < (1 / 2) * scale ^ k then h.choose else (hcov k w).choose
  have hpmem : ∀ k {w}, w ∈ Z (k + 1) → parent k w ∈ Z k := by
    intro k w _
    dsimp only [parent]
    split_ifs with h
    · exact h.choose_spec.1
    · exact (hcov k w).choose_spec.1
  have hpdist : ∀ k {w}, w ∈ Z (k + 1) → dist w (parent k w) < scale ^ k := by
    intro k w _
    dsimp only [parent]
    split_ifs with h
    · linarith [h.choose_spec.2, zpow_scale_pos k]
    · exact (hcov k w).choose_spec.2
  have hpeq : ∀ k {w z}, w ∈ Z (k + 1) → z ∈ Z k → dist w z < (1 / 2) * scale ^ k →
      parent k w = z := by
    intro k w z _ hz hlt
    have hex : ∃ z' ∈ Z k, dist w z' < (1 / 2) * scale ^ k := ⟨z, hz, hlt⟩
    dsimp only [parent]
    rw [dite_eq_left hex]
    by_contra hne
    have hge := hsep k hex.choose_spec.1 hz hne
    linarith [dist_triangle hex.choose w z, dist_comm hex.choose w, hex.choose_spec.2]
  have hfin : ∀ k x R, 0 ≤ R → (Z k ∩ ball x R).Finite := fun k x R hR ↦
    hD.finite_of_pairwise_le_dist (zpow_scale_pos k) hR inter_subset_right
      ((hsep k).mono inter_subset_left)
  have hcount : ∀ k, (Z k).Countable := by
    intro k
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
    · exact (Set.eq_empty_of_isEmpty (Z k)).symm ▸ countable_empty
    · have huniv : Z k = ⋃ n : ℕ, (Z k ∩ ball x₀ n) := by
        rw [← inter_iUnion, iUnion_ball_nat, inter_univ]
      rw [huniv]
      exact countable_iUnion fun n ↦ (hfin k x₀ n (Nat.cast_nonneg n)).countable
  exact ⟨Z, hsep, hcov, parent, hpmem, hpdist, hpeq, hfin, hcount⟩

namespace NetTree

/-- `n`-step ancestor from level `k + n` to level `k`. -/
def anc (T : NetTree X) (k : ℤ) : ℕ → X → X
  | 0, x => x
  | n + 1, x => T.anc k n (T.parent (k + n) x)

lemma anc_mem (T : NetTree X) (k : ℤ) :
    ∀ (n : ℕ) {w : X}, w ∈ T.Z (k + n) → T.anc k n w ∈ T.Z k
  | 0, _, hw => by simpa [anc] using hw
  | n + 1, w, hw => by
    have hstep : k + ((n + 1 : ℕ) : ℤ) = (k + (n : ℕ)) + 1 := by omega
    rw [hstep] at hw
    exact T.anc_mem k n (T.parent_mem (k + n) hw)

lemma anc_add (T : NetTree X) (k : ℤ) (m : ℕ) :
    ∀ (n : ℕ) (w : X), T.anc k (m + n) w = T.anc k m (T.anc (k + m) n w)
  | 0, _ => rfl
  | n + 1, w => by
    have hstep : k + ((m + n : ℕ) : ℤ) = (k + (m : ℕ)) + (n : ℕ) := by omega
    rw [← Nat.add_assoc, anc, anc, hstep]
    exact T.anc_add k m n _

/-- Geometric distance bound along ancestor chains:
`dist w (T.anc k n w) ≤ (8 / 7) * (1 - scale ^ n) * scale ^ k`. -/
lemma dist_anc_le (T : NetTree X) (k : ℤ) :
    ∀ (n : ℕ) {w : X}, w ∈ T.Z (k + n) →
      dist w (T.anc k n w) ≤ (8 / 7 : ℝ) * (1 - scale ^ n) * scale ^ k
  | 0, _, _ => by simp [anc]
  | n + 1, w, hw => by
    have hstep : k + ((n + 1 : ℕ) : ℤ) = (k + (n : ℕ)) + 1 := by omega
    rw [hstep] at hw
    have hp := T.parent_mem (k + n) hw
    have hd1 : dist w (T.parent (k + n) w) < scale ^ (k + (n : ℕ)) := T.dist_parent_lt (k + n) hw
    have hd2 : dist (T.parent (k + n) w) (T.anc k n (T.parent (k + n) w)) ≤
        (8 / 7 : ℝ) * (1 - scale ^ n) * scale ^ k := T.dist_anc_le k n hp
    have hpow : scale ^ (k + (n : ℕ)) = scale ^ k * scale ^ n := by
      rw [zpow_add₀ scale_pos.ne', zpow_natCast]
    have hpow1 : scale ^ (n + 1) = scale ^ n * scale := pow_succ scale n
    calc dist w (T.anc k (n + 1) w)
        ≤ dist w (T.parent (k + n) w) +
            dist (T.parent (k + n) w) (T.anc k n (T.parent (k + n) w)) := dist_triangle _ _ _
      _ ≤ scale ^ (k + (n : ℕ)) + (8 / 7 : ℝ) * (1 - scale ^ n) * scale ^ k := by linarith
      _ = (8 / 7 : ℝ) * (1 - scale ^ (n + 1)) * scale ^ k := by
          rw [hpow, hpow1]; norm_num [scale]; ring

lemma dist_anc_lt (T : NetTree X) (k : ℤ) (n : ℕ) {w : X} (hw : w ∈ T.Z (k + n)) :
    dist w (T.anc k n w) < (8 / 7 : ℝ) * scale ^ k := by
  have hle := T.dist_anc_le k n hw
  have hpos : 0 < scale ^ n * scale ^ k := mul_pos (pow_pos scale_pos n) (zpow_scale_pos k)
  linarith

/-- Points in `Z (k + n)` (`n ≥ 1`) within `(1 / 3) * scale ^ k` of `z ∈ Z k` have
ancestor `z`. -/
lemma anc_eq_of_dist_lt (T : NetTree X) {k : ℤ} {n : ℕ} (hn : 1 ≤ n) {w z : X}
    (hw : w ∈ T.Z (k + n)) (hz : z ∈ T.Z k) (hdist : dist w z < (1 / 3) * scale ^ k) :
    T.anc k n w = z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  rw [T.anc_add k 1 m w]
  have hw' : w ∈ T.Z ((k + 1) + m) := by
    have heq : k + ((1 + m : ℕ) : ℤ) = (k + 1) + (m : ℤ) := by omega
    rwa [← heq]
  set u := T.anc (k + 1) m w
  have hu : u ∈ T.Z (k + 1) := T.anc_mem (k + 1) m hw'
  have hwu : dist w u < (8 / 7 : ℝ) * scale ^ (k + 1) := T.dist_anc_lt (k + 1) m hw'
  have hδ1 : scale ^ (k + 1) = scale ^ k * (1 / 8) := zpow_add_one₀ scale_pos.ne' k
  have huz : dist u z < (1 / 2) * scale ^ k := by
    have htri := dist_triangle u w z
    rw [dist_comm u w] at htri
    rw [hδ1] at hwu
    linarith [zpow_scale_pos k]
  simpa [anc] using T.parent_eq_of_dist_lt k hu hz huz

/-- Preliminary closed cube: closure of all descendants of `(k, z)`. -/
def qbar (T : NetTree X) (k : ℤ) (z : X) : Set X :=
  closure (⋃ n : ℕ, {w ∈ T.Z (k + n) | T.anc k n w = z})

lemma qbar_subset_closedBall (T : NetTree X) (k : ℤ) (z : X) :
    T.qbar k z ⊆ closedBall z ((8 / 7 : ℝ) * scale ^ k) := by
  refine closure_minimal ?_ isClosed_closedBall
  refine iUnion_subset fun n w hw ↦ ?_
  rw [mem_closedBall, ← hw.2]
  exact (T.dist_anc_lt k n hw.1).le

lemma qbar_subset_ball (T : NetTree X) (k : ℤ) (z : X) : T.qbar k z ⊆ ball z (2 * scale ^ k) :=
  (T.qbar_subset_closedBall k z).trans
    (closedBall_subset_ball (by linarith [zpow_scale_pos k]))

lemma disjoint_ball_qbar (T : NetTree X) {k : ℤ} {z z' : X} (hz : z ∈ T.Z k) (hz' : z' ∈ T.Z k)
    (hne : z' ≠ z) : Disjoint (ball z ((1 / 3) * scale ^ k)) (T.qbar k z') := by
  rw [Set.disjoint_left]
  intro x hx hxbar
  have hmem_nhds : ball z ((1 / 3) * scale ^ k) ∈ nhds x := isOpen_ball.mem_nhds hx
  obtain ⟨w, hw_ball, hw_desc⟩ := mem_closure_iff_nhds.1 hxbar _ hmem_nhds
  obtain ⟨n, hwZ, hwanc⟩ := mem_iUnion.1 hw_desc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, add_zero, anc] at hwZ hwanc
    subst hwanc
    have hge := T.sep k hz' hz hne
    rw [mem_ball] at hw_ball
    linarith [zpow_scale_pos k]
  · have heq := T.anc_eq_of_dist_lt hn hwZ hz (mem_ball.1 hw_ball)
    exact hne (hwanc.symm.trans heq)

lemma finite_mem_qbar (T : NetTree X) (k : ℤ) (x : X) : {z ∈ T.Z k | x ∈ T.qbar k z}.Finite := by
  refine (T.finite_inter_ball k x (2 * scale ^ k) (by linarith [zpow_scale_pos k])).subset ?_
  intro z ⟨hzZ, hxq⟩
  refine ⟨hzZ, ?_⟩
  have hxb := T.qbar_subset_ball k z hxq
  rw [mem_ball, dist_comm] at hxb
  exact hxb

lemma exists_mem_qbar (T : NetTree X) (k : ℤ) (x : X) : ∃ z ∈ T.Z k, x ∈ T.qbar k z := by
  classical
  -- Choose `w n ∈ Z (k + n)` with `dist x (w n) < scale ^ (k + n)`; their level-`k` ancestors
  -- lie in the finite set `Z k ∩ ball x (3 * scale ^ k)`.
  let w : ℕ → X := fun n ↦ (T.cover (k + n) x).choose
  have hwZ : ∀ n : ℕ, w n ∈ T.Z (k + (n : ℤ)) := fun n ↦ (T.cover (k + n) x).choose_spec.1
  have hwd : ∀ n : ℕ, dist x (w n) < scale ^ (k + (n : ℤ)) :=
    fun n ↦ (T.cover (k + n) x).choose_spec.2
  let a : ℕ → X := fun n ↦ T.anc k n (w n)
  have ha_sub : ∀ n, a n ∈ T.Z k ∩ ball x (3 * scale ^ k) := by
    intro n
    refine ⟨T.anc_mem k n (hwZ n), ?_⟩
    rw [mem_ball, dist_comm]
    have h1 := hwd n
    have h2 : dist (w n) (a n) < 8 / 7 * scale ^ k := T.dist_anc_lt k n (hwZ n)
    have hpow : scale ^ (k + (n : ℕ)) ≤ scale ^ k := by
      rw [zpow_add₀ scale_pos.ne', zpow_natCast]
      exact mul_le_of_le_one_right (zpow_scale_pos k).le (pow_le_one₀ scale_pos.le scale_lt_one.le)
    linarith [dist_triangle x (w n) (a n), zpow_scale_pos k]
  have hfin : (T.Z k ∩ ball x (3 * scale ^ k)).Finite :=
    T.finite_inter_ball k x (3 * scale ^ k) (by linarith [zpow_scale_pos k])
  have : Finite ↥(T.Z k ∩ ball x (3 * scale ^ k)) := hfin.to_subtype
  obtain ⟨z, hinf⟩ := Finite.exists_infinite_fiber
    (f := fun n : ℕ ↦ (⟨a n, ha_sub n⟩ : ↥(T.Z k ∩ ball x (3 * scale ^ k))))
  refine ⟨z.val, z.property.1, Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_zpow_scale k) ε hε
  have hinf' : {n : ℕ | a n = z.val}.Infinite :=
    (Set.infinite_coe_iff.1 hinf).mono fun _ hn ↦ congrArg Subtype.val hn
  obtain ⟨n, hn_eq, hnN⟩ := hinf'.exists_gt N
  refine ⟨w n, mem_iUnion.2 ⟨n, hwZ n, hn_eq⟩, ?_⟩
  have hlt : scale ^ (k + (n : ℕ)) < ε := by
    have := hN n hnN.le
    rw [Real.dist_eq, sub_zero, abs_of_pos (zpow_scale_pos _)] at this
    exact this
  exact (hwd n).trans hlt

lemma ball_subset_qbar (T : NetTree X) {k : ℤ} {z : X} (hz : z ∈ T.Z k) :
    ball z ((1 / 3) * scale ^ k) ⊆ T.qbar k z := by
  intro x hx
  obtain ⟨z', hz', hxq⟩ := T.exists_mem_qbar k x
  by_cases h : z' = z
  · rwa [← h]
  · exact absurd hxq (Set.disjoint_left.1 (T.disjoint_ball_qbar hz hz' h) hx)

/-- Every `z ∈ Z k` lies in the closure of the descendants of its children at level `k + 1`. -/
lemma mem_closure_children_descendants (T : NetTree X) {k : ℤ} {z : X} (hz : z ∈ T.Z k) :
    z ∈ closure (⋃ w ∈ {w ∈ T.Z (k + 1) | T.parent k w = z},
      ⋃ m : ℕ, {u ∈ T.Z ((k + 1) + m) | T.anc (k + 1) m u = w}) := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 (tendsto_zpow_scale (k + 1))
    (min ε ((1 / 3) * scale ^ k)) (lt_min hε (by linarith [zpow_scale_pos k]))
  have hδm : scale ^ ((k + 1) + (m : ℕ)) < min ε ((1 / 3) * scale ^ k) := by
    have := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (zpow_scale_pos _)] at this
    exact this
  obtain ⟨v, hvZ, hvd⟩ := T.cover ((k + 1) + m) z
  have hvZ' : v ∈ T.Z (k + (1 + m : ℕ)) := by
    have heq : k + ((1 + m : ℕ) : ℤ) = (k + 1) + (m : ℤ) := by omega
    rwa [heq]
  have hdist_vz : dist v z < (1 / 3) * scale ^ k := by
    rw [dist_comm]; exact hvd.trans (hδm.trans_le (min_le_right _ _))
  have hanc : T.anc k (1 + m) v = z := T.anc_eq_of_dist_lt (by omega) hvZ' hz hdist_vz
  rw [T.anc_add k 1 m v] at hanc
  simp only [anc, Nat.cast_one, Nat.cast_zero, add_zero] at hanc
  refine ⟨v, mem_biUnion ⟨T.anc_mem (k + 1) m hvZ, hanc⟩ (mem_iUnion.2 ⟨m, hvZ, rfl⟩),
    hvd.trans (hδm.trans_le (min_le_left _ _))⟩

/-- Every `qbar k z` is the finite union of its children `qbar (k + 1) w`. -/
lemma qbar_eq_biUnion_children (T : NetTree X) {k : ℤ} {z : X} (hz : z ∈ T.Z k) :
    T.qbar k z = ⋃ w ∈ {w ∈ T.Z (k + 1) | T.parent k w = z}, T.qbar (k + 1) w := by
  set C : Set X := {w ∈ T.Z (k + 1) | T.parent k w = z}
  have hC_fin : C.Finite := by
    refine (T.finite_inter_ball (k + 1) z (scale ^ k) (zpow_scale_pos k).le).subset ?_
    rintro w ⟨hwZ, hpw⟩
    refine ⟨hwZ, ?_⟩
    rw [mem_ball, ← hpw]
    exact T.dist_parent_lt k hwZ
  have hcl : (⋃ w ∈ C, T.qbar (k + 1) w) =
      closure (⋃ w ∈ C, ⋃ m : ℕ, {u ∈ T.Z ((k + 1) + m) | T.anc (k + 1) m u = w}) :=
    (hC_fin.closure_biUnion
      (f := fun w ↦ ⋃ m : ℕ, {u ∈ T.Z ((k + 1) + m) | T.anc (k + 1) m u = w})).symm
  rw [hcl]
  refine subset_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · refine iUnion_subset fun n u hu ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, add_zero, anc] at hu
      exact hu.2 ▸ T.mem_closure_children_descendants hz
    · obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
      have heq : k + ((1 + m : ℕ) : ℤ) = (k + 1) + (m : ℤ) := by omega
      have huZ : u ∈ T.Z ((k + 1) + m) := heq ▸ hu.1
      have hanc := hu.2
      rw [T.anc_add k 1 m u] at hanc
      simp only [anc, Nat.cast_one, Nat.cast_zero, add_zero] at hanc
      exact subset_closure (mem_biUnion ⟨T.anc_mem (k + 1) m huZ, hanc⟩
        (mem_iUnion.2 ⟨m, huZ, rfl⟩))
  · refine iUnion₂_subset fun w hw ↦ iUnion_subset fun m u hu ↦ ?_
    have heq : k + ((1 + m : ℕ) : ℤ) = (k + 1) + (m : ℤ) := by omega
    have huZ : u ∈ T.Z (k + (1 + m : ℕ)) := heq.symm ▸ hu.1
    have hanc : T.anc k (1 + m) u = z := by
      rw [T.anc_add k 1 m u]
      simp only [anc, Nat.cast_one, Nat.cast_zero, add_zero, hu.2]
      exact hw.2
    exact mem_iUnion.2 ⟨1 + m, huZ, hanc⟩

/-! ### Tree-compatible strict total order on each level -/

/-- Two nodes `(k₁, x₁)` and `(k₂, x₂)` lie in the same connected component of the ancestor
forest if they have a common ancestor at some level `m ≤ min k₁ k₂`. -/
def SameTree (T : NetTree X) (p q : ℤ × X) : Prop :=
  ∃ m : ℤ, m ≤ p.1 ∧ m ≤ q.1 ∧
    T.anc m (p.1 - m).toNat p.2 = T.anc m (q.1 - m).toNat q.2

lemma sameTree_refl (T : NetTree X) (p : ℤ × X) : T.SameTree p p :=
  ⟨p.1, le_rfl, le_rfl, rfl⟩

lemma sameTree_symm (T : NetTree X) {p q : ℤ × X} (h : T.SameTree p q) : T.SameTree q p :=
  let ⟨m, hm1, hm2, heq⟩ := h
  ⟨m, hm2, hm1, heq.symm⟩

lemma anc_lower (T : NetTree X) {m₁ m₂ k : ℤ} (h12 : m₁ ≤ m₂) (h2k : m₂ ≤ k) (x : X) :
    T.anc m₁ (k - m₁).toNat x = T.anc m₁ (m₂ - m₁).toNat (T.anc m₂ (k - m₂).toNat x) := by
  have heq : (k - m₁).toNat = (m₂ - m₁).toNat + (k - m₂).toNat := by omega
  have hm2 : m₁ + ((m₂ - m₁).toNat : ℤ) = m₂ := by omega
  rw [heq, T.anc_add, hm2]

lemma sameTree_trans (T : NetTree X) {p q r : ℤ × X} (h1 : T.SameTree p q) (h2 : T.SameTree q r) :
    T.SameTree p r := by
  obtain ⟨m₁, h1p, h1q, heq1⟩ := h1
  obtain ⟨m₂, h2q, h2r, heq2⟩ := h2
  set m := min m₁ m₂
  refine ⟨m, (min_le_left _ _).trans h1p, (min_le_right _ _).trans h2r, ?_⟩
  rw [T.anc_lower (min_le_left _ _) h1p, heq1, ← T.anc_lower (min_le_left _ _) h1q,
    T.anc_lower (min_le_right _ _) h2q, heq2, ← T.anc_lower (min_le_right _ _) h2r]

/-- The equivalence relation `SameTree` packaged as a `Setoid`. -/
def sameTreeSetoid (T : NetTree X) : Setoid (ℤ × X) where
  r := T.SameTree
  iseqv := ⟨T.sameTree_refl, T.sameTree_symm, T.sameTree_trans⟩

lemma sameTree_parent (T : NetTree X) (k : ℤ) (w : X) :
    T.SameTree (k + 1, w) (k, T.parent k w) := by
  refine ⟨k, by omega, le_rfl, ?_⟩
  simp [anc]

lemma sameTree_same_level_iff (T : NetTree X) (k : ℤ) (z₁ z₂ : X) :
    T.SameTree (k, z₁) (k, z₂) ↔ ∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₂ := by
  constructor
  · rintro ⟨m, hm, -, heq⟩
    refine ⟨(k - m).toNat, ?_⟩
    have hkm : k - ((k - m).toNat : ℤ) = m := by omega
    rwa [hkm]
  · rintro ⟨n, heq⟩
    refine ⟨k - n, by omega, by omega, ?_⟩
    have hkn : (k - (k - (n : ℤ))).toNat = n := by omega
    rwa [hkn]

/-- Tree-compatible strict total order on `Z k`. -/
noncomputable def treeLT (T : NetTree X) (k : ℤ) (z₁ z₂ : X) : Prop := by
  classical
  exact if h : ∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₂ then
    z₁ ≠ z₂ ∧
      WellOrderingRel
        (T.anc (k - (Nat.find h - 1 : ℕ)) (Nat.find h - 1) z₁)
        (T.anc (k - (Nat.find h - 1 : ℕ)) (Nat.find h - 1) z₂)
  else
    WellOrderingRel (Quotient.mk T.sameTreeSetoid (k, z₁))
      (Quotient.mk T.sameTreeSetoid (k, z₂))

lemma treeLT_irrefl (T : NetTree X) (k : ℤ) (z : X) : ¬T.treeLT k z z := by
  classical
  simp [treeLT]

lemma treeLT_total (T : NetTree X) (k : ℤ) {z₁ z₂ : X} (hne : z₁ ≠ z₂) :
    T.treeLT k z₁ z₂ ∨ T.treeLT k z₂ z₁ := by
  classical
  by_cases h : ∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₂
  · have h' : ∃ n : ℕ, T.anc (k - n) n z₂ = T.anc (k - n) n z₁ :=
      let ⟨n, hn⟩ := h; ⟨n, hn.symm⟩
    have hn_eq : Nat.find h = Nat.find h' :=
      le_antisymm (Nat.find_min' h (Nat.find_spec h').symm)
        (Nat.find_min' h' (Nat.find_spec h).symm)
    have hn_pos : 0 < Nat.find h := by
      by_contra h0
      have hspec := Nat.find_spec h
      rw [Nat.eq_zero_of_not_pos h0] at hspec
      exact hne (by simpa [anc] using hspec)
    have hne_c : T.anc (k - (Nat.find h - 1 : ℕ)) (Nat.find h - 1) z₁ ≠
        T.anc (k - (Nat.find h - 1 : ℕ)) (Nat.find h - 1) z₂ :=
      Nat.find_min h (Nat.sub_lt hn_pos one_pos)
    rcases trichotomous_of WellOrderingRel _ _ with hlt | heq | hgt
    · left; simp only [treeLT, dite_eq_left h]; exact ⟨hne, hlt⟩
    · exact absurd heq hne_c
    · right; simp only [treeLT, dite_eq_left h', ← hn_eq]; exact ⟨hne.symm, hgt⟩
  · have h' : ¬∃ n : ℕ, T.anc (k - n) n z₂ = T.anc (k - n) n z₁ :=
      fun ⟨n, hn⟩ ↦ h ⟨n, hn.symm⟩
    have hq_ne : Quotient.mk T.sameTreeSetoid (k, z₁) ≠ Quotient.mk T.sameTreeSetoid (k, z₂) :=
      fun heq ↦ h ((T.sameTree_same_level_iff k z₁ z₂).1 (Quotient.exact heq))
    rcases trichotomous_of WellOrderingRel (Quotient.mk T.sameTreeSetoid (k, z₁))
        (Quotient.mk T.sameTreeSetoid (k, z₂)) with hlt | heq | hgt
    · left; simp only [treeLT, dite_eq_right h]; exact hlt
    · exact absurd heq hq_ne
    · right; simp only [treeLT, dite_eq_right h']; exact hgt

lemma treeLT_asymm (T : NetTree X) (k : ℤ) {z₁ z₂ : X} (h : T.treeLT k z₁ z₂) :
    ¬T.treeLT k z₂ z₁ := by
  classical
  by_cases hs : ∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₂
  · have hs' : ∃ n : ℕ, T.anc (k - n) n z₂ = T.anc (k - n) n z₁ :=
      let ⟨n, hn⟩ := hs; ⟨n, hn.symm⟩
    have hn_eq : Nat.find hs = Nat.find hs' :=
      le_antisymm (Nat.find_min' hs (Nat.find_spec hs').symm)
        (Nat.find_min' hs' (Nat.find_spec hs).symm)
    simp only [treeLT, dite_eq_left hs, dite_eq_left hs', ← hn_eq] at h ⊢
    exact fun h2 ↦ asymm_of WellOrderingRel h.2 h2.2
  · have hs' : ¬∃ n : ℕ, T.anc (k - n) n z₂ = T.anc (k - n) n z₁ :=
      fun ⟨n, hn⟩ ↦ hs ⟨n, hn.symm⟩
    simp only [treeLT, dite_eq_right hs, dite_eq_right hs'] at h ⊢
    exact asymm_of WellOrderingRel h

lemma anc_eq_of_le (T : NetTree X) (k : ℤ) {z₁ z₂ : X} {n m : ℕ} (hnm : n ≤ m)
    (heq : T.anc (k - n) n z₁ = T.anc (k - n) n z₂) :
    T.anc (k - m) m z₁ = T.anc (k - m) m z₂ := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + n := ⟨m - n, by omega⟩
  have hk : k - ((d + n : ℕ) : ℤ) + (d : ℤ) = k - (n : ℤ) := by omega
  rw [T.anc_add, T.anc_add, hk, heq]

open scoped Classical in
/-- Ultrametric equality for lowest common ancestor depth: if `z₁, z₂` merge strictly before
`z₂, z₃`, then `z₁, z₃` merge at the same depth as `z₂, z₃`. -/
lemma find_anc_eq_of_lt (T : NetTree X) (k : ℤ) {z₁ z₂ z₃ : X}
    (hs12 : ∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₂)
    (hs23 : ∃ n : ℕ, T.anc (k - n) n z₂ = T.anc (k - n) n z₃)
    (hs13 : ∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₃)
    (hlt : Nat.find hs12 < Nat.find hs23) :
    Nat.find hs13 = Nat.find hs23 := by
  refine le_antisymm
    (Nat.find_min' hs13 ((T.anc_eq_of_le k hlt.le (Nat.find_spec hs12)).trans (Nat.find_spec hs23)))
    ?_
  by_contra h
  have hlt' : Nat.find hs13 < Nat.find hs23 := lt_of_not_ge h
  exact Nat.find_min hs23 (m := max (Nat.find hs12) (Nat.find hs13)) (max_lt hlt hlt')
    ((T.anc_eq_of_le k (le_max_left _ _) (Nat.find_spec hs12)).symm.trans
      (T.anc_eq_of_le k (le_max_right _ _) (Nat.find_spec hs13)))

open scoped Classical in
/-- Same-component case of `treeLT_trans`. -/
lemma treeLT_trans_same (T : NetTree X) (k : ℤ) {z₁ z₂ z₃ : X}
    (hs12 : ∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₂)
    (hs23 : ∃ n : ℕ, T.anc (k - n) n z₂ = T.anc (k - n) n z₃)
    (hs13 : ∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₃)
    (h12 : z₁ ≠ z₂ ∧ WellOrderingRel
      (T.anc (k - (Nat.find hs12 - 1 : ℕ)) (Nat.find hs12 - 1) z₁)
      (T.anc (k - (Nat.find hs12 - 1 : ℕ)) (Nat.find hs12 - 1) z₂))
    (h23 : z₂ ≠ z₃ ∧ WellOrderingRel
      (T.anc (k - (Nat.find hs23 - 1 : ℕ)) (Nat.find hs23 - 1) z₂)
      (T.anc (k - (Nat.find hs23 - 1 : ℕ)) (Nat.find hs23 - 1) z₃)) :
    z₁ ≠ z₃ ∧ WellOrderingRel
      (T.anc (k - (Nat.find hs13 - 1 : ℕ)) (Nat.find hs13 - 1) z₁)
      (T.anc (k - (Nat.find hs13 - 1 : ℕ)) (Nat.find hs13 - 1) z₃) := by
  set n12 : ℕ := Nat.find hs12
  set n23 : ℕ := Nat.find hs23
  set n13 : ℕ := Nat.find hs13
  have hs12_eq : T.anc (k - (n12 : ℤ)) n12 z₁ = T.anc (k - (n12 : ℤ)) n12 z₂ := Nat.find_spec hs12
  have hs23_eq : T.anc (k - (n23 : ℤ)) n23 z₂ = T.anc (k - (n23 : ℤ)) n23 z₃ := Nat.find_spec hs23
  have hs13_eq : T.anc (k - (n13 : ℤ)) n13 z₁ = T.anc (k - (n13 : ℤ)) n13 z₃ := Nat.find_spec hs13
  -- Split by comparing the merge depths of (z₁, z₂) and (z₂, z₃).
  rcases lt_trichotomy n12 n23 with hlt | heq_n | hgt
  · -- z₁, z₂ merge first: compare at depth n23 - 1 using z₂ < z₃.
    have hn13 : n13 = n23 := T.find_anc_eq_of_lt k hs12 hs23 hs13 hlt
    have hanc12 : T.anc (k - ((n23 - 1 : ℕ) : ℤ)) (n23 - 1) z₁ =
        T.anc (k - ((n23 - 1 : ℕ) : ℤ)) (n23 - 1) z₂ := T.anc_eq_of_le k (by omega) hs12_eq
    refine ⟨fun h ↦ by
      subst h; have : n13 = 0 := (Nat.find_eq_zero hs13).2 (by simp [anc]); omega, ?_⟩
    rw [hn13, hanc12]; exact h23.2
  · -- Equal merge depths: apply transitivity of WellOrderingRel at depth n12 - 1.
    have hlt13 : WellOrderingRel
        (T.anc (k - ((n12 - 1 : ℕ) : ℤ)) (n12 - 1) z₁)
        (T.anc (k - ((n12 - 1 : ℕ) : ℤ)) (n12 - 1) z₃) :=
      trans_of WellOrderingRel h12.2 (heq_n ▸ h23.2)
    have hn13 : n13 = n12 := le_antisymm
      (Nat.find_min' hs13 (hs12_eq.trans (heq_n ▸ hs23_eq)))
      (by
        by_contra h
        have _ : n13 < n12 := lt_of_not_ge h
        have heq_prev := T.anc_eq_of_le k (by omega : n13 ≤ n12 - 1) hs13_eq
        exact irrefl_of WellOrderingRel _ (heq_prev ▸ hlt13))
    refine ⟨fun h ↦ by
      subst h; have h0 : n13 = 0 := (Nat.find_eq_zero hs13).2 (by simp [anc])
      have h12_0 : n12 = 0 := hn13.symm.trans h0
      rw [h12_0] at hs12_eq; exact h12.1 (by simpa [anc] using hs12_eq), ?_⟩
    rw [hn13]; exact hlt13
  · -- z₂, z₃ merge first: symmetric to the first case, compare at depth n12 - 1.
    have hfind_symm : ∀ {a b : X} (h : ∃ n : ℕ, T.anc (k - n) n a = T.anc (k - n) n b),
        Nat.find (h.imp fun _ ↦ Eq.symm) = Nat.find h := fun h ↦
      le_antisymm (Nat.find_min' _ (Nat.find_spec h).symm)
        (Nat.find_min' h (Nat.find_spec (h.imp fun _ ↦ Eq.symm)).symm)
    have hn13 : n13 = n12 := by
      have h32 := hfind_symm hs23; have h21 := hfind_symm hs12; have h31 := hfind_symm hs13
      exact h31.symm.trans ((T.find_anc_eq_of_lt k _ _ _ (by omega)).trans h21)
    have hanc23 : T.anc (k - ((n12 - 1 : ℕ) : ℤ)) (n12 - 1) z₂ =
        T.anc (k - ((n12 - 1 : ℕ) : ℤ)) (n12 - 1) z₃ := T.anc_eq_of_le k (by omega) hs23_eq
    refine ⟨fun h ↦ by
      subst h; have : n13 = 0 := (Nat.find_eq_zero hs13).2 (by simp [anc]); omega, ?_⟩
    rw [hn13, ← hanc23]; exact h12.2

lemma treeLT_trans (T : NetTree X) (k : ℤ) {z₁ z₂ z₃ : X}
    (h12 : T.treeLT k z₁ z₂) (h23 : T.treeLT k z₂ z₃) : T.treeLT k z₁ z₃ := by
  classical
  -- Split according to whether (z₁, z₂) and (z₂, z₃) lie in the same tree component.
  by_cases hs12 : ∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₂
  · by_cases hs23 : ∃ n : ℕ, T.anc (k - n) n z₂ = T.anc (k - n) n z₃
    · have hs13 : ∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₃ :=
        (T.sameTree_same_level_iff k z₁ z₃).1
          (T.sameTree_trans ((T.sameTree_same_level_iff k z₁ z₂).2 hs12)
            ((T.sameTree_same_level_iff k z₂ z₃).2 hs23))
      simp only [treeLT, dite_eq_left hs12] at h12
      simp only [treeLT, dite_eq_left hs23] at h23
      simp only [treeLT, dite_eq_left hs13]
      exact T.treeLT_trans_same k hs12 hs23 hs13 h12 h23
    · have hq12 : Quotient.mk T.sameTreeSetoid (k, z₁) = Quotient.mk T.sameTreeSetoid (k, z₂) :=
        Quotient.sound ((T.sameTree_same_level_iff k z₁ z₂).2 hs12)
      have hs13 : ¬∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₃ := fun h ↦
        hs23 ((T.sameTree_same_level_iff k z₂ z₃).1
          (T.sameTree_trans (T.sameTree_symm ((T.sameTree_same_level_iff k z₁ z₂).2 hs12))
            ((T.sameTree_same_level_iff k z₁ z₃).2 h)))
      simp only [treeLT, dite_eq_right hs23] at h23
      simp only [treeLT, dite_eq_right hs13, hq12]
      exact h23
  · by_cases hs23 : ∃ n : ℕ, T.anc (k - n) n z₂ = T.anc (k - n) n z₃
    · have hq23 : Quotient.mk T.sameTreeSetoid (k, z₂) = Quotient.mk T.sameTreeSetoid (k, z₃) :=
        Quotient.sound ((T.sameTree_same_level_iff k z₂ z₃).2 hs23)
      have hs13 : ¬∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₃ := fun h ↦
        hs12 ((T.sameTree_same_level_iff k z₁ z₂).1
          (T.sameTree_trans ((T.sameTree_same_level_iff k z₁ z₃).2 h)
            (T.sameTree_symm ((T.sameTree_same_level_iff k z₂ z₃).2 hs23))))
      simp only [treeLT, dite_eq_right hs12] at h12
      simp only [treeLT, dite_eq_right hs13, ← hq23]
      exact h12
    · have hq12 : WellOrderingRel (Quotient.mk T.sameTreeSetoid (k, z₁))
          (Quotient.mk T.sameTreeSetoid (k, z₂)) := by simpa [treeLT, hs12] using h12
      have hq23 : WellOrderingRel (Quotient.mk T.sameTreeSetoid (k, z₂))
          (Quotient.mk T.sameTreeSetoid (k, z₃)) := by simpa [treeLT, hs23] using h23
      have hq13 := trans_of WellOrderingRel hq12 hq23
      have hs13 : ¬∃ n : ℕ, T.anc (k - n) n z₁ = T.anc (k - n) n z₃ := fun h ↦
        irrefl_of WellOrderingRel _
          ((Quotient.sound (s := T.sameTreeSetoid) ((T.sameTree_same_level_iff k z₁ z₃).2 h)) ▸
            hq13)
      simpa [treeLT, hs13] using hq13

/-- **Tree-compatibility:** if `parent k w₁ < parent k w₂` at level `k`, then `w₁ < w₂` at
level `k + 1`. -/
lemma treeLT_of_parent (T : NetTree X) {k : ℤ} {w₁ w₂ : X}
    (h : T.treeLT k (T.parent k w₁) (T.parent k w₂)) : T.treeLT (k + 1) w₁ w₂ := by
  classical
  have hp_ne : T.parent k w₁ ≠ T.parent k w₂ := fun heq ↦ T.treeLT_irrefl k _ (heq ▸ h)
  have hw_ne : w₁ ≠ w₂ := fun heq ↦ hp_ne (congrArg _ heq)
  have hanc_step : ∀ (n : ℕ) (w : X),
      T.anc ((k + 1) - (n + 1 : ℕ)) (n + 1) w = T.anc (k - n) n (T.parent k w) := by
    intro n w
    have hk : (k + 1) - ((n + 1 : ℕ) : ℤ) = k - (n : ℤ) := by omega
    have hkn : k - (n : ℤ) + (n : ℤ) = k := by omega
    rw [hk, anc, hkn]
  by_cases hs : ∃ n : ℕ, T.anc (k - n) n (T.parent k w₁) = T.anc (k - n) n (T.parent k w₂)
  · have hs1 : ∃ n : ℕ, T.anc ((k + 1) - n) n w₁ = T.anc ((k + 1) - n) n w₂ :=
      let ⟨n, hn⟩ := hs; ⟨n + 1, by rw [hanc_step, hanc_step, hn]⟩
    have hn1 : Nat.find hs1 = Nat.find hs + 1 := by
      -- The merge depth increases by exactly 1 when stepping from parents to children.
      refine le_antisymm
        (Nat.find_min' hs1 (by rw [hanc_step, hanc_step]; exact Nat.find_spec hs)) ?_
      have hpos : 0 < Nat.find hs1 := by
        by_contra h0
        have hspec := Nat.find_spec hs1
        rw [Nat.eq_zero_of_not_pos h0] at hspec
        exact hw_ne (by simpa [anc] using hspec)
      have hspec := Nat.find_spec hs1
      rw [← Nat.sub_add_cancel hpos, hanc_step, hanc_step] at hspec
      have hle := Nat.find_min' hs hspec
      omega
    have hn_pos : 0 < Nat.find hs := by
      by_contra h0
      have hspec := Nat.find_spec hs
      rw [Nat.eq_zero_of_not_pos h0] at hspec
      exact hp_ne (by simpa [anc] using hspec)
    simp only [treeLT, dite_eq_left hs] at h
    simp only [treeLT, dite_eq_left hs1, hn1, Nat.add_sub_cancel]
    refine ⟨hw_ne, ?_⟩
    rw [← Nat.sub_add_cancel hn_pos, hanc_step, hanc_step]
    exact h.2
  · have hs1 : ¬∃ n : ℕ, T.anc ((k + 1) - n) n w₁ = T.anc ((k + 1) - n) n w₂ := by
      rintro ⟨n, hn⟩
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact hw_ne (by simpa [anc] using hn)
      · rw [← Nat.sub_add_cancel hpos, hanc_step, hanc_step] at hn
        exact hs ⟨n - 1, hn⟩
    have hq1 := Quotient.sound (s := T.sameTreeSetoid) (T.sameTree_parent k w₁)
    have hq2 := Quotient.sound (s := T.sameTreeSetoid) (T.sameTree_parent k w₂)
    simp only [treeLT, dite_eq_right hs] at h
    simp only [treeLT, dite_eq_right hs1, hq1, hq2]
    exact h

/-! ### Exact nested Borel partition -/

/-- Exact dyadic cube: `cube k z = qbar k z \ ⋃_{z' < z} qbar k z'`. -/
noncomputable def cube (T : NetTree X) (k : ℤ) (z : X) : Set X :=
  T.qbar k z \ ⋃ z' ∈ {z' ∈ T.Z k | T.treeLT k z' z}, T.qbar k z'

lemma mem_cube_iff (T : NetTree X) (k : ℤ) (z x : X) :
    x ∈ T.cube k z ↔ x ∈ T.qbar k z ∧ ∀ z' ∈ T.Z k, T.treeLT k z' z → x ∉ T.qbar k z' := by
  simp only [cube, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
  tauto

lemma measurableSet_cube (T : NetTree X) [MeasurableSpace X] [BorelSpace X] (k : ℤ) (z : X) :
    MeasurableSet (T.cube k z) :=
  isClosed_closure.measurableSet.diff
    (MeasurableSet.biUnion ((T.countable_Z k).mono fun _ h ↦ h.1)
      fun _ _ ↦ isClosed_closure.measurableSet)

lemma pairwiseDisjoint_cube (T : NetTree X) (k : ℤ) :
    Pairwise (Function.onFun Disjoint fun z : T.Z k ↦ T.cube k z.val) := by
  intro z₁ z₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have hne' : z₁.val ≠ z₂.val := fun h ↦ hne (Subtype.ext h)
  rcases T.treeLT_total k hne' with hlt | hgt
  · exact hx₂.2 (mem_biUnion ⟨z₁.property, hlt⟩ hx₁.1)
  · exact hx₁.2 (mem_biUnion ⟨z₂.property, hgt⟩ hx₂.1)

lemma exists_min_treeLT (T : NetTree X) (k : ℤ) {S : Set X} (hfin : S.Finite) (hne : S.Nonempty) :
    ∃ z ∈ S, ∀ z' ∈ S, ¬T.treeLT k z' z := by
  revert hne
  refine Set.Finite.induction_on
    (motive := fun S _ ↦ S.Nonempty → ∃ z ∈ S, ∀ z' ∈ S, ¬T.treeLT k z' z)
    S hfin (fun h ↦ (Set.not_nonempty_empty h).elim) (@fun a s _ _ ih _ ↦ ?_)
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · exact ⟨a, mem_insert a ∅, fun z' hz' ↦ by
      rcases mem_insert_iff.1 hz' with rfl | h
      · exact T.treeLT_irrefl k z'
      · exact h.elim⟩
  · obtain ⟨m, hmS, hmin⟩ := ih hsne
    by_cases hlt : T.treeLT k a m
    · exact ⟨a, mem_insert a s, fun z' hz' ↦ by
        rcases mem_insert_iff.1 hz' with rfl | hz's
        · exact T.treeLT_irrefl k z'
        · exact fun hza ↦ hmin z' hz's (T.treeLT_trans k hza hlt)⟩
    · exact ⟨m, mem_insert_of_mem a hmS, fun z' hz' ↦ by
        rcases mem_insert_iff.1 hz' with rfl | hz's
        · exact hlt
        · exact hmin z' hz's⟩

lemma iUnion_cube (T : NetTree X) (k : ℤ) : (⋃ z : T.Z k, T.cube k z.val) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨z, ⟨hzZ, hxq⟩, hzmin⟩ :=
    T.exists_min_treeLT k (T.finite_mem_qbar k x) (T.exists_mem_qbar k x)
  refine mem_iUnion.2 ⟨⟨z, hzZ⟩, (T.mem_cube_iff k z x).2 ⟨hxq, ?_⟩⟩
  exact fun z' hz'Z hlt hxq' ↦ hzmin z' ⟨hz'Z, hxq'⟩ hlt

lemma ball_subset_cube (T : NetTree X) {k : ℤ} {z : X} (hz : z ∈ T.Z k) :
    ball z ((1 / 3) * scale ^ k) ⊆ T.cube k z := by
  intro x hx
  refine (T.mem_cube_iff k z x).2 ⟨T.ball_subset_qbar hz hx, ?_⟩
  intro z' hz'Z hlt hxq'
  have hne : z' ≠ z := fun h ↦ T.treeLT_irrefl k z (h ▸ hlt)
  exact Set.disjoint_left.1 (T.disjoint_ball_qbar hz hz'Z hne) hx hxq'

lemma cube_subset_ball (T : NetTree X) (k : ℤ) (z : X) : T.cube k z ⊆ ball z (2 * scale ^ k) :=
  sdiff_subset.trans (T.qbar_subset_ball k z)

lemma cube_subset_parent (T : NetTree X) {k : ℤ} {w : X} (hw : w ∈ T.Z (k + 1)) :
    T.cube (k + 1) w ⊆ T.cube k (T.parent k w) := by
  intro x hx
  rw [T.mem_cube_iff] at hx ⊢
  obtain ⟨hxq, hxnot⟩ := hx
  have hpZ : T.parent k w ∈ T.Z k := T.parent_mem k hw
  refine ⟨?_, ?_⟩
  · rw [T.qbar_eq_biUnion_children hpZ]
    exact mem_biUnion ⟨hw, rfl⟩ hxq
  · intro z' hz'Z hlt hxq'
    rw [T.qbar_eq_biUnion_children hz'Z] at hxq'
    obtain ⟨w', ⟨hw'Z, hpw'⟩, hxw'⟩ := mem_iUnion₂.1 hxq'
    exact hxnot w' hw'Z (T.treeLT_of_parent (hpw'.symm ▸ hlt)) hxw'

lemma cube_subset_anc (T : NetTree X) (k : ℤ) :
    ∀ (n : ℕ) {w : X}, w ∈ T.Z (k + n) → T.cube (k + n) w ⊆ T.cube k (T.anc k n w)
  | 0, _, _ => by simp [anc]
  | n + 1, w, hw => by
    have hstep : k + ((n + 1 : ℕ) : ℤ) = (k + (n : ℕ)) + 1 := by omega
    rw [hstep] at hw ⊢
    exact (T.cube_subset_parent hw).trans (T.cube_subset_anc k n (T.parent_mem _ hw))

/-! ### Christ's small-boundary property -/

/-- Boundary layer of `Q = cube k z` at depth `j : ℕ`. -/
noncomputable def bdryLayer (T : NetTree X) (k : ℤ) (z : X) (j : ℕ) : Set X :=
  {x ∈ T.cube k z |
    Metric.infEDist x (T.cube k z)ᶜ < ENNReal.ofReal ((1 / 6) * scale ^ (k + (j : ℤ)))}

lemma disjoint_ball_bdryLayer (T : NetTree X) {k : ℤ} {z w : X} {j : ℕ}
    (hw : w ∈ T.Z (k + j)) (hsub : T.cube (k + j) w ⊆ T.cube k z) :
    Disjoint (ball w ((1 / 6) * scale ^ (k + (j : ℤ)))) (T.bdryLayer k z j) := by
  rw [Set.disjoint_left]
  intro u hu hlayer
  have hge : ENNReal.ofReal ((1 / 6) * scale ^ (k + (j : ℤ))) ≤
      Metric.infEDist u (T.cube k z)ᶜ := by
    refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    have hy_not : y ∉ ball w ((1 / 3) * scale ^ (k + (j : ℤ))) :=
      fun hyb ↦ hy (hsub (T.ball_subset_cube hw hyb))
    rw [mem_ball, not_lt] at hy_not
    rw [mem_ball] at hu
    have hdist : (1 / 6) * scale ^ (k + (j : ℤ)) ≤ dist u y := by
      linarith [dist_triangle y u w, dist_comm y u, dist_comm u w]
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hdist
  exact hge.not_gt hlayer.2

lemma subcube_subset_bdryLayer (T : NetTree X) {k : ℤ} {z w : X} {j : ℕ}
    (hsub : T.cube (k + (j + 2 : ℕ)) w ⊆ T.cube k z)
    (hmeet : (T.cube (k + (j + 2 : ℕ)) w ∩ T.bdryLayer k z (j + 2)).Nonempty) :
    T.cube (k + (j + 2 : ℕ)) w ⊆ T.bdryLayer k z j := by
  obtain ⟨x, hxQ, -, hxinf⟩ := hmeet
  rw [Metric.infEDist_lt_iff] at hxinf
  obtain ⟨y, hyc, hxy⟩ := hxinf
  have hxy_d : dist x y < (1 / 6) * scale ^ (k + ((j + 2 : ℕ) : ℤ)) := by
    rw [edist_dist] at hxy
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (zpow_scale_pos _))).1 hxy
  intro u huQ
  refine ⟨hsub huQ, Metric.infEDist_lt_iff.2 ⟨y, hyc, ?_⟩⟩
  have hux : dist u x < 4 * scale ^ (k + ((j + 2 : ℕ) : ℤ)) := by
    have huB := T.cube_subset_ball _ w huQ
    have hxB := T.cube_subset_ball _ w hxQ
    rw [mem_ball] at huB hxB
    linarith [dist_triangle u w x, dist_comm x w]
  have hpow : scale ^ (k + ((j + 2 : ℕ) : ℤ)) = (1 / 64 : ℝ) * scale ^ (k + (j : ℤ)) := by
    have hstep : k + ((j + 2 : ℕ) : ℤ) = (k + (j : ℤ)) + 2 := by omega
    rw [hstep, zpow_add₀ scale_pos.ne']; norm_num [scale]; ring
  have huy : dist u y < (1 / 6) * scale ^ (k + (j : ℤ)) := by
    have htri := dist_triangle u x y
    rw [hpow] at hux hxy_d
    linarith [zpow_scale_pos (k + (j : ℤ))]
  rw [edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) (zpow_scale_pos _))).2 huy

/-- Positivity and range bounds for the Christ small-boundary parameters
`η = 1 - (max D 2)⁻⁴` and `κ = -log η / (2 log 8)`. -/
lemma small_boundary_params_pos (D : ℝ≥0) :
    let D' : ℝ≥0 := max D 2
    let η : ℝ := 1 - (D' : ℝ) ^ (-4 : ℤ)
    let κ : ℝ := -Real.log η / (2 * Real.log 8)
    0 < η ∧ η < 1 ∧ 0 < κ := by
  intro D' η κ
  have hD'2 : (2 : ℝ) ≤ D' := by exact_mod_cast le_max_right D 2
  have hD'pos : (0 : ℝ) < D' := by linarith
  have hD'4_gt : (1 : ℝ) < (D' : ℝ) ^ 4 := by
    have : (2 : ℝ) ^ 4 ≤ (D' : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hD'2 4
    linarith
  have hη_pos : 0 < η := by
    have : (D' : ℝ) ^ (-4 : ℤ) < 1 := by
      rw [zpow_neg, zpow_ofNat]; exact inv_lt_one_of_one_lt₀ hD'4_gt
    linarith
  have hη_lt : η < 1 := by linarith [zpow_pos hD'pos (-4 : ℤ)]
  have hκ_pos : 0 < κ :=
    div_pos (neg_pos.2 (Real.log_neg hη_pos hη_lt))
      (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 8)])
  exact ⟨hη_pos, hη_lt, hκ_pos⟩

/-- Removing the inner ball `ball w ((1 / 6) * scale ^ l)` from `cube l w` reduces its measure
by at least a factor `1 - (max D 2)⁻⁴`. -/
lemma measure_cube_diff_ball_le (T : NetTree X) [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    {l : ℤ} {w : X} (hw : w ∈ T.Z l) :
    μ (T.cube l w \ ball w ((1 / 6) * scale ^ l)) ≤
      ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) * μ (T.cube l w) := by
  set D' : ℝ≥0 := max D 2
  have hD' : IsDoubling μ D' := hD.mono (le_max_left D 2)
  have hD'2 : (2 : ℝ) ≤ D' := by exact_mod_cast le_max_right D 2
  have hD'pos : (0 : ℝ) < D' := by linarith
  set η : ℝ := 1 - (D' : ℝ) ^ (-4 : ℤ)
  have hη_nn : 0 ≤ η := (small_boundary_params_pos D).1.le
  set r := (1 / 6) * scale ^ l
  have hball_sub : ball w r ⊆ T.cube l w :=
    (ball_subset_ball (by dsimp only [r]; linarith [zpow_scale_pos l])).trans
      (T.ball_subset_cube hw)
  have hdoub : μ (T.cube l w) ≤ (D' : ℝ≥0∞) ^ 4 * μ (ball w r) := by
    have h16 : 2 * scale ^ l ≤ 2 ^ 4 * r := by norm_num [r]; linarith [zpow_scale_pos l]
    calc μ (T.cube l w) ≤ μ (ball w (2 ^ 4 * r)) :=
            measure_mono ((T.cube_subset_ball l w).trans (ball_subset_ball h16))
      _ ≤ (D' : ℝ≥0∞) ^ 4 * μ (ball w r) := hD'.measure_ball_two_pow_mul_le w r 4
  have hfin : μ (T.cube l w) ≠ ∞ :=
    ne_top_of_le_ne_top (hD'.measure_ball_ne_top w _) (measure_mono (T.cube_subset_ball l w))
  have hfin_b : μ (ball w r) ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hball_sub)
  rw [measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet hfin_b]
  have hlb : ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) * μ (T.cube l w) ≤ μ (ball w r) := by
    rw [zpow_neg, zpow_ofNat, ENNReal.ofReal_inv_of_pos (pow_pos hD'pos 4),
      ← ENNReal.div_eq_inv_mul,
      ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 (pow_pos hD'pos 4)).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
    rw [mul_comm, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow]
    exact hdoub
  have hsum : ENNReal.ofReal η + ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) = 1 := by
    rw [← ENNReal.ofReal_add hη_nn (zpow_nonneg hD'pos.le _)]; simp [η]
  exact tsub_le_iff_right.2 (by
    calc μ (T.cube l w)
        = (ENNReal.ofReal η + ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ))) * μ (T.cube l w) := by
            rw [hsum, one_mul]
      _ = ENNReal.ofReal η * μ (T.cube l w) +
            ENNReal.ofReal ((D' : ℝ) ^ (-4 : ℤ)) * μ (T.cube l w) := add_mul _ _ _
      _ ≤ ENNReal.ofReal η * μ (T.cube l w) + μ (ball w r) := add_le_add_right hlb _)

/-- Two-step measure contraction of the boundary layers. -/
lemma measure_bdryLayer_step (T : NetTree X) [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D)
    {k : ℤ} {z : X} (hz : z ∈ T.Z k) (j : ℕ) :
    μ (T.bdryLayer k z (j + 2)) ≤
      ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) * μ (T.bdryLayer k z j) := by
  set l : ℤ := k + ((j + 2 : ℕ) : ℤ)
  set η : ℝ := 1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)
  set W : Set X := {w ∈ T.Z l |
    T.cube l w ⊆ T.cube k z ∧ (T.cube l w ∩ T.bdryLayer k z (j + 2)).Nonempty}
  have hW_count : W.Countable := (T.countable_Z l).mono fun _ h ↦ h.1
  have hcov : T.bdryLayer k z (j + 2) ⊆
      ⋃ w ∈ W, T.cube l w \ ball w ((1 / 6) * scale ^ l) := by
    intro x hx
    have hxU : x ∈ ⋃ w : T.Z l, T.cube l w.val := by rw [T.iUnion_cube]; trivial
    obtain ⟨w, hxw⟩ := mem_iUnion.1 hxU
    have hsub_anc : T.cube l w.val ⊆ T.cube k (T.anc k (j + 2) w.val) :=
      T.cube_subset_anc k (j + 2) w.property
    have heq : T.anc k (j + 2) w.val = z := by
      by_contra hne
      have hdisj := T.pairwiseDisjoint_cube k
        (by intro h; exact hne (congrArg Subtype.val h) :
          (⟨T.anc k (j + 2) w.val, T.anc_mem k _ w.property⟩ : T.Z k) ≠ ⟨z, hz⟩)
      exact Set.disjoint_left.1 hdisj (hsub_anc hxw) hx.1
    have hsub : T.cube l w.val ⊆ T.cube k z := heq ▸ hsub_anc
    refine mem_biUnion ⟨w.property, hsub, ⟨x, hxw, hx⟩⟩ ⟨hxw, ?_⟩
    exact Set.disjoint_right.1 (T.disjoint_ball_bdryLayer w.property hsub) hx
  have hdisj : W.PairwiseDisjoint (T.cube l) := fun a ha b hb hab ↦
    T.pairwiseDisjoint_cube l
      (by intro h; exact hab (congrArg Subtype.val h) : (⟨a, ha.1⟩ : T.Z l) ≠ ⟨b, hb.1⟩)
  have hW_sub : (⋃ w ∈ W, T.cube l w) ⊆ T.bdryLayer k z j :=
    iUnion₂_subset fun _ hw ↦ T.subcube_subset_bdryLayer hw.2.1 hw.2.2
  have : Countable W := hW_count.to_subtype
  calc μ (T.bdryLayer k z (j + 2))
      ≤ μ (⋃ w ∈ W, T.cube l w \ ball w ((1 / 6) * scale ^ l)) := measure_mono hcov
    _ ≤ ∑' w : W, μ (T.cube l w.val \ ball w.val ((1 / 6) * scale ^ l)) := by
        rw [biUnion_eq_iUnion]; exact measure_iUnion_le _
    _ ≤ ∑' w : W, ENNReal.ofReal η * μ (T.cube l w.val) :=
        tsum_le_tsum fun w ↦ T.measure_cube_diff_ball_le hD w.property.1
    _ = ENNReal.ofReal η * ∑' w : W, μ (T.cube l w.val) := by rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal η * μ (⋃ w ∈ W, T.cube l w) := by
        rw [measure_biUnion hW_count hdisj (fun _ _ ↦ T.measurableSet_cube l _)]
    _ ≤ ENNReal.ofReal η * μ (T.bdryLayer k z j) := by gcongr

/-- Numerical comparison converting `0 < t < 1 / 6` to an even boundary layer `2 * m'`. -/
lemma exists_bdryLayer_index {η t : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (ht0 : 0 < t)
    (ht : t < 1 / 6) :
    let κ : ℝ := -Real.log η / (2 * Real.log 8)
    ∃ m' : ℕ, t < (1 / 6) * scale ^ (2 * m') ∧ η ^ m' ≤ (6 : ℝ) ^ κ * η⁻¹ * t ^ κ := by
  intro κ
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have h6t_pos : 0 < 6 * t := by linarith
  have h6t_lt : 6 * t < 1 := by linarith
  have harg_pos : 0 < -Real.log (6 * t) / (2 * Real.log 8) :=
    div_pos (neg_pos.2 (Real.log_neg h6t_pos h6t_lt)) (by linarith)
  -- Choose m' so that scale ^ (2 * m') barely exceeds 6 * t.
  set m' : ℕ := ⌈-Real.log (6 * t) / (2 * Real.log 8)⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈-Real.log (6 * t) / (2 * Real.log 8)⌉₊ := Nat.ceil_pos.2 harg_pos
  have hm'_lt : (m' : ℝ) < -Real.log (6 * t) / (2 * Real.log 8) := by
    have hcast : (m' : ℝ) = (⌈-Real.log (6 * t) / (2 * Real.log 8)⌉₊ : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub hceil_pos
    rw [hcast, sub_lt_iff_lt_add]
    exact Nat.ceil_lt_add_one harg_pos.le
  have hm'_ge : -Real.log (6 * t) / (2 * Real.log 8) ≤ (m' : ℝ) + 1 := by
    have hcast : ((m' : ℝ) + 1) = (⌈-Real.log (6 * t) / (2 * Real.log 8)⌉₊ : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hceil_pos
    rw [hcast]; exact Nat.le_ceil _
  refine ⟨m', ?_, ?_⟩
  · have hlog_lt : (2 * m' : ℝ) * Real.log 8 < -Real.log (6 * t) := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * Real.log 8)).1 hm'_lt
      linarith
    have hexp := Real.exp_lt_exp.2 hlog_lt
    rw [mul_comm _ (Real.log 8), Real.exp_neg, Real.exp_log h6t_pos, Real.exp_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 8)] at hexp
    have h8pow : (8 : ℝ) ^ (2 * m' : ℝ) = (scale ^ (2 * m'))⁻¹ := by
      have hcast : (2 * m' : ℝ) = ((2 * m' : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast, scale, one_div, inv_pow, inv_inv]
    rw [h8pow] at hexp
    have hinv : 6 * t < scale ^ (2 * m') :=
      (inv_lt_inv₀ (pow_pos scale_pos _) h6t_pos).1 hexp
    linarith
  · have hlog_η : Real.log η < 0 := Real.log_neg hη0 hη1
    have hle_exp : ((m' : ℝ) + 1) * Real.log η ≤ κ * Real.log (6 * t) := by
      have h1 := mul_le_mul_of_nonpos_right hm'_ge hlog_η.le
      have hrhs : (-Real.log (6 * t) / (2 * Real.log 8)) * Real.log η = κ * Real.log (6 * t) := by
        dsimp only [κ]; ring
      rwa [hrhs] at h1
    have hexp := Real.exp_le_exp.2 hle_exp
    rw [mul_comm ((m' : ℝ) + 1), mul_comm κ, Real.exp_mul, Real.exp_log hη0, Real.exp_mul,
      Real.exp_log h6t_pos, Real.rpow_add hη0, Real.rpow_natCast, Real.rpow_one,
      Real.mul_rpow (by norm_num) ht0.le] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (inv_nonneg.2 hη0.le)
    rw [mul_assoc, mul_inv_cancel₀ hη0.ne', mul_one] at hmul
    calc η ^ m' ≤ (6 : ℝ) ^ κ * t ^ κ * η⁻¹ := hmul
      _ = (6 : ℝ) ^ κ * η⁻¹ * t ^ κ := by ring

/-- Iterated geometric decay of even boundary layers: `μ(L_{2m}) ≤ ηᵐ μ(Q)`. -/
lemma measure_bdryLayer_even_le (T : NetTree X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {D : ℝ≥0} [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) {k : ℤ} {z : X} (hz : z ∈ T.Z k)
    (m : ℕ) :
    μ (T.bdryLayer k z (2 * m)) ≤
      ENNReal.ofReal ((1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) ^ m) * μ (T.cube k z) := by
  have hη_pos : 0 < 1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ) := (small_boundary_params_pos D).1
  induction m with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, ENNReal.ofReal_one, one_mul]
    exact measure_mono fun _ h ↦ h.1
  | succ m ih =>
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m]
    calc μ (T.bdryLayer k z (2 * m + 2))
        ≤ ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) *
            μ (T.bdryLayer k z (2 * m)) := T.measure_bdryLayer_step hD hz (2 * m)
      _ ≤ ENNReal.ofReal (1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) *
            (ENNReal.ofReal ((1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) ^ m) * μ (T.cube k z)) := by
          gcongr
      _ = ENNReal.ofReal ((1 - ((max D 2 : ℝ≥0) : ℝ) ^ (-4 : ℤ)) ^ (m + 1)) * μ (T.cube k z) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hη_pos.le, pow_succ']

/-- **Christ's small-boundary estimate** for the constructed cubes. -/
lemma small_boundary (T : NetTree X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {D : ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hD : IsDoubling μ D) {k : ℤ} {z : X} (hz : z ∈ T.Z k)
    {t : ℝ} (ht0 : 0 < t) :
    let D' : ℝ≥0 := max D 2
    let η : ℝ := 1 - (D' : ℝ) ^ (-4 : ℤ)
    let κ : ℝ := -Real.log η / (2 * Real.log 8)
    let C_bd : ℝ := (6 : ℝ) ^ κ * η⁻¹
    μ {x ∈ T.cube k z | Metric.infEDist x (T.cube k z)ᶜ ≤ ENNReal.ofReal (t * scale ^ k)} ≤
      ENNReal.ofReal (C_bd * t ^ κ) * μ (T.cube k z) := by
  intro D' η κ C_bd
  obtain ⟨hη_pos, hη_lt, hκ_pos⟩ := small_boundary_params_pos D
  -- For t ≥ 1 / 6 the factor C_bd * t ^ κ ≥ 1; for t < 1 / 6 embed into an even boundary layer.
  by_cases ht : (1 / 6 : ℝ) ≤ t
  · have hge1 : (1 : ℝ) ≤ C_bd * t ^ κ := by
      have hpow : (1 : ℝ) ≤ (6 * t) ^ κ := Real.one_le_rpow (by linarith) hκ_pos.le
      rw [Real.mul_rpow (by norm_num) ht0.le] at hpow
      have hinv : 1 ≤ η⁻¹ := (one_le_inv₀ hη_pos).2 hη_lt.le
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((6 : ℝ) ^ κ * t ^ κ) * η⁻¹ := mul_le_mul hpow hinv zero_le_one (by positivity)
        _ = C_bd * t ^ κ := by ring
    calc μ {x ∈ T.cube k z | Metric.infEDist x (T.cube k z)ᶜ ≤ ENNReal.ofReal (t * scale ^ k)}
        ≤ μ (T.cube k z) := measure_mono fun _ h ↦ h.1
      _ = 1 * μ (T.cube k z) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (C_bd * t ^ κ) * μ (T.cube k z) := by
          gcongr; exact ENNReal.one_le_ofReal.2 hge1
  · push Not at ht
    obtain ⟨m', ht_lt, hη_bound⟩ := exists_bdryLayer_index hη_pos hη_lt ht0 ht
    have hsub_layer :
        {x ∈ T.cube k z | Metric.infEDist x (T.cube k z)ᶜ ≤ ENNReal.ofReal (t * scale ^ k)} ⊆
          T.bdryLayer k z (2 * m') := by
      intro x ⟨hxQ, hxle⟩
      refine ⟨hxQ, hxle.trans_lt ?_⟩
      have hpow : scale ^ (k + ((2 * m' : ℕ) : ℤ)) = scale ^ (2 * m') * scale ^ k := by
        rw [zpow_add₀ scale_pos.ne', zpow_natCast, mul_comm]
      rw [hpow, ← mul_assoc]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (mul_pos (by norm_num) (pow_pos scale_pos _))
        (zpow_scale_pos k))).2 (mul_lt_mul_of_pos_right ht_lt (zpow_scale_pos k))
    calc μ {x ∈ T.cube k z | Metric.infEDist x (T.cube k z)ᶜ ≤ ENNReal.ofReal (t * scale ^ k)}
        ≤ μ (T.bdryLayer k z (2 * m')) := measure_mono hsub_layer
      _ ≤ ENNReal.ofReal (η ^ m') * μ (T.cube k z) := T.measure_bdryLayer_even_le hD hz m'
      _ ≤ ENNReal.ofReal (C_bd * t ^ κ) * μ (T.cube k z) := by gcongr

end NetTree

end DyadicSystem.Construction

public section

/-- **Existence of a dyadic system on a space of homogeneous type** (Christ (1990), Theorem 11;
Hytönen–Kairema (2012), Theorem 2.2). Every pseudometric Borel space `(X, d, μ)` with a locally
finite, open-positive doubling measure `μ` with constant `D` admits a `TauCeti.DyadicSystem`
with `δ = 1 / 8`, `c₀ = 1 / 3`, `C₀ = 2`, and small-boundary constants depending only on
`D`. -/
theorem exists_dyadicSystem {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) :
    Nonempty (DyadicSystem X μ) := by
  let T := DyadicSystem.Construction.buildNetTree hD
  let D' : ℝ≥0 := max D 2
  let η : ℝ := 1 - (D' : ℝ) ^ (-4 : ℤ)
  let κ : ℝ := -Real.log η / (2 * Real.log 8)
  let C_bd : ℝ := (6 : ℝ) ^ κ * η⁻¹
  obtain ⟨hη_pos, _, hκ_pos⟩ := DyadicSystem.Construction.NetTree.small_boundary_params_pos D
  -- Package the constructed net tree and Christ cubes into a DyadicSystem.
  exact ⟨{
    δ := DyadicSystem.Construction.scale
    c₀ := 1 / 3
    C₀ := 2
    κ := κ
    C_bd := C_bd
    δ_pos := DyadicSystem.Construction.scale_pos
    δ_lt_one := DyadicSystem.Construction.scale_lt_one
    c₀_pos := by norm_num
    c₀_le_C₀ := by norm_num
    κ_pos := hκ_pos
    C_bd_nonneg := by positivity
    centers := T.Z
    countable_centers := T.countable_Z
    cube := fun k z ↦ T.cube k z.val
    measurableSet_cube := fun k z ↦ T.measurableSet_cube k z.val
    pairwiseDisjoint_cube := T.pairwiseDisjoint_cube
    iUnion_cube := T.iUnion_cube
    ball_subset_cube := fun k z ↦ T.ball_subset_cube z.property
    cube_subset_ball := fun k z ↦ T.cube_subset_ball k z.val
    parent := fun k w ↦ ⟨T.parent k w.val, T.parent_mem k w.property⟩
    cube_subset_parent := fun k w ↦ T.cube_subset_parent w.property
    small_boundary := fun k z {_} ht0 _ ↦ T.small_boundary hD z.property ht0
  }⟩

end

end TauCeti
