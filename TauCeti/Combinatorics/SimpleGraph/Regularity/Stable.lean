/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Mathlib.Order.Partition.Equipartition
public import TauCeti.Combinatorics.SimpleGraph.OrderProperty
public import TauCeti.Combinatorics.SimpleGraph.Regularity.Excellent
public import TauCeti.Combinatorics.SimpleGraph.SpecialTree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Regularity.Extraction
import TauCeti.Combinatorics.SimpleGraph.Regularity.Redistribution
import TauCeti.Combinatorics.SimpleGraph.Regularity.RegularPair
import TauCeti.Combinatorics.SimpleGraph.Regularity.Splitting

/-!
# The stable regularity lemma

Szemerédi's regularity lemma partitions the vertices of a graph into boundedly many parts of almost
equal size, all but a few pairs of which are regular. The bound is a tower of exponentials, and the
half-graphs show that irregular pairs cannot be avoided. Malliaris and Shelah's stable regularity
lemma says that half-graphs are the only obstruction: in a graph without the `k`-order property
**all** pairs are regular, with densities close to `0` or `1`, and for large vertex sets the number
of parts is polynomial in `ε⁻¹`, of degree depending only on `k`.

## The construction

The partition is built for goodness (`SimpleGraph.IsGood`), at any tolerance `0 < η ≤ 1`. Let `A` be
a large set of vertices containing the leaves of no special tree of height `t`, and put
`q = ⌈3 / η⌉` and `s = ⌊#A / q ^ t⌋`.

1. Extract disjoint `q⁻¹`-good sets of sizes `q ^ j * s` with `j < t`, until fewer than
   `q ^ (t - 1) * s` vertices are left over
   (`SimpleGraph.exists_finpartition_isGood_of_not_hasSpecialTreeIn`).
2. Split each of them into blocks of `s` vertices, each `(q⁻¹ + η / 12)`-good
   (`SimpleGraph.exists_isEquipartition_isGood`).
3. Distribute the leftover vertices evenly over the blocks
   (`SimpleGraph.exists_isEquipartition_isGood_of_card_eq`). They number at most a `(q - 1)⁻¹`
   fraction of the vertices in the blocks, so this costs at most `(q - 1)⁻¹ + s⁻¹` in the tolerance.

The final tolerance is at most `(1/3 + 1/12 + 1/2 + 1/12) η = η`, and the number of parts is less
than `2 q ^ t ≤ 2 (4 / η) ^ t`. The other statements are instances of this one. By the bridge
`SimpleGraph.IsGood.isExcellent`, parts that are `ε (1 - 2 ε)`-good are `ε`-excellent and pairwise
`ε`-uniform; and parts that are pairwise `ε² / 2`-uniform are pairwise `ε`-regular. In the
statements for sets of any size, the sets too small for this construction are partitioned into
singletons.

## Main results

* `SimpleGraph.exists_isEquipartition_isGood_card_lt`: the partition into fewer than
  `2 (4 / η) ^ t` parts, each `η`-good.
* `SimpleGraph.exists_isEquipartition_isExcellent_card_lt`: for `ε ≤ 1/4`, large sets are
  partitioned into fewer than `2 (8 / ε) ^ t` parts, which are `ε`-excellent and pairwise
  `ε`-uniform.
* `SimpleGraph.exists_isEquipartition_isExcellent`: the **stable regularity lemma**, for all
  `0 < ε < 1/2` and sets of any size, with a bound on the number of parts depending only on `k`
  and `ε`.
* `SimpleGraph.exists_isEquipartition_isUniform_card_lt`: the regular form. For `ε ≤ 2/5`, large
  sets are partitioned into fewer than `2 (4 / ε) ^ (2 t)` parts. All pairs of parts are `ε`-uniform
  in the sense of Szemerédi's regularity lemma, and large subsets of any two parts have edge density
  less than `ε` or greater than `1 - ε`.
* `SimpleGraph.exists_isEquipartition_isUniform`: the regular form for all `0 < ε < 1/2` and sets of
  any size.

## References

* M. Malliaris and S. Shelah, *Regularity lemmas for stable graphs*, Trans. Amer. Math. Soc. 366
  (2014), no. 3, 1551–1585, Theorem 5.18 and Conclusion 5.19. The proof here differs from theirs: it
  carries goodness through the construction and obtains excellence only for the finished parts,
  because their Claim 5.13(3), on splitting excellent sets, is false (see
  `TauCeti.Combinatorics.SimpleGraph.Regularity.Splitting`).
-/

public section

open Finset

namespace SimpleGraph

universe u

/-! ### The partition into good parts -/

/-- **Extraction and splitting.** For `q > 0` and `γ > 0` there is `S` such that, in every graph
without the `k`-order property, for every positive `s ≥ S` and every set `A` containing the leaves
of no special tree of height `t`, all but fewer than `q ^ (t - 1) * s` vertices of `A` are
partitioned into blocks of `s` vertices, each `(q⁻¹ + γ)`-good. -/
theorem exists_finpartition_isGood_card_eq (k t : ℕ) {q : ℕ} (hq : 0 < q) {γ : ℝ} (hγ : 0 < γ) :
    ∃ S : ℕ, ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ G.HasOrderProperty k → ∀ {s : ℕ}, 0 < s → S ≤ s → ∀ {A : Finset V},
        ¬ G.HasSpecialTreeIn (A : Set V) t →
          ∃ B ⊆ A, #(A \ B) < q ^ (t - 1) * s ∧
            ∃ P : Finpartition B, ∀ X ∈ P.parts, #X = s ∧ G.IsGood ((q : ℝ)⁻¹ + γ) X := by
  choose N hN using fun j => exists_isEquipartition_isGood.{u} k (q ^ j) hγ
  refine ⟨(range t).sup N, fun G _ hG s hs hS A hT => ?_⟩
  obtain ⟨B, hBA, hB, P, hP⟩ := exists_finpartition_isGood_of_not_hasSpecialTreeIn hq hs hT
  -- each extracted set is large enough to be split into blocks of `s` vertices
  have split : ∀ Y ∈ P.parts, ∃ Q : Finpartition Y,
      ∀ X ∈ Q.parts, #X = s ∧ G.IsGood ((q : ℝ)⁻¹ + γ) X := by
    intro Y hY
    obtain ⟨⟨j, hj, hYc⟩, hYg⟩ := hP Y hY
    have hqj : 0 < q ^ j := pow_pos hq j
    obtain ⟨Q, -, -, hQ⟩ := hN j G hG Y hYg
      (hYc ▸ ((le_sup (mem_range.2 hj)).trans hS).trans (Nat.le_mul_of_pos_left s hqj))
      (hYc ▸ Nat.dvd_mul_right _ _)
    exact ⟨Q, fun X hX => ⟨by rw [(hQ X hX).1, hYc, Nat.mul_div_cancel_left _ hqj], (hQ X hX).2⟩⟩
  choose Q hQ using split
  refine ⟨B, hBA, hB, P.bind Q, fun X hX => ?_⟩
  obtain ⟨Y, hY, hXY⟩ := Finpartition.mem_bind.1 hX
  exact hQ Y hY X hXY

/-- The tolerance after redistribution: if `R` leftover vertices are distributed over `K` blocks of
`s` vertices, then the final tolerance is at most `η`. -/
private theorem inv_add_add_ceil_div_le {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {q s R K : ℕ}
    (hq : 3 / η ≤ q) (hs : 12 / η ≤ s) (hR : q * R ≤ K * s + R) :
    (q : ℝ)⁻¹ + η / 12 + ⌈(R : ℝ) / K⌉₊ / s ≤ η := by
  have hq0 : (0 : ℝ) < q := (by positivity : 0 < 3 / η).trans_le hq
  have hs0 : (0 : ℝ) < s := (by positivity : 0 < 12 / η).trans_le hs
  rw [div_le_iff₀ hη] at hq hs
  have hqinv : (q : ℝ)⁻¹ ≤ η / 3 := by
    rw [inv_le_iff_one_le_mul₀ hq0]
    linarith
  -- a block receives fewer than `s η / 2 + 1` vertices
  have hRK : (R : ℝ) / K ≤ s * η / 2 := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    have hR' : (q : ℝ) * R ≤ K * s + R := by exact_mod_cast hR
    nlinarith [mul_le_mul_of_nonneg_right hR' hη.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (by linarith : 0 ≤ q * η - η - 2)]
  have hceil : (⌈(R : ℝ) / K⌉₊ : ℝ) / s ≤ η / 2 + η / 12 := by
    rw [div_le_iff₀ hs0]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (R : ℝ) / K)]
  linarith

/-- The number of parts: if `K` blocks of `s` vertices fit into a set of `a` vertices, where
`s = ⌊a / Q⌋` is positive, then `K < 2 Q`. -/
private theorem lt_two_mul_of_mul_le {a s K Q : ℕ} (hs : 0 < s) (hK : K * s ≤ a)
    (ha : a < Q * (s + 1)) : K < 2 * Q := by
  refine lt_of_mul_lt_mul_right (a := s) ?_ s.zero_le
  calc K * s < Q * (s + 1) := hK.trans_lt ha
    _ ≤ Q * (s + s) := by gcongr; omega
    _ = 2 * Q * s := by ring

/-- **The stable regularity lemma, for goodness.** For all `k`, `t` and `0 < η ≤ 1`, in every graph
without the `k`-order property, every sufficiently large set of vertices containing the leaves of no
special tree of height `t` has an equipartition into fewer than `2 (4 / η) ^ t` parts, each
`η`-good. -/
theorem exists_isEquipartition_isGood_card_lt (k t : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ G.HasOrderProperty k → ∀ A : Finset V, ¬ G.HasSpecialTreeIn (A : Set V) t → N ≤ #A →
        ∃ P : Finpartition A, P.IsEquipartition ∧ (#P.parts : ℝ) < 2 * (4 / η) ^ t ∧
          ∀ X ∈ P.parts, G.IsGood η X := by
  set q := ⌈3 / η⌉₊
  have hq : 0 < q := Nat.ceil_pos.2 (by positivity)
  have hq4 : (q : ℝ) ≤ 4 / η := by
    have h1 : 1 ≤ 1 / η := (one_le_div hη).2 hη1
    calc (q : ℝ) ≤ 3 / η + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 3 / η + 1 / η := by gcongr
      _ = 4 / η := by ring
  obtain ⟨S, hS⟩ := exists_finpartition_isGood_card_eq.{u} k t hq (by positivity : 0 < η / 12)
  refine ⟨q ^ t * max S ⌈12 / η⌉₊, fun G _ hG A hT hA => ?_⟩
  have hqt : 0 < q ^ t := pow_pos hq t
  have hs12 : 0 < ⌈12 / η⌉₊ := Nat.ceil_pos.2 (by positivity)
  -- the size of the blocks
  obtain ⟨s, hs⟩ : ∃ s, s = #A / q ^ t := ⟨_, rfl⟩
  have hNs : max S ⌈12 / η⌉₊ ≤ s := hs ▸ (Nat.le_div_iff_mul_le hqt).2 (by rwa [mul_comm])
  have hs0 : 0 < s := hs12.trans_le ((le_max_right _ _).trans hNs)
  have hsA : q ^ t * s ≤ #A := hs ▸ Nat.mul_div_le _ _
  have hAs : #A < q ^ t * (s + 1) := hs ▸ Nat.lt_mul_div_succ _ hqt
  -- a special tree of height `0` is a vertex, so `t` is positive
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := Nat.exists_eq_succ_of_ne_zero <| by
    rintro rfl
    exact hT (hasSpecialTreeIn_zero.2 (coe_nonempty.2 (card_pos.1
      ((Nat.mul_pos hqt hs0).trans_le hsA))))
  obtain ⟨B, hBA, hB, P, hP⟩ := hS G hG hs0 ((le_max_left _ _).trans hNs) hT
  rw [Nat.add_sub_cancel] at hB
  have hBc : #B = #P.parts * s := by
    rw [← P.sum_card_parts, sum_const_nat fun X hX => (hP X hX).1]
  have hsum : #(A \ B) + #B = #A := card_sdiff_add_card_eq_card hBA
  have hqR : q * #(A \ B) ≤ #A :=
    (Nat.mul_le_mul_left q hB.le).trans ((by ring : q * (q ^ n * s) = q ^ (n + 1) * s).trans_le hsA)
  have hBne : B.Nonempty := by
    refine card_pos.1 (Nat.pos_of_ne_zero fun h0 => ?_)
    have : q ^ n * s ≤ q ^ (n + 1) * s :=
      Nat.mul_le_mul_right s (Nat.pow_le_pow_right hq n.le_succ)
    omega
  obtain ⟨Q, hQ, hQc, hQg⟩ := exists_isEquipartition_isGood_of_card_eq hBne hBA P
    (fun X hX => (hP X hX).1) fun X hX => (hP X hX).2
  refine ⟨Q, hQ, ?_, fun X hX => (hQg X hX).2.mono (inv_add_add_ceil_div_le hη hη1 (Nat.le_ceil _)
    (Nat.ceil_le.1 ((le_max_right _ _).trans hNs)) (by omega))⟩
  have hlt : #P.parts < 2 * q ^ (n + 1) := lt_two_mul_of_mul_le hs0 (by omega) hAs
  calc (#Q.parts : ℝ) < 2 * (q : ℝ) ^ (n + 1) := by rw [hQc]; exact_mod_cast hlt
    _ ≤ 2 * (4 / η) ^ (n + 1) := by gcongr

/-! ### The partition into excellent parts -/

section Parts

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}

/-- If the parts of a partition are `η`-good with `η ≤ ε (1 - 2 ε)`, then they are `ε`-excellent,
and hence pairwise `ε`-uniform. -/
private theorem isExcellent_and_isUniformPair_of_isGood {η ε : ℝ} (hη : η ≤ ε * (1 - 2 * ε))
    {P : Finpartition A} (hP : ∀ X ∈ P.parts, G.IsGood η X) :
    (∀ X ∈ P.parts, G.IsExcellent ε X) ∧
      ∀ X ∈ P.parts, ∀ Y ∈ P.parts, G.IsUniformPair ε X Y := by
  have hexc (X) (hX : X ∈ P.parts) : G.IsExcellent ε X :=
    have : Nonempty V := (P.nonempty_of_mem_parts hX).to_type
    (hP X hX).isExcellent hη
  exact ⟨hexc, fun X hX Y hY => (hexc X hX).isUniformPair (hexc Y hY).isGood⟩

/-- If the parts of a partition are `u`-excellent and pairwise `u`-uniform, with
`u ≤ ε (1 - 2 ε)` and `u ≤ ε² / 2`, then they are `ε`-excellent and pairwise `ε`-regular, with
densities near `0` or `1`. -/
private theorem isExcellent_and_isUniform_of_isUniformPair {u ε : ℝ} (hε : 0 < ε)
    (hu : u ≤ ε * (1 - 2 * ε)) (hu' : u ≤ ε ^ 2 / 2) {P : Finpartition A}
    (hP : ∀ X ∈ P.parts, G.IsExcellent u X)
    (hPP : ∀ X ∈ P.parts, ∀ Y ∈ P.parts, G.IsUniformPair u X Y) :
    (∀ X ∈ P.parts, G.IsExcellent ε X) ∧
      ∀ X ∈ P.parts, ∀ Y ∈ P.parts, G.IsUniform ε X Y ∧
        ∀ X' ⊆ X, ∀ Y' ⊆ Y, (#X : ℝ) * ε ≤ #X' → (#Y : ℝ) * ε ≤ #Y' →
          (G.edgeDensity X' Y' : ℝ) < ε ∨ 1 - ε < G.edgeDensity X' Y' :=
  ⟨(isExcellent_and_isUniformPair_of_isGood hu fun X hX => (hP X hX).isGood).1,
    fun X hX Y hY => ⟨(hPP X hX Y hY).isUniform hε hu', fun _ hX' _ hY' =>
      (hPP X hX Y hY).edgeDensity_lt_or_one_sub_lt_edgeDensity hε hu' hX' hY'⟩⟩

end Parts

/-- **The stable regularity lemma, with a bound on the number of parts** (Malliaris–Shelah,
Theorem 5.18). For all `k`, `t` and `0 < ε ≤ 1/4`, in every graph without the `k`-order property,
every sufficiently large set of vertices containing the leaves of no special tree of height `t` has
an equipartition into fewer than `2 (8 / ε) ^ t` parts, each `ε`-excellent, and every pair of parts
is `ε`-uniform. By `SimpleGraph.not_hasSpecialTree_of_not_hasOrderProperty`, the height
`t = 2 ^ k - 1` always qualifies. -/
theorem exists_isEquipartition_isExcellent_card_lt (k t : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) :
    ∃ N : ℕ, ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ G.HasOrderProperty k → ∀ A : Finset V, ¬ G.HasSpecialTreeIn (A : Set V) t → N ≤ #A →
        ∃ P : Finpartition A, P.IsEquipartition ∧ (#P.parts : ℝ) < 2 * (8 / ε) ^ t ∧
          (∀ X ∈ P.parts, G.IsExcellent ε X) ∧
            ∀ X ∈ P.parts, ∀ Y ∈ P.parts, G.IsUniformPair ε X Y := by
  obtain ⟨N, hN⟩ := exists_isEquipartition_isGood_card_lt.{u} k t (half_pos hε) (by linarith)
  refine ⟨N, fun G _ hG A hT hA => ?_⟩
  obtain ⟨P, hP, hcard, hgood⟩ := hN G hG A hT hA
  refine ⟨P, hP, ?_, isExcellent_and_isUniformPair_of_isGood (by nlinarith) hgood⟩
  rwa [div_div_eq_mul_div, show (4 : ℝ) * 2 = 8 by norm_num] at hcard

/-- **The stable regularity lemma** (Malliaris–Shelah, Theorem 5.18). For every `k` and
`0 < ε < 1/2` there is `M` such that, in every graph without the `k`-order property, every finite
set of vertices has an equipartition into at most `M` parts, each `ε`-excellent, and every pair of
parts is `ε`-uniform. -/
theorem exists_isEquipartition_isExcellent (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ M : ℕ, ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ G.HasOrderProperty k → ∀ A : Finset V,
        ∃ P : Finpartition A, P.IsEquipartition ∧ #P.parts ≤ M ∧
          (∀ X ∈ P.parts, G.IsExcellent ε X) ∧
            ∀ X ∈ P.parts, ∀ Y ∈ P.parts, G.IsUniformPair ε X Y := by
  have hη : 0 < ε * (1 - 2 * ε) := mul_pos hε (by linarith)
  obtain ⟨N, hN⟩ := exists_isEquipartition_isGood_card_lt.{u} k (2 ^ k - 1) hη (by nlinarith)
  refine ⟨max ⌈2 * (4 / (ε * (1 - 2 * ε))) ^ (2 ^ k - 1)⌉₊ N, fun G _ hG A => ?_⟩
  rcases le_total N #A with hA | hA
  · obtain ⟨P, hP, hcard, hgood⟩ := hN G hG A (mt HasSpecialTreeIn.hasSpecialTree
      (not_hasSpecialTree_of_not_hasOrderProperty hG le_rfl)) hA
    exact ⟨P, hP, le_max_of_le_left (by exact_mod_cast hcard.le.trans (Nat.le_ceil _)),
      isExcellent_and_isUniformPair_of_isGood le_rfl hgood⟩
  · refine ⟨⊥, Finpartition.bot_isEquipartition A,
      (Finpartition.card_bot A).trans_le (le_max_of_le_right hA),
      isExcellent_and_isUniformPair_of_isGood le_rfl fun X hX => ?_⟩
    obtain ⟨a, -, rfl⟩ := Finpartition.mem_bot_iff.1 hX
    exact isGood_singleton hη a

/-! ### The regular form -/

/-- **The regular form of the stable regularity lemma, with a bound on the number of parts**
(Malliaris–Shelah, Conclusion 5.19). For all `k`, `t` and `0 < ε ≤ 2/5`, in every graph without the
`k`-order property, every sufficiently large set of vertices containing the leaves of no special
tree of height `t` has an equipartition into fewer than `2 (4 / ε) ^ (2 t)` parts, each
`ε`-excellent, such that every pair of parts, equal or not, is `ε`-uniform in the sense of
Szemerédi's regularity lemma, and subsets of the two parts of relative sizes at least `ε` have edge
density less than `ε` or greater than `1 - ε`. -/
theorem exists_isEquipartition_isUniform_card_lt (k t : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 2 / 5) :
    ∃ N : ℕ, ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ G.HasOrderProperty k → ∀ A : Finset V, ¬ G.HasSpecialTreeIn (A : Set V) t → N ≤ #A →
        ∃ P : Finpartition A, P.IsEquipartition ∧ (#P.parts : ℝ) < 2 * (4 / ε) ^ (2 * t) ∧
          (∀ X ∈ P.parts, G.IsExcellent ε X) ∧
            ∀ X ∈ P.parts, ∀ Y ∈ P.parts, G.IsUniform ε X Y ∧
              ∀ X' ⊆ X, ∀ Y' ⊆ Y, (#X : ℝ) * ε ≤ #X' → (#Y : ℝ) * ε ≤ #Y' →
                (G.edgeDensity X' Y' : ℝ) < ε ∨ 1 - ε < G.edgeDensity X' Y' := by
  obtain ⟨N, hN⟩ := exists_isEquipartition_isExcellent_card_lt.{u} k t
    (by positivity : 0 < ε ^ 2 / 2) (by nlinarith)
  refine ⟨N, fun G _ hG A hT hA => ?_⟩
  obtain ⟨P, hP, hcard, hexc, hunif⟩ := hN G hG A hT hA
  refine ⟨P, hP, ?_, isExcellent_and_isUniform_of_isUniformPair hε (by nlinarith) le_rfl hexc hunif⟩
  rwa [pow_mul, show (4 / ε) ^ 2 = 8 / (ε ^ 2 / 2) by field_simp; norm_num]

/-- **The regular form of the stable regularity lemma** (Malliaris–Shelah, Conclusion 5.19). For
every `k` and `0 < ε < 1/2` there is `M` such that, in every graph without the `k`-order property,
every finite set of vertices has an equipartition into at most `M` parts, each `ε`-excellent, such
that every pair of parts, equal or not, is `ε`-uniform in the sense of Szemerédi's regularity lemma,
and subsets of the two parts of relative sizes at least `ε` have edge density less than `ε` or
greater than `1 - ε`. -/
theorem exists_isEquipartition_isUniform (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    ∃ M : ℕ, ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ G.HasOrderProperty k → ∀ A : Finset V,
        ∃ P : Finpartition A, P.IsEquipartition ∧ #P.parts ≤ M ∧
          (∀ X ∈ P.parts, G.IsExcellent ε X) ∧
            ∀ X ∈ P.parts, ∀ Y ∈ P.parts, G.IsUniform ε X Y ∧
              ∀ X' ⊆ X, ∀ Y' ⊆ Y, (#X : ℝ) * ε ≤ #X' → (#Y : ℝ) * ε ≤ #Y' →
                (G.edgeDensity X' Y' : ℝ) < ε ∨ 1 - ε < G.edgeDensity X' Y' := by
  obtain ⟨M, hM⟩ := exists_isEquipartition_isExcellent.{u} k
    (lt_min (by positivity) (mul_pos hε (by linarith)) : 0 < min (ε ^ 2 / 2) (ε * (1 - 2 * ε)))
    ((min_le_left _ _).trans_lt (by nlinarith))
  refine ⟨M, fun G _ hG A => ?_⟩
  obtain ⟨P, hP, hcard, hexc, hunif⟩ := hM G hG A
  exact ⟨P, hP, hcard, isExcellent_and_isUniform_of_isUniformPair hε (min_le_right _ _)
    (min_le_left _ _) hexc hunif⟩

end SimpleGraph
