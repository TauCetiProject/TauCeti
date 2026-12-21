/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hamming.Ball

/-!
# The sphere-packing bound and perfect codes

For an alphabet of `q` letters and words of length `n`, the Hamming ball of radius `t` about a
word has `V_q(n, t) = ∑_{i ≤ t} (n choose i) (q - 1)^i` words (`Nat.hammingBallVolume`,
`TauCeti.card_hammingBall`). A code whose distinct words are at Hamming distance more than
`2 t` has pairwise disjoint balls of radius `t`: a word within distance `t` of two codewords
would put the codewords at distance at most `2 t` by the triangle inequality. Counting the
union of these balls among all `q^n` words gives the sphere-packing bound
`|C| · V_q(n, t) ≤ q^n`, and its equality case is exactly perfection: every word lies within
distance `t` of a unique codeword.

A perfect code of radius `t` has distinct words at distance more than `2 t`, since two words at
distance at most `2 t` share a word within distance `t` of both.

## Main definitions

* `TauCeti.IsPerfect`: a set of words is a perfect code of radius `t` when every word lies
  within Hamming distance `t` of exactly one codeword.

## Main results

* `TauCeti.card_mul_hammingBallVolume_le`: **the sphere-packing bound.** A code whose distinct
  words are at distance more than `2 t` has at most `q^n / V_q(n, t)` words.
* `TauCeti.card_mul_hammingBallVolume_eq_iff`: equality holds in the sphere-packing bound
  exactly for perfect codes.
* `TauCeti.exists_hammingDist_le_of_le_two_mul`: two words at distance at most `2 t` have a
  common word within distance `t` of both.
* `TauCeti.IsPerfect.two_mul_lt_hammingDist`: distinct words of a perfect code of radius `t`
  are at distance more than `2 t`.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Theorem 1.7.2, p. 21, and
  Definition 1.7.3, p. 22.
-/

public section

open Finset

namespace TauCeti

section Words

variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- A set `C` of words is a **perfect code** of radius `t` when every word of length `n` lies
within Hamming distance `t` of exactly one word of `C`. -/
def IsPerfect (C : Set (ι → α)) (t : ℕ) : Prop :=
  ∀ y : ι → α, ∃! c, c ∈ C ∧ hammingDist y c ≤ t

/-- Unfolds `IsPerfect`: every word lies within Hamming distance `t` of exactly one codeword. -/
theorem isPerfect_iff {C : Set (ι → α)} {t : ℕ} :
    IsPerfect C t ↔ ∀ y : ι → α, ∃! c, c ∈ C ∧ hammingDist y c ≤ t :=
  Iff.rfl

/-- Balls of radius `t` about the words of a code with separation more than `2 t` are pairwise
disjoint. -/
private theorem pairwiseDisjoint_hammingBallSet (C : Finset (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    (C : Set (ι → α)).PairwiseDisjoint fun x => {y : ι → α | hammingDist x y ≤ t} := by
  intro x hx y hy hxy
  refine Set.disjoint_left.mpr fun z hzx hzy => hxy ?_
  by_contra hne
  have hxz : hammingDist x y ≤ 2 * t := by
    calc hammingDist x y ≤ hammingDist x z + hammingDist z y := hammingDist_triangle x z y
      _ ≤ t + t := add_le_add hzx (by rwa [hammingDist_comm])
      _ = 2 * t := by omega
  exact absurd (hC x hx y hy hne) (not_lt.mpr hxz)

/-- Under the separation hypothesis, every word lies within distance `t` of some codeword if and
only if the code is perfect of radius `t`. -/
private theorem forall_exists_hammingDist_le_iff (C : Finset (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    (∀ y : ι → α, ∃ x ∈ C, hammingDist y x ≤ t) ↔ IsPerfect (C : Set (ι → α)) t := by
  constructor
  · intro h y
    obtain ⟨x, hx, hxy⟩ := h y
    refine ⟨x, ⟨hx, hxy⟩, ?_⟩
    intro z hz
    by_contra hne
    have hxz : hammingDist x z ≤ 2 * t := by
      calc hammingDist x z ≤ hammingDist x y + hammingDist y z := hammingDist_triangle x y z
        _ ≤ t + t := add_le_add ((hammingDist_comm x y).le.trans hxy) hz.2
        _ = 2 * t := by omega
    exact absurd (hC x hx z hz.1 (Ne.symm hne)) (not_lt.mpr hxz)
  · intro h y
    obtain ⟨x, hx, -⟩ := h y
    exact ⟨x, hx.1, hx.2⟩

/-- Two words at Hamming distance at most `2 t` have a common word within distance `t` of
both. -/
theorem exists_hammingDist_le_of_le_two_mul {x y : ι → α} {t : ℕ}
    (h : hammingDist x y ≤ 2 * t) :
    ∃ z : ι → α, hammingDist x z ≤ t ∧ hammingDist y z ≤ t := by
  classical
  by_cases hxt : hammingDist x y ≤ t
  · exact ⟨x, by simp, by simpa [hammingDist_comm] using hxt⟩
  let D : Finset ι := {i | x i ≠ y i}
  have hD : #D = hammingDist x y := rfl
  obtain ⟨S, hSD, hS⟩ :=
    Finset.exists_subset_card_eq (s := D) (n := hammingDist x y - t) (by omega)
  refine ⟨fun i ↦ if i ∈ S then y i else x i, ?_, ?_⟩
  · have hxz : ({i | x i ≠ (if i ∈ S then y i else x i)} : Finset ι) = S := by
      ext i
      by_cases hi : i ∈ S
      · have hxD : i ∈ D := hSD hi
        rw [mem_filter] at hxD
        simp [hi, hxD.2]
      · simp [hi]
    have hxz_card : hammingDist x (fun i ↦ if i ∈ S then y i else x i) = #S := by
      rw [hammingDist, hxz]
    rw [hxz_card, hS]
    omega
  · have hyz : ({i | y i ≠ (if i ∈ S then y i else x i)} : Finset ι) = D \ S := by
      ext i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, D, ne_comm]
    have hyz_card : hammingDist y (fun i ↦ if i ∈ S then y i else x i) = #(D \ S) := by
      rw [hammingDist, hyz]
    rw [hyz_card, card_sdiff_of_subset hSD, hS, hD]
    omega

/-- A perfect code of radius `t` has distinct words at Hamming distance more than `2 t`. -/
theorem IsPerfect.two_mul_lt_hammingDist {C : Set (ι → α)} {t : ℕ}
    (hC : IsPerfect C t) {x y : ι → α} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    2 * t < hammingDist x y := by
  by_contra hnot
  obtain ⟨z, hzx, hzy⟩ := exists_hammingDist_le_of_le_two_mul (t := t) (le_of_not_gt hnot)
  obtain ⟨c, -, huniq⟩ := hC z
  have hxc : x = c := huniq x ⟨hx, by rwa [hammingDist_comm]⟩
  have hyc : y = c := huniq y ⟨hy, by rwa [hammingDist_comm]⟩
  exact hxy (hxc.trans hyc.symm)

end Words

section Bound

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- **The sphere-packing bound.** A code of length `n` over an alphabet of `q` letters whose
distinct words are at Hamming distance more than `2 t` has `|C| · V_q(n, t) ≤ q^n`. -/
theorem card_mul_hammingBallVolume_le (C : Finset (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t ≤
      Fintype.card α ^ Fintype.card ι := by
  classical
  let ball : (ι → α) → Finset (ι → α) := fun x => {y | hammingDist x y ≤ t}
  have hball (x : ι → α) : #(ball x) =
      (Fintype.card α).hammingBallVolume (Fintype.card ι) t :=
    TauCeti.card_hammingBall x t
  have hdisj : (C : Set (ι → α)).PairwiseDisjoint ball := by
    intro x hx y hy hxy
    refine Finset.disjoint_left.mpr fun z hzx hzy => ?_
    exact Set.disjoint_left.mp (pairwiseDisjoint_hammingBallSet C t hC hx hy hxy)
      (by simpa [ball] using hzx) (by simpa [ball] using hzy)
  calc #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t
      = ∑ x ∈ C, #(ball x) := by simp [hball, Nat.mul_comm]
    _ = #(C.biUnion ball) := (card_biUnion hdisj).symm
    _ ≤ #(univ : Finset (ι → α)) := card_le_card (subset_univ _)
    _ = Fintype.card α ^ Fintype.card ι := by rw [card_univ, Fintype.card_fun]

/-- **Equality in the sphere-packing bound.** For a code whose distinct words are at distance
more than `2 t`, the bound `|C| · V_q(n, t) ≤ q^n` is an equality exactly when `C` is a perfect
code of radius `t`. -/
theorem card_mul_hammingBallVolume_eq_iff (C : Finset (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t =
        Fintype.card α ^ Fintype.card ι ↔
      IsPerfect (C : Set (ι → α)) t := by
  classical
  let ball : (ι → α) → Finset (ι → α) := fun x => {y | hammingDist x y ≤ t}
  have hball (x : ι → α) : #(ball x) =
      (Fintype.card α).hammingBallVolume (Fintype.card ι) t :=
    TauCeti.card_hammingBall x t
  have hdisj : (C : Set (ι → α)).PairwiseDisjoint ball := by
    intro x hx y hy hxy
    refine Finset.disjoint_left.mpr fun z hzx hzy => ?_
    exact Set.disjoint_left.mp (pairwiseDisjoint_hammingBallSet C t hC hx hy hxy)
      (by simpa [ball] using hzx) (by simpa [ball] using hzy)
  have hcard : #(C.biUnion ball) =
      #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t := by
    rw [card_biUnion hdisj]
    simp [hball, Nat.mul_comm]
  have huniv : #(univ : Finset (ι → α)) = Fintype.card α ^ Fintype.card ι := by
    rw [card_univ, Fintype.card_fun]
  have hiff := forall_exists_hammingDist_le_iff C t hC
  constructor
  · intro heq
    refine hiff.mp fun y => ?_
    have hcov : C.biUnion ball = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [huniv, ← heq, ← hcard])
    have hy : y ∈ C.biUnion ball := by rw [hcov]; exact mem_univ y
    obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hy
    exact ⟨x, hx, by simpa [ball, hammingDist_comm] using hxy⟩
  · intro hperf
    have hcover := hiff.mpr hperf
    have hcov : C.biUnion ball = univ := by
      ext y
      simp only [mem_biUnion, mem_univ, iff_true]
      obtain ⟨x, hx, hxy⟩ := hcover y
      exact ⟨x, hx, by simpa [ball, hammingDist_comm] using hxy⟩
    rw [← hcard, hcov, huniv]

end Bound

/-! ### Checks -/

/-- The whole word space is perfect of radius `0`. -/
example (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α] :
    IsPerfect (Set.univ : Set (ι → α)) 0 := by
  intro y
  refine ⟨y, ⟨Set.mem_univ y, by simp⟩, ?_⟩
  intro c hc
  simpa [hammingDist_eq_zero, eq_comm] using hc.2

/-- With an empty alphabet and positive length there are no words, so the empty code is perfect
of every radius. -/
example {ι α : Type*} [Fintype ι] [DecidableEq α] [IsEmpty (ι → α)] (t : ℕ) :
    IsPerfect (∅ : Set (ι → α)) t := by
  intro y
  exact isEmptyElim y

end TauCeti
