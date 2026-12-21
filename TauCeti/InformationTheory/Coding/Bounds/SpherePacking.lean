/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hamming.Ball
import TauCeti.InformationTheory.Coding.Bounds.GilbertVarshamov
import TauCeti.InformationTheory.Hamming

/-!
# The sphere-packing bound and perfect codes

For an alphabet of `q` letters and words of length `n`, the Hamming ball of radius `t` about a
word has `V_q(n, t) = ∑_{i ≤ t} (n choose i) (q - 1)^i` words (`Nat.hammingBallVolume`,
`TauCeti.card_hammingBall`). A code whose distinct words are at Hamming distance more than
`2 t` has pairwise disjoint balls of radius `t`
(`TauCeti.pairwiseDisjoint_hammingBall_of_two_mul_lt`), and counting their union among all `q^n`
words gives the sphere-packing bound
`|C| · V_q(n, t) ≤ q^n`. Its equality case is exactly perfection: every word lies within
distance `t` of a unique codeword.

A perfect code of radius `t` has distinct words at distance more than `2 t`, since two words at
distance at most `2 t` have a common word within distance `t` of both
(`TauCeti.exists_hammingDist_le_of_le_two_mul`).

## Main definitions

* `TauCeti.IsPerfect`: a set of words is a perfect code of radius `t` when every word lies
  within Hamming distance `t` of exactly one codeword.

## Main results

* `TauCeti.card_mul_hammingBallVolume_le`: **the sphere-packing bound.** A code whose distinct
  words are at distance more than `2 t` has at most `q^n / V_q(n, t)` words.
* `TauCeti.card_mul_hammingBallVolume_eq_iff`: equality holds in the sphere-packing bound
  exactly for perfect codes.
* `TauCeti.isPerfect_iff_forall_exists_and_two_mul_lt`: a code is perfect exactly when it
  covers every word within distance `t` and has separation more than `2 t`.
* `TauCeti.IsPerfect.exists_mem_hammingDist_le`: a perfect code covers every word.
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

/-- A perfect code of radius `t` covers every word within distance `t`. -/
theorem IsPerfect.exists_mem_hammingDist_le {C : Set (ι → α)} {t : ℕ} (hC : IsPerfect C t)
    (y : ι → α) : ∃ c ∈ C, hammingDist y c ≤ t := by
  obtain ⟨c, hc, -⟩ := hC y
  exact ⟨c, hc.1, hc.2⟩

/-- A code with separation more than `2 * t` has at most one codeword within distance `t` of
any word. -/
private theorem eq_of_hammingDist_le_of_hammingDist_le {C : Set (ι → α)} {t : ℕ}
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y)
    {x y z : ι → α} (hx : x ∈ C) (hy : y ∈ C)
    (hzx : hammingDist z x ≤ t) (hzy : hammingDist z y ≤ t) : x = y := by
  by_contra hxy
  have hle : hammingDist x y ≤ 2 * t := by
    calc hammingDist x y ≤ hammingDist x z + hammingDist z y := hammingDist_triangle x z y
      _ ≤ t + t := add_le_add ((hammingDist_comm x z).le.trans hzx) hzy
      _ = 2 * t := by omega
  exact (not_lt_of_ge hle) (hC x hx y hy hxy)

/-- A perfect code of radius `t` has distinct words at Hamming distance more than `2 * t`. -/
theorem IsPerfect.two_mul_lt_hammingDist {C : Set (ι → α)} {t : ℕ}
    (hC : IsPerfect C t) {x y : ι → α} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    2 * t < hammingDist x y := by
  by_contra hnot
  obtain ⟨z, hzx, hzy⟩ := exists_hammingDist_le_of_le_two_mul (t := t) (le_of_not_gt hnot)
  obtain ⟨c, -, huniq⟩ := hC z
  have hxc : x = c := huniq x ⟨hx, by simpa [hammingDist_comm] using hzx⟩
  have hyc : y = c := huniq y ⟨hy, by simpa [hammingDist_comm] using hzy⟩
  exact hxy (hxc.trans hyc.symm)

/-- A set `C` of words is a perfect code of radius `t` exactly when every word lies within
distance `t` of some codeword and distinct codewords are at distance more than `2 * t`. -/
theorem isPerfect_iff_forall_exists_and_two_mul_lt {C : Set (ι → α)} {t : ℕ} :
    IsPerfect C t ↔
      (∀ y : ι → α, ∃ c ∈ C, hammingDist y c ≤ t) ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y := by
  constructor
  · intro h
    exact ⟨fun y => h.exists_mem_hammingDist_le y,
      fun x hx y hy hxy => h.two_mul_lt_hammingDist hx hy hxy⟩
  · rintro ⟨hcover, hsep⟩ y
    obtain ⟨c, hc, hyc⟩ := hcover y
    refine ⟨c, ⟨hc, hyc⟩, fun c' hc' => ?_⟩
    exact eq_of_hammingDist_le_of_hammingDist_le hsep hc'.1 hc hc'.2 hyc

end Words

section Bound

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- A code with separation more than `2 * t` has as many union points as the sum of its ball
volumes. -/
private theorem card_biUnion_hammingBall [DecidableEq ι] (C : Finset (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    #(C.biUnion fun x => {y : ι → α | hammingDist x y ≤ t}) =
      #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t := by
  classical
  have hdisj : (C : Set (ι → α)).PairwiseDisjoint
      fun x => ({y : ι → α | hammingDist x y ≤ t} : Finset (ι → α)) := by
    intro x hx y hy hxy
    have hset := pairwiseDisjoint_hammingBall_of_two_mul_lt (C := (C : Set (ι → α)))
      (t := t) hC hx hy hxy
    refine Finset.disjoint_left.mpr fun z hzx hzy => ?_
    exact Set.disjoint_left.mp hset (by simpa using hzx) (by simpa using hzy)
  rw [card_biUnion hdisj]
  simp [TauCeti.card_hammingBall, Nat.mul_comm]

/-- **The sphere-packing bound.** A code of length `n` over an alphabet of `q` letters whose
distinct words are at Hamming distance more than `2 t` has `|C| · V_q(n, t) ≤ q^n`. -/
theorem card_mul_hammingBallVolume_le (C : Finset (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t ≤
      Fintype.card α ^ Fintype.card ι := by
  classical
  calc #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t
      = #(C.biUnion fun x => {y : ι → α | hammingDist x y ≤ t}) :=
        (card_biUnion_hammingBall C t hC).symm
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
  constructor
  · intro heq
    have hcard := card_biUnion_hammingBall C t hC
    have huniv : #(univ : Finset (ι → α)) = Fintype.card α ^ Fintype.card ι := by
      rw [card_univ, Fintype.card_fun]
    have hcov : C.biUnion (fun x => {y : ι → α | hammingDist x y ≤ t}) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [huniv, ← heq, ← hcard])
    refine (isPerfect_iff_forall_exists_and_two_mul_lt).mpr ⟨fun y => ?_, hC⟩
    have hy : y ∈ C.biUnion (fun x => {y : ι → α | hammingDist x y ≤ t}) := by
      rw [hcov]; exact mem_univ y
    obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp hy
    exact ⟨x, hx, by simpa [hammingDist_comm] using hxy⟩
  · intro hperf
    have hcov : ∀ y : ι → α, ∃ x ∈ C, hammingDist y x ≤ t :=
      fun y => hperf.exists_mem_hammingDist_le y
    exact le_antisymm (card_mul_hammingBallVolume_le C t hC)
      (Finset.card_pow_card_le_card_mul_hammingBallVolume C t hcov)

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
