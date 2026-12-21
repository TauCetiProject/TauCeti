/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hamming.Ball
public import TauCeti.InformationTheory.Hamming.Perfect
import TauCeti.InformationTheory.Coding.Bounds.GilbertVarshamov

/-!
# The sphere-packing bound

For an alphabet of `q` letters and words of length `n`, the Hamming ball of radius `t` about a
word has `V_q(n, t) = ∑_{i ≤ t} (n choose i) (q - 1)^i` words (`Nat.hammingBallVolume`,
`TauCeti.card_hammingBall`). A code whose distinct words are at Hamming distance more than
`2 t` has pairwise disjoint balls of radius `t`
(`TauCeti.pairwiseDisjoint_hammingBall_of_two_mul_lt`), and counting their union among all `q^n`
words gives the sphere-packing bound `|C| · V_q(n, t) ≤ q^n`. Its equality case is exactly
perfection: every word lies within distance `t` of a unique codeword (`TauCeti.IsPerfect`,
defined in `TauCeti.InformationTheory.Hamming.Perfect`).

## Main results

* `TauCeti.card_mul_hammingBallVolume_le`: **the sphere-packing bound.** A code whose distinct
  words are at distance more than `2 t` has at most `q^n / V_q(n, t)` words.
* `TauCeti.card_mul_hammingBallVolume_eq_iff`: equality holds in the sphere-packing bound
  exactly for perfect codes.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Theorem 1.7.2, p. 21, and
  Definition 1.7.3, p. 22.
-/

public section

open Finset

namespace TauCeti

section Bound

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- **The sphere-packing bound.** A code of length `n` over an alphabet of `q` letters whose
distinct words are at Hamming distance more than `2 t` has `|C| · V_q(n, t) ≤ q^n`. -/
theorem card_mul_hammingBallVolume_le (C : Finset (ι → α)) (t : ℕ)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t < hammingDist x y) :
    #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t ≤
      Fintype.card α ^ Fintype.card ι := by
  classical
  calc #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) t
      = #(C.biUnion fun x => {y : ι → α | hammingDist x y ≤ t}) :=
        (card_biUnion_hammingBall_of_two_mul_lt C t hC).symm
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
    have hcard := card_biUnion_hammingBall_of_two_mul_lt C t hC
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

end TauCeti
