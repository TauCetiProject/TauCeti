/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hamming
import TauCeti.InformationTheory.Hamming.Ball

/-!
# Perfect codes in Hamming space

A set `C` of words over an alphabet `α` is a perfect code of radius `t` when every word lies
within Hamming distance `t` of exactly one word of `C`. Distinct words of a perfect code of
radius `t` are at distance more than `2 * t`, since two words at distance at most `2 * t` have a
common word within distance `t` of both (`TauCeti.exists_hammingDist_le_of_le_two_mul`).
Conversely, covering every word within distance `t` together with separation more than `2 * t`
characterizes perfect codes.

## Main definitions

* `TauCeti.IsPerfect`: a set of words is a perfect code of radius `t` when every word lies
  within Hamming distance `t` of exactly one codeword.

## Main results

* `TauCeti.isPerfect_iff_forall_exists_and_two_mul_lt`: a code is perfect exactly when it
  covers every word within distance `t` and has separation more than `2 * t`.
* `TauCeti.IsPerfect.exists_mem_hammingDist_le`: a perfect code covers every word.
* `TauCeti.IsPerfect.two_mul_lt_hammingDist`: distinct words of a perfect code of radius `t`
  are at distance more than `2 * t`.
* `TauCeti.IsPerfect.eq_of_hammingDist_le`: at most one codeword lies within distance `t` of
  any word.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Definition 1.7.3, p. 22.
-/

public section

open Finset

namespace TauCeti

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

/-- A perfect code of radius `t` has at most one codeword within distance `t` of any word. -/
theorem IsPerfect.eq_of_hammingDist_le {C : Set (ι → α)} {t : ℕ}
    (hC : IsPerfect C t) {x y z : ι → α} (hx : x ∈ C) (hy : y ∈ C)
    (hzx : hammingDist z x ≤ t) (hzy : hammingDist z y ≤ t) : x = y :=
  eq_of_hammingDist_le_of_two_mul_lt (C := C) (t := t)
    (fun _ hx _ hy hxy => hC.two_mul_lt_hammingDist hx hy hxy) hx hy hzx hzy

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
    exact eq_of_hammingDist_le_of_two_mul_lt hsep hc'.1 hc hc'.2 hyc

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
