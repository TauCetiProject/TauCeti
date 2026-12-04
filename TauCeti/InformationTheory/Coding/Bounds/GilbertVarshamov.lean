/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hamming.Ball
import TauCeti.InformationTheory.Hamming

/-!
# The Gilbert–Varshamov bound

Consider codes of words of length `n` over an alphabet of `q` letters, and write `V_q(n, r)` for
the volume of a Hamming ball of radius `r` (`Nat.hammingBallVolume`). For every `r` there is a code
whose distinct words are at Hamming distance more than `r` and which has at least `q^n / V_q(n, r)`
words. A code that is maximal among those with this separation covers with radius `r`: every word
is within distance `r` of one of its words, since otherwise the word could be added. The balls of
radius `r` about its words then cover all `q^n` words, so `q^n ≤ |C| · V_q(n, r)`; this counting
step is the sphere-covering bound.

## Main results

* `Finset.card_pow_card_le_card_mul_hammingBallVolume`: the sphere-covering bound. If every word
  is within distance `r` of a word of a code `C`, then `q^n ≤ |C| · V_q(n, r)`.
* `TauCeti.exists_card_mul_hammingBallVolume_ge`: the Gilbert–Varshamov bound. For every `r` there
  is a code `C` whose distinct words are at distance more than `r` and with
  `q^n ≤ |C| · V_q(n, r)`.

The binary bound for lengths `m ≥ 8` and radius `⌊m / 8⌋` used in nonparametric estimation is
`TauCeti.exists_finset_varshamovGilbert`, in `TauCeti.InformationTheory.Hamming.VarshamovGilbert`.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Lemma 4.2.2 and §4.2.1.
-/

public section

open Finset

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

namespace Finset

/-- **The sphere-covering bound.** If every word of length `n` over an alphabet of `q` letters is
within Hamming distance `r` of a word of `C`, then `q^n ≤ |C| · V_q(n, r)`. -/
theorem card_pow_card_le_card_mul_hammingBallVolume (C : Finset (ι → α)) (r : ℕ)
    (hC : ∀ y, ∃ x ∈ C, hammingDist y x ≤ r) :
    Fintype.card α ^ Fintype.card ι ≤
      #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) r := by
  classical
  calc Fintype.card α ^ Fintype.card ι = #(univ : Finset (ι → α)) := by
        rw [card_univ, Fintype.card_fun]
    _ ≤ #(C.biUnion fun x ↦ {y | hammingDist x y ≤ r}) := card_le_card fun y _ ↦ by
        obtain ⟨x, hx, hxy⟩ := hC y
        exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ y, (hammingDist_comm x y).trans_le hxy⟩⟩
    _ ≤ #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) r :=
        card_biUnion_le_card_mul _ _ _ fun x _ ↦ (TauCeti.card_hammingBall x r).le

end Finset

namespace TauCeti

/-- **The Gilbert–Varshamov bound.** For every radius `r` there is a code of words of length `n`
over an alphabet of `q` letters whose distinct words are at Hamming distance more than `r` and
which has `q^n ≤ |C| · V_q(n, r)`. -/
theorem exists_card_mul_hammingBallVolume_ge (r : ℕ) :
    ∃ C : Finset (ι → α),
      Fintype.card α ^ Fintype.card ι ≤
          #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) r ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → r < hammingDist x y := by
  cases isEmpty_or_nonempty (ι → α) with
  | inl _ => exact ⟨∅, card_pow_card_le_card_mul_hammingBallVolume ∅ r isEmptyElim, by simp⟩
  | inr h =>
    obtain ⟨C, -, hsep, hcover⟩ := exists_finset_pairwise_lt_hammingDist_forall_exists r h.some
    exact ⟨C, card_pow_card_le_card_mul_hammingBallVolume C r hcover,
      fun x hx y hy hxy ↦ hsep (mem_coe.2 hx) (mem_coe.2 hy) hxy⟩

/-! ### Checks -/

/-- `V_2(7, 2) = 29` and `4 · 29 < 2^7`, so there is a binary code of length `7` with at least
`5` words at pairwise distance at least `3`. -/
example : ∃ C : Finset (Fin 7 → Bool), 5 ≤ #C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 < hammingDist x y := by
  obtain ⟨C, hC, hsep⟩ := exists_card_mul_hammingBallVolume_ge (ι := Fin 7) (α := Bool) 2
  have hV : Nat.hammingBallVolume 2 7 2 = 29 := by rw [Nat.hammingBallVolume_def]; decide
  rw [Fintype.card_bool, Fintype.card_fin, hV] at hC
  exact ⟨C, by omega, hsep⟩

end TauCeti
