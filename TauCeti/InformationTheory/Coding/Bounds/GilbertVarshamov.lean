/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Hamming.Ball
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import TauCeti.InformationTheory.Hamming

/-!
# The Gilbert–Varshamov bounds

Codes with a prescribed separation exist as long as the Hamming balls of the separation radius
cannot yet cover the whole word space. Write `V_q(n, r)` for `Nat.hammingBallVolume q n r`, the
number of words within distance `r` of a fixed word of length `n` over `q` letters.

* For every radius `r` some code `C` has its distinct words at distance more than `r` and
  `q^n ≤ |C| · V_q(n, r)`: a maximal such code leaves no word outside the balls of radius `r`
  about its words, and these balls have `V_q(n, r)` words each.
* Over a finite field with `q` elements, if `(q^k - 1) · V_q(n, r) < q^n`, some linear code of
  dimension `k` has all its nonzero words of weight more than `r`. For a fixed nonzero message
  `m`, the word `m ᵥ* G` is equidistributed as `G` runs over the `k × n` matrices, so at most
  `(q^k - 1) q^((k - 1) n) V_q(n, r)` matrices send some nonzero message to a word of weight at
  most `r`. That is fewer than all `q^(k n)` matrices, and any other matrix generates a code
  as required.

Both bounds are non-asymptotic: the first holds for every finite alphabet, length and radius,
the second for every finite field.
`TauCeti.exists_finset_varshamovGilbert` is a binary packing with an estimate of the ball, of a
different form.

## Main results

* `TauCeti.exists_card_mul_hammingBallVolume_ge`: **the Gilbert–Varshamov bound**.
* `TauCeti.card_filter_vecMul_mem`: for a nonzero `m : κ → F` and a set `s` of words, exactly
  `q^((|κ| - 1) n) |s|` matrices `G` give `m ᵥ* G ∈ s`.
* `TauCeti.exists_linearCode_finrank_eq`: **the Gilbert–Varshamov bound for linear codes**.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Lemma 4.2.2 and its proof in
  §4.2.1; the proof of Theorem 4.2.1 in §4.2.2.
* E. N. Gilbert, *A comparison of signalling alphabets*, Bell System Technical Journal 31 (1952).
* R. R. Varshamov, *Estimate of the number of signals in error correcting codes*, Doklady
  Akademii Nauk SSSR 117 (1957).
-/

public section

open Finset Matrix

namespace TauCeti

section General

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- **The Gilbert–Varshamov bound.** For every radius `r` some code `C` of words of length `n`
over an alphabet of `q` letters has its distinct words at distance more than `r` and
`q^n ≤ |C| · V_q(n, r)`. -/
theorem exists_card_mul_hammingBallVolume_ge (r : ℕ) :
    ∃ C : Finset (ι → α), (C : Set (ι → α)).Pairwise (fun x y ↦ r < hammingDist x y) ∧
      Fintype.card α ^ Fintype.card ι ≤
        #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) r := by
  classical
  rcases isEmpty_or_nonempty (ι → α) with h | h
  · -- With no word at all, `q^n = 0` and the empty code serves.
    refine ⟨∅, by simp, ?_⟩
    rw [← Fintype.card_fun, Fintype.card_eq_zero]
    exact Nat.zero_le _
  obtain ⟨a⟩ := h
  -- A greedy code: separated, and meeting the ball of radius `r` about every word.
  obtain ⟨C, -, hsep, hcov⟩ := exists_finset_pairwise_lt_hammingDist_forall_exists r a
  refine ⟨C, hsep, ?_⟩
  have hsub : (univ : Finset (ι → α)) ⊆ C.biUnion fun x ↦ {y | hammingDist x y ≤ r} :=
    fun y _ ↦ by
      obtain ⟨x, hx, hxy⟩ := hcov y
      exact mem_biUnion.2 ⟨x, hx, by simpa [hammingDist_comm] using hxy⟩
  calc Fintype.card α ^ Fintype.card ι = #(univ : Finset (ι → α)) := by simp
    _ ≤ ∑ x ∈ C, #{y | hammingDist x y ≤ r} := (card_le_card hsub).trans card_biUnion_le
    _ = #C * (Fintype.card α).hammingBallVolume (Fintype.card ι) r := by
      simp [card_hammingBall]

end General

section Linear

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- For a nonzero `m : κ → F`, the words `m ᵥ* G` with `G` running over the matrices `κ × ι`
are equidistributed: for every set `s` of words, exactly `q^((|κ| - 1) n) |s|` matrices `G` give
`m ᵥ* G ∈ s`, where `F` has `q` elements and `ι` has `n`. -/
theorem card_filter_vecMul_mem {κ : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    [Fintype F] {m : κ → F} (hm : m ≠ 0) (s : Finset (ι → F)) :
    #{G : Matrix κ ι F | m ᵥ* G ∈ s} =
      Fintype.card F ^ ((Fintype.card κ - 1) * Fintype.card ι) * #s := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
  rw [Pi.zero_apply] at hj
  let φ : Matrix κ ι F →+ (ι → F) := AddMonoidHom.mk' (fun G ↦ m ᵥ* G) fun A B ↦ vecMul_add A B m
  -- `φ` is onto: put `(m j)⁻¹ • y` in row `j` and zero elsewhere.
  have hsurj (y : ι → F) : y ∈ Set.range φ := by
    refine ⟨of fun i c ↦ if i = j then (m j)⁻¹ * y c else 0, funext fun c ↦ ?_⟩
    simp [φ, vecMul, dotProduct, mul_ite, mul_inv_cancel_left₀ hj]
  -- So all fibres of `φ` have the size `c` of its kernel.
  set c := #{G : Matrix κ ι F | φ G = 0}
  have hfib (y : ι → F) : #{G : Matrix κ ι F | φ G = y} = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range φ (hsurj y) (hsurj 0)
  have hsum (t : Finset (ι → F)) : #{G : Matrix κ ι F | φ G ∈ t} = #t * c := by
    rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl fun y _ ↦ hfib y, sum_const,
      smul_eq_mul]
  -- Counting all matrices fibrewise gives `q^(|κ| n) = q^n c`.
  have hκ : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.2 ⟨j⟩
  have hc : Fintype.card F ^ Fintype.card ι * c =
      Fintype.card F ^ Fintype.card ι *
        Fintype.card F ^ ((Fintype.card κ - 1) * Fintype.card ι) := by
    have := hsum univ
    simp only [mem_univ, filter_true, card_univ, Fintype.card_congr of.symm,
      Fintype.card_fun] at this
    rw [← this, ← pow_mul, ← pow_add]
    congr 1
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hκ
    rw [ht, Nat.add_sub_cancel]
    ring
  have hc' := Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) hc
  rw [← hc', mul_comm, ← hsum]
  simp [φ]

/-- **The Gilbert–Varshamov bound for linear codes.** Over a finite field with `q` elements, if
`(q^k - 1) · V_q(n, r) < q^n`, then some linear code of length `n` and dimension `k` has all its
nonzero words of weight more than `r`. -/
theorem exists_linearCode_finrank_eq [Finite F] {k r : ℕ}
    (h : (Nat.card F ^ k - 1) * (Nat.card F).hammingBallVolume (Fintype.card ι) r <
      Nat.card F ^ Fintype.card ι) :
    ∃ C : LinearCode F ι, Module.finrank F C = k ∧ ∀ x ∈ C, x ≠ 0 → r < hammingNorm x := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at h
  set q := Fintype.card F
  set V := q.hammingBallVolume (Fintype.card ι) r
  -- The matrices sending some nonzero message to a word of weight at most `r`.
  set ball : Finset (ι → F) := {y | hammingNorm y ≤ r}
  have hball : #ball = V := by simpa using card_hammingBall (0 : ι → F) r
  set bad := (univ.erase (0 : Fin k → F)).biUnion
    fun m ↦ ({G : Matrix (Fin k) ι F | m ᵥ* G ∈ ball} : Finset _)
  have hbad : #bad < #(univ : Finset (Matrix (Fin k) ι F)) := by
    have hle : #bad ≤ (q ^ k - 1) * (q ^ ((k - 1) * Fintype.card ι) * V) := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun m hm ↦ card_filter_vecMul_mem (ne_of_mem_erase hm) ball, hball,
        sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun,
        Fintype.card_fin, smul_eq_mul]
    refine hle.trans_lt ?_
    simp only [card_univ, Fintype.card_congr of.symm, Fintype.card_fun, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    calc (q ^ k - 1) * (q ^ ((k - 1) * Fintype.card ι) * V)
        = (q ^ k - 1) * V * q ^ ((k - 1) * Fintype.card ι) := by ring
      _ < q ^ Fintype.card ι * q ^ ((k - 1) * Fintype.card ι) :=
        Nat.mul_lt_mul_of_pos_right h (pow_pos Fintype.card_pos _)
      _ = (q ^ Fintype.card ι) ^ k := by
        rw [← pow_mul, ← pow_add]
        congr 1
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [Nat.add_sub_cancel]
        ring
  obtain ⟨G, -, hG⟩ := exists_mem_notMem_of_card_lt_card hbad
  -- Every nonzero message is sent to a word of weight more than `r`.
  have hwt {m : Fin k → F} (hm : m ≠ 0) : r < hammingNorm (m ᵥ* G) := by
    by_contra hle
    exact hG (mem_biUnion.2 ⟨m, mem_erase.2 ⟨hm, mem_univ _⟩, by simpa [ball] using hle⟩)
  have hinj : Function.Injective G.vecMulLinear := by
    refine (injective_iff_map_eq_zero _).2 fun m hm ↦ by_contra fun hm0 ↦ ?_
    have := hwt hm0
    rw [← vecMulLinear_apply, hm, hammingNorm_zero] at this
    exact Nat.not_lt_zero _ this
  refine ⟨G.generatedBy, ?_, fun x hx hx0 ↦ ?_⟩
  · rw [generatedBy_def, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  · obtain ⟨m, rfl⟩ := mem_generatedBy_iff.1 hx
    exact hwt fun hm ↦ hx0 (by simp [hm])

end Linear

/-! ### Checks -/

/-- A binary code of length `7` with minimum distance at least `3` and at least `5` words, since
`V_2(7, 2) = 29` and `4 · 29 < 2^7`. -/
example : ∃ C : Finset (Fin 7 → Bool),
    (C : Set (Fin 7 → Bool)).Pairwise (fun x y ↦ 2 < hammingDist x y) ∧ 5 ≤ #C := by
  obtain ⟨C, hC, hcard⟩ := exists_card_mul_hammingBallVolume_ge (ι := Fin 7) (α := Bool) 2
  have hV : Nat.hammingBallVolume 2 7 2 = 29 := by rw [Nat.hammingBallVolume_def]; decide
  simp only [Fintype.card_bool, Fintype.card_fin, hV] at hcard
  exact ⟨C, hC, by omega⟩

/-- A binary `[7, 2]` linear code with nonzero words of weight at least `3`, since
`3 · V_2(7, 2) = 87 < 2^7`. -/
example : ∃ C : LinearCode (ZMod 2) (Fin 7),
    Module.finrank (ZMod 2) C = 2 ∧ ∀ x ∈ C, x ≠ 0 → 2 < hammingNorm x :=
  exists_linearCode_finrank_eq (F := ZMod 2) (ι := Fin 7) (k := 2) (r := 2) <| by
    rw [Nat.card_zmod, Fintype.card_fin, Nat.hammingBallVolume_def]
    decide

end TauCeti
