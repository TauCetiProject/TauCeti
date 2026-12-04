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

Consider codes of words of length `n` over an alphabet of `q` letters, and write `V_q(n, r)` for
the volume of a Hamming ball of radius `r` (`Nat.hammingBallVolume`). For every `r` there is a code
whose distinct words are at Hamming distance more than `r` and which has at least `q^n / V_q(n, r)`
words. A code that is maximal among those with this separation covers with radius `r`: every word
is within distance `r` of one of its words, since otherwise the word could be added. The balls of
radius `r` about its words then cover all `q^n` words, so `q^n ≤ |C| · V_q(n, r)`; this counting
step is the sphere-covering bound.

Over a finite field with `q` elements, if `(q^k - 1) · V_q(n, r) < q^n`, some linear code of
dimension `k` has all its nonzero words of weight more than `r`. For a fixed nonzero message `m`,
the word `m ᵥ* G` is equidistributed as `G` runs over the `k × n` matrices, so at most
`(q^k - 1) q^((k - 1) n) V_q(n, r)` matrices send some nonzero message to a word of weight at
most `r`. That is fewer than all `q^(k n)` matrices, and any other matrix generates a code as
required.

## Main results

* `Finset.card_pow_card_le_card_mul_hammingBallVolume`: the sphere-covering bound. If every word
  is within distance `r` of a word of a code `C`, then `q^n ≤ |C| · V_q(n, r)`.
* `TauCeti.exists_card_mul_hammingBallVolume_ge`: the Gilbert–Varshamov bound. For every `r` there
  is a code `C` whose distinct words are at distance more than `r` and with
  `q^n ≤ |C| · V_q(n, r)`.
* `TauCeti.card_filter_vecMul_mem`: for a nonzero `m : κ → F` and a set `s` of words, exactly
  `q^((|κ| - 1) n) |s|` matrices `G` give `m ᵥ* G ∈ s`.
* `TauCeti.exists_linearCode_finrank_eq`: the Gilbert–Varshamov bound for linear codes. Over a
  finite field with `q` elements, if `(q^k - 1) · V_q(n, r) < q^n`, some linear code of dimension
  `k` has all its nonzero words of weight more than `r`.

The binary bound for lengths `m ≥ 8` and radius `⌊m / 8⌋` used in nonparametric estimation is
`TauCeti.exists_finset_varshamovGilbert`, in `TauCeti.InformationTheory.Hamming.VarshamovGilbert`.

## References

* V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Lemma 4.2.2 and §4.2.1; the
  proof of Theorem 4.2.1 in §4.2.2.
* E. N. Gilbert, *A comparison of signalling alphabets*, Bell System Technical Journal 31 (1952).
* R. R. Varshamov, *Estimate of the number of signals in error correcting codes*, Doklady
  Akademii Nauk SSSR 117 (1957).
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

section Linear

open Matrix

variable {F : Type*} [Field F] [DecidableEq F]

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

/-- `V_2(7, 2) = 29` and `4 · 29 < 2^7`, so there is a binary code of length `7` with at least
`5` words at pairwise distance at least `3`. -/
example : ∃ C : Finset (Fin 7 → Bool), 5 ≤ #C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 < hammingDist x y := by
  obtain ⟨C, hC, hsep⟩ := exists_card_mul_hammingBallVolume_ge (ι := Fin 7) (α := Bool) 2
  have hV : Nat.hammingBallVolume 2 7 2 = 29 := by rw [Nat.hammingBallVolume_def]; decide
  rw [Fintype.card_bool, Fintype.card_fin, hV] at hC
  exact ⟨C, by omega, hsep⟩

/-- A binary `[7, 2]` linear code with nonzero words of weight at least `3`, since
`3 · V_2(7, 2) = 87 < 2^7`. -/
example : ∃ C : LinearCode (ZMod 2) (Fin 7),
    Module.finrank (ZMod 2) C = 2 ∧ ∀ x ∈ C, x ≠ 0 → 2 < hammingNorm x :=
  exists_linearCode_finrank_eq (F := ZMod 2) (ι := Fin 7) (k := 2) (r := 2) <| by
    rw [Nat.card_zmod, Fintype.card_fin, Nat.hammingBallVolume_def]
    decide

end TauCeti
