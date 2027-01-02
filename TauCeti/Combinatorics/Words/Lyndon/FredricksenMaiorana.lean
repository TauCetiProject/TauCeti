/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Lyndon.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.Divisors
public import TauCeti.Combinatorics.Words.DeBruijn
import TauCeti.Combinatorics.Words.Lyndon.Extension
import TauCeti.Combinatorics.Words.Lyndon.Power
import TauCeti.Combinatorics.Words.Necklace
import TauCeti.Combinatorics.Words.Lyndon.Count
import TauCeti.Data.List.PeriodicityLemma
import TauCeti.Data.Finset.Basic
import TauCeti.Data.Finset.Sort
import TauCeti.Data.List.Infix
import TauCeti.Data.List.Lex
import TauCeti.Data.List.TakeDrop

/-!
# The Fredricksen–Maiorana word

The Fredricksen–Maiorana word of order `n` on a finite linearly ordered alphabet `α` is the
concatenation, in increasing lexicographic order, of the Lyndon words on `α` whose length
divides `n`. We prove that it has length `|α|ⁿ` and that every word of length `n` occurs in it
as a cyclic factor, so that over `Fin k` it is a de Bruijn sequence of order `n`.

## Main definitions

* `List.lyndonDivisors α n`: for `n ≠ 0`, the Lyndon words on `α` whose length divides `n`.
* `List.fkmWord α n`: the Fredricksen–Maiorana word of order `n` on `α`.

## Main results

* `List.length_fkmWord`: for `n ≠ 0` the word has length `|α|ⁿ`.
* `List.infix_replicate_top_append_fkmWord`: every word of length `n` occurs in `⊤ⁿ⁻¹`
  followed by the Fredricksen–Maiorana word.
* `List.exists_getElem?_fkmWord_eq`: every word of length `n ≠ 0` is a cyclic factor of the
  Fredricksen–Maiorana word.
* `TauCeti.isDeBruijn_fkmWord`: **the Fredricksen–Maiorana theorem**, for `n ≥ 1` the word
  over `Fin k` has length `kⁿ` and is a de Bruijn sequence of order `n`.

## Proof outline

The proof follows Sawada, Williams and Wong. The necklace of a Lyndon word `ℓ` with `|ℓ| ∣ n` is
its power `ℓ^(n/|ℓ|)` of length `n`, and necklaces compare as their roots do. Write the
necklace of `ℓ ≠ [⊤]` as `P x ⊤ʲ` with `x < ⊤`. Then the necklace of the next Lyndon word is
`P y R` with `y > x`; if `ℓ` is periodic the next Lyndon word has length `n`; and the part of the
word from the block of `ℓ` on begins with the necklace of `ℓ` followed by its first `|ℓ| - j - 1`
letters. Over an alphabet with at least two letters the word ends with `⊤ⁿ`. A word of length
`n` is a rotation of a necklace; it is found either inside the necklace followed by its
beginning, or as the tail `⊤ʳ` of the Lyndon word just before the least Lyndon word whose
necklace begins with the rest of the word. Counting positions against words gives uniqueness.
Over a one-letter alphabet the word is `[⊤]`, of length `1 = |α|ⁿ`, and every position works.

## References

* Joe Sawada, Aaron Williams and Dennis Wong, *Generalizing the classic greedy and necklace
  constructions of de Bruijn sequences and universal cycles*, Electronic Journal of
  Combinatorics 23(1) (2016), #P1.24, Section 4, Lemmas 4–9 and Theorem 4 (pp. 12–15).
-/

public section

namespace List

/-! ### Necklaces -/

section Power

variable {α : Type*}

/-- The power `ℓ ^ (n / |ℓ|)` of `ℓ` of length `n`: for a Lyndon word `ℓ` with `|ℓ| ∣ n`, the
necklace with primitive root `ℓ`. -/
private def neck (n : ℕ) (ℓ : List α) : List α :=
  (replicate (n / ℓ.length) ℓ).flatten

private theorem neck_eq {n : ℕ} {ℓ : List α} : neck n ℓ = (replicate (n / ℓ.length) ℓ).flatten :=
  rfl

/-- A root no longer than `n` fits into `n` at least once. -/
private theorem exists_div_length_eq_succ {n : ℕ} {ℓ : List α} (hpn : ℓ.length ≤ n)
    (hℓ : ℓ ≠ []) : ∃ e, n / ℓ.length = e + 1 :=
  ⟨n / ℓ.length - 1, by
    have := Nat.div_pos hpn (length_pos_iff.mpr hℓ)
    omega⟩

private theorem length_neck {n : ℕ} {ℓ : List α} (hℓ : ℓ.length ∣ n) : (neck n ℓ).length = n := by
  simp [neck, Nat.div_mul_cancel hℓ]

private theorem neck_of_length_eq {n : ℕ} {ℓ : List α} (hℓ : ℓ.length = n) (hn : n ≠ 0) :
    neck n ℓ = ℓ := by
  subst hℓ
  simp [neck, Nat.div_self (Nat.pos_of_ne_zero hn)]

private theorem suffix_neck {n : ℕ} {ℓ : List α} (hℓ : ℓ.length ∣ n) (hn : n ≠ 0) (hℓ₀ : ℓ ≠ []) :
    ℓ <:+ neck n ℓ := by
  obtain ⟨q, hq⟩ := exists_div_length_eq_succ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hℓ) hℓ₀
  rw [neck, hq, replicate_succ', flatten_append]
  simp

/-- A necklace followed by its first `k ≤ |ℓ|` letters is `ℓ` followed by the first
`n - |ℓ| + k` letters of the necklace: the necklace has period `|ℓ|`. -/
private theorem neck_append_take_eq {n k : ℕ} {ℓ : List α} (hdvd : ℓ.length ∣ n) (hn : n ≠ 0)
    (hk : k ≤ ℓ.length) :
    neck n ℓ ++ (neck n ℓ).take k = ℓ ++ (neck n ℓ).take (n - ℓ.length + k) := by
  set q := n / ℓ.length
  have hqp : q * ℓ.length = n := Nat.div_mul_cancel hdvd
  have hpn : ℓ.length ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have hN : neck n ℓ = (replicate q ℓ).flatten := neck_eq
  have hNlen : (replicate q ℓ).flatten.length = n := by rw [← hN]; exact length_neck hdvd
  have e₁ : neck n ℓ ++ (neck n ℓ).take k = (replicate (q + q) ℓ).flatten.take (n + k) := by
    rw [hN, replicate_add, flatten_append, take_append, hNlen, Nat.add_sub_cancel_left,
      take_of_length_le (show (replicate q ℓ).flatten.length ≤ n + k by omega)]
  have e₂ : ℓ ++ (neck n ℓ).take (n - ℓ.length + k) =
      (replicate (q + 1) ℓ).flatten.take (n + k) := by
    rw [hN, replicate_succ, flatten_cons, take_append,
      take_of_length_le (show ℓ.length ≤ n + k by omega),
      show n + k - ℓ.length = n - ℓ.length + k by omega]
  rw [e₁, e₂]
  refine take_flatten_replicate_eq ?_ ?_
  · rw [add_mul, hqp]
    omega
  · rw [add_mul, hqp, one_mul]
    omega

end Power

/-! ### Words over an alphabet with a largest letter -/

section OrderTop

variable {α : Type*} [LinearOrder α] [OrderTop α]

/-- Rotating the necklace of `ℓ`, which ends with `⊤ʲ`, at a position `s` among the last `j`
letters of `ℓ` gives `⊤^(|ℓ| - s)` followed by a prefix of the necklace. -/
private theorem exists_rotate_neck_eq {n j s : ℕ} {ℓ : List α} (hpn : ℓ.length ≤ n)
    (hsuf : replicate j ⊤ <:+ ℓ) (hsj : ℓ.length - j ≤ s) (hs : s < ℓ.length) :
    ∃ Q, Q <+: neck n ℓ ∧ (neck n ℓ).rotate s = replicate (ℓ.length - s) ⊤ ++ Q := by
  obtain ⟨e, he⟩ := exists_div_length_eq_succ hpn (ne_nil_of_length_pos (by omega))
  have hdrop : ℓ.drop s = replicate (ℓ.length - s) ⊤ := by
    have h₁ : ℓ.drop s <:+ replicate j ⊤ := suffix_of_suffix_length_le (drop_suffix s ℓ) hsuf
      (by simp only [length_drop, length_replicate]; omega)
    exact eq_replicate_iff.mpr ⟨by simp, fun b hb ↦ eq_of_mem_replicate (h₁.subset hb)⟩
  refine ⟨(replicate e ℓ).flatten ++ ℓ.take s, ?_, ?_⟩
  · rw [neck, he, replicate_succ']
    simpa using take_prefix s ℓ
  · rw [neck, he, replicate_succ, flatten_cons,
      rotate_eq_drop_append_take (by rw [length_append]; omega),
      drop_append_of_le_length (by omega), take_append_of_le_length (by omega), hdrop,
      append_assoc]

private theorem neck_top {n : ℕ} : neck n [(⊤ : α)] = replicate n ⊤ := by
  simp [neck]

/-- The length of a necklace written as `P x ⊤ʲ`. -/
private theorem length_add_eq_of_neck_eq {n j : ℕ} {ℓ P : List α} {x : α}
    (hdvd : ℓ.length ∣ n) (h : neck n ℓ = P ++ x :: replicate j ⊤) : P.length + (j + 1) = n := by
  have := length_neck hdvd
  rw [h] at this
  simpa using this

end OrderTop

/-! ### The Fredricksen–Maiorana word -/

section FredricksenMaiorana

variable {α : Type*} [LinearOrder α] [Fintype α]

variable (α) in
/-- For `n ≠ 0`, the Lyndon words on `α` whose length divides `n`; it is empty for `n = 0`. -/
def lyndonDivisors (n : ℕ) : Finset (List α) :=
  (n.divisors.biUnion fun d ↦ (Finset.univ : Finset (Fin d → α)).image ofFn).filter IsLyndon

variable (α) in
@[simp]
theorem lyndonDivisors_zero : lyndonDivisors α 0 = ∅ := by
  simp [lyndonDivisors]

/-- For `n ≠ 0`, the elements of `lyndonDivisors α n` are the Lyndon words whose length
divides `n`. -/
@[simp]
theorem mem_lyndonDivisors {n : ℕ} (hn : n ≠ 0) {ℓ : List α} :
    ℓ ∈ lyndonDivisors α n ↔ ℓ.IsLyndon ∧ ℓ.length ∣ n := by
  simp only [lyndonDivisors, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨d, ⟨hd, -⟩, f, rfl⟩, hl⟩
    exact ⟨hl, by simpa using hd⟩
  · rintro ⟨hl, hd⟩
    exact ⟨⟨ℓ.length, ⟨hd, hn⟩, fun i ↦ ℓ[i], ofFn_getElem⟩, hl⟩

variable (α) in
/-- The Fredricksen–Maiorana word of order `n ≠ 0` on the alphabet `α`: the concatenation, in
increasing lexicographic order, of the Lyndon words on `α` whose length divides `n`. It is empty
for `n = 0`. -/
def fkmWord (n : ℕ) : List α :=
  (lyndonDivisors α n).sort.flatten

variable (α) in
theorem fkmWord_eq (n : ℕ) : fkmWord α n = (lyndonDivisors α n).sort.flatten :=
  (rfl)

variable (α) in
@[simp]
theorem fkmWord_zero : fkmWord α 0 = [] := by
  simp [fkmWord_eq]

/-- The part of the Fredricksen–Maiorana word from the block of `ℓ` on. -/
private def fkmTail (n : ℕ) (ℓ : List α) : List α :=
  ((lyndonDivisors α n).filter (ℓ ≤ ·)).sort.flatten

variable {n : ℕ}

private theorem fkmTail_suffix (ℓ : List α) : fkmTail n ℓ <:+ fkmWord α n := by
  unfold fkmTail
  rw [fkmWord_eq, Finset.sort_eq_sort_filter_lt_append (lyndonDivisors α n) ℓ, flatten_append]
  exact suffix_append _ _

private theorem fkmTail_eq_append {ℓ ℓ' : List α} (hℓ : ℓ ∈ lyndonDivisors α n) (hlt : ℓ < ℓ')
    (hnext : ∀ u ∈ lyndonDivisors α n, ℓ < u → ℓ' ≤ u) :
    fkmTail n ℓ = ℓ ++ fkmTail n ℓ' := by
  unfold fkmTail
  rw [Finset.sort_filter_le_eq_cons _ hℓ, Finset.filter_congr_decidable,
    Finset.filter_lt_eq_filter_le _ hlt hnext, flatten_cons]

private theorem prefix_fkmTail {ℓ : List α} (hℓ : ℓ ∈ lyndonDivisors α n) :
    ℓ <+: fkmTail n ℓ := by
  unfold fkmTail
  rw [Finset.sort_filter_le_eq_cons _ hℓ, flatten_cons]
  exact prefix_append _ _

private theorem ne_zero_of_mem_lyndonDivisors {ℓ : List α} (hℓ : ℓ ∈ lyndonDivisors α n) :
    n ≠ 0 := by
  rintro rfl
  simp at hℓ

private theorem neck_lt_neck_iff {ℓ u : List α} (hℓ : ℓ ∈ lyndonDivisors α n)
    (hu : u ∈ lyndonDivisors α n) : neck n ℓ < neck n u ↔ ℓ < u := by
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  rw [mem_lyndonDivisors hn] at hℓ hu
  exact hℓ.1.flatten_replicate_div_length_lt_iff hu.1 hn hℓ.2 hu.2

/-- The Fredricksen–Maiorana word of order `n ≠ 0` has length `|α|ⁿ`. -/
theorem length_fkmWord (hn : n ≠ 0) : (fkmWord α n).length = Fintype.card α ^ n := by
  have hsum : (fkmWord α n).length = ∑ ℓ ∈ lyndonDivisors α n, ℓ.length := by
    rw [fkmWord_eq, length_flatten, Finset.sum_eq_multiset_sum,
      ← Finset.sort_eq (lyndonDivisors α n) (· ≤ ·), Multiset.map_coe, Multiset.sum_coe]
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (g := length) (t := n.divisors)
      fun ℓ hℓ ↦ Nat.mem_divisors.mpr ⟨((mem_lyndonDivisors hn).mp hℓ).2, hn⟩,
    ← Nat.card_eq_fintype_card, ← sum_divisors_mul_card_isLyndon (Nat.pos_of_ne_zero hn)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.sum_const_nat fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2, mul_comm,
    ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    Nat.card_congr (lyndonOfLengthEquivFun (α := α) d)]
  refine congrArg (d * ·) (Nat.card_congr (Equiv.subtypeEquivRight fun ℓ ↦ ?_ :
    {ℓ : List α // ℓ ∈ (lyndonDivisors α n).filter (·.length = d)} ≃ LyndonOfLength α d))
  rw [Finset.mem_filter, mem_lyndonDivisors hn]
  exact ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, h.1 ▸ (Nat.mem_divisors.mp hd).1⟩, h.1⟩⟩

section OrderTop

variable [OrderTop α]

private theorem top_mem_lyndonDivisors (hn : n ≠ 0) : [⊤] ∈ lyndonDivisors α n :=
  (mem_lyndonDivisors hn).mpr ⟨isLyndon_singleton _, by simp⟩

private theorem le_top_of_mem {u : List α} (hu : u ∈ lyndonDivisors α n) :
    u ≤ [⊤] := by
  have hn := ne_zero_of_mem_lyndonDivisors hu
  rw [mem_lyndonDivisors hn] at hu
  by_cases h : u = [⊤]
  · exact h.le
  have h₀ := hu.1.getElem_zero_lt_top h
  obtain _ | ⟨a, t⟩ := u
  · exact absurd rfl hu.1.ne_nil
  exact (cons_lt_cons_of_lt h₀).le

/-- The necklace of a Lyndon word other than `[⊤]` is `P ++ x :: ⊤ʲ` with `x < ⊤`. -/
private theorem exists_neck_eq {ℓ : List α} (hℓ : ℓ ∈ lyndonDivisors α n)
    (hne : ℓ ≠ [⊤]) : ∃ P x j, x < ⊤ ∧ neck n ℓ = P ++ x :: replicate j ⊤ := by
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  rw [mem_lyndonDivisors hn] at hℓ
  refine exists_eq_append_cons_replicate_top ⟨_, ?_, (hℓ.1.getElem_zero_lt_top hne).ne⟩
  exact (suffix_neck hℓ.2 hn hℓ.1.ne_nil).subset (getElem_mem _)

/-- In the decomposition `P x ⊤ʲ` of the necklace of `ℓ`, the root `ℓ` ends with `⊤ʲ` and
is longer than `j`. -/
private theorem lt_length_and_suffix {ℓ P : List α} {x : α} {j : ℕ}
    (hℓ : ℓ ∈ lyndonDivisors α n) (hx : x < ⊤) (h : neck n ℓ = P ++ x :: replicate j ⊤) :
    j < ℓ.length ∧ replicate j ⊤ <:+ ℓ := by
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  rw [mem_lyndonDivisors hn] at hℓ
  have hsuf := suffix_neck hℓ.2 hn hℓ.1.ne_nil
  have htop : replicate j ⊤ <:+ neck n ℓ := by
    rw [h, show P ++ x :: replicate j ⊤ = (P ++ [x]) ++ replicate j ⊤ by simp]
    exact suffix_append _ _
  by_contra hj
  have hj : ℓ.length ≤ j := by
    by_contra hj'
    exact hj ⟨by omega, suffix_of_suffix_length_le htop hsuf (by simp; omega)⟩
  have hℓtop : ℓ = replicate ℓ.length ⊤ := eq_replicate_iff.mpr ⟨rfl, fun b hb ↦
    eq_of_mem_replicate ((suffix_of_suffix_length_le hsuf htop (by simpa using hj)).subset hb)⟩
  have hneck : neck n ℓ = replicate n ⊤ := by
    have e : neck n ℓ = (replicate (n / ℓ.length) (replicate ℓ.length (⊤ : α))).flatten := by
      rw [neck]
      exact congrArg (fun t ↦ (replicate (n / ℓ.length) t).flatten) hℓtop
    rw [e, flatten_replicate_replicate, Nat.div_mul_cancel hℓ.2]
  have hxmem : x ∈ neck n ℓ := by rw [h]; simp
  rw [hneck] at hxmem
  exact hx.ne (eq_of_mem_replicate hxmem)

/-- **The extension step.** If the necklace of `ℓ` is `P x ⊤ʲ`, then `P y` is a Lyndon word
for every letter `y > x`. -/
private theorem isLyndon_append_singleton {ℓ P : List α} {x y : α} {j : ℕ}
    (hℓ : ℓ ∈ lyndonDivisors α n) (h : neck n ℓ = P ++ x :: replicate j ⊤) (hxy : x < y) :
    (P ++ [y]).IsLyndon := by
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  rw [mem_lyndonDivisors hn] at hℓ
  have hp := length_pos_iff.mpr hℓ.1.ne_nil
  have hlen := length_add_eq_of_neck_eq hℓ.2 h
  set m := P.length
  have hqp : n / ℓ.length * ℓ.length = n := Nat.div_mul_cancel hℓ.2
  have he : m / ℓ.length < n / ℓ.length :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by rw [hqp]; omega)
  have hr : m % ℓ.length < ℓ.length := Nat.mod_lt _ hp
  have hm : m / ℓ.length * ℓ.length + m % ℓ.length = m := Nat.div_add_mod' m ℓ.length
  have h' : (replicate (n / ℓ.length) ℓ).flatten = P ++ x :: replicate j ⊤ := by
    rw [← neck_eq, h]
  have hP : P = (replicate (m / ℓ.length) ℓ).flatten ++ ℓ.take (m % ℓ.length) := by
    rw [← take_flatten_replicate he hr.le, hm, h']
    simp [m]
  have hx : ℓ[m % ℓ.length] = x := by
    have hlt : m / ℓ.length * ℓ.length + m % ℓ.length <
        (replicate (n / ℓ.length) ℓ).flatten.length := by
      rw [← neck_eq, length_neck hℓ.2]
      omega
    have k₁ := getElem?_eq_getElem hlt
    rw [getElem_flatten_replicate hr hlt, hm, h'] at k₁
    simpa [m] using k₁.symm
  have := hℓ.1.flatten_replicate_append_take_append_singleton (m / ℓ.length) hr (hx ▸ hxy)
  rwa [← append_assoc, ← hP] at this

/-- The tail from the block of the largest Lyndon word `[⊤]` is `[⊤]`. -/
private theorem fkmTail_top (hn : n ≠ 0) : fkmTail n [(⊤ : α)] = [⊤] := by
  unfold fkmTail
  -- no Lyndon word in `lyndonDivisors α n` lies above `[⊤]`
  rw [Finset.sort_filter_le_eq_cons _ (top_mem_lyndonDivisors hn)]
  simp [Finset.filter_false_of_mem fun _ hu ↦ not_lt.mpr (le_top_of_mem hu)]

/-- **The necklace after a given one.** If the necklace of `ℓ` is `P x ⊤ʲ` and `ℓ'` is
the next Lyndon word after `ℓ`, then the necklace of `ℓ'` is `P y R` with `y > x`. -/
private theorem exists_neck_succ_eq {ℓ ℓ' P : List α} {x : α} {j : ℕ}
    (hℓ : ℓ ∈ lyndonDivisors α n) (hℓ' : ℓ' ∈ lyndonDivisors α n) (hlt : ℓ < ℓ')
    (hnext : ∀ u ∈ lyndonDivisors α n, ℓ < u → ℓ' ≤ u)
    (hx : x < ⊤) (h : neck n ℓ = P ++ x :: replicate j ⊤) :
    ∃ y R, x < y ∧ neck n ℓ' = P ++ y :: R := by
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  have hlen := length_add_eq_of_neck_eq ((mem_lyndonDivisors hn).mp hℓ).2 h
  -- the upper bound `P ⊤ʲ⁺¹` is the necklace of a Lyndon word whose length divides `n`
  obtain ⟨u, hu, hU⟩ : ∃ u ∈ lyndonDivisors α n, neck n u = P ++ replicate (j + 1) ⊤ := by
    rcases eq_or_ne P [] with rfl | hP
    · refine ⟨[⊤], top_mem_lyndonDivisors hn, ?_⟩
      rw [neck_top, nil_append]
      congr 1
      simpa using hlen.symm
    · have hPtop : (P ++ [⊤]).IsLyndon := isLyndon_append_singleton hℓ h hx
      have hne : P ++ [⊤] ≠ [⊤] := fun h' ↦ hP (by simpa using congrArg length h')
      have hUL : (P ++ replicate (j + 1) ⊤).IsLyndon := by
        simpa [replicate_succ] using
          hPtop.append_replicate_of_lt (hPtop.getElem_zero_lt_top hne) j
      have hUlen : (P ++ replicate (j + 1) ⊤).length = n := by simp [hlen]
      exact ⟨_, (mem_lyndonDivisors hn).mpr ⟨hUL, hUlen ▸ dvd_rfl⟩, neck_of_length_eq hUlen hn⟩
  have hℓu : neck n ℓ < neck n u := by
    rw [h, hU, replicate_succ]
    exact append_left_lt (cons_lt_cons_of_lt hx)
  have hle : neck n ℓ' ≤ neck n u := not_lt.mp fun h' ↦
    not_lt_of_ge (hnext u hu ((neck_lt_neck_iff hℓ hu).mp hℓu))
      ((neck_lt_neck_iff hu hℓ').mp h')
  have hlt' : neck n ℓ < neck n ℓ' := (neck_lt_neck_iff hℓ hℓ').mpr hlt
  rw [h] at hlt'
  rw [hU] at hle
  refine exists_eq_append_cons_of_lt_of_le ?_ hlt' hle
  rw [length_neck ((mem_lyndonDivisors hn).mp hℓ').2, hlen]

/-- The Lyndon word after one of length smaller than `n` has length `n`. -/
private theorem length_succ_eq {ℓ ℓ' : List α}
    (hℓ : ℓ ∈ lyndonDivisors α n) (hℓ' : ℓ' ∈ lyndonDivisors α n) (hlt : ℓ < ℓ')
    (hnext : ∀ u ∈ lyndonDivisors α n, ℓ < u → ℓ' ≤ u) (hℓn : ℓ.length < n) :
    ℓ'.length = n := by
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  have hne : ℓ ≠ [⊤] := by
    rintro rfl
    exact not_le_of_gt hlt (le_top_of_mem hℓ')
  obtain ⟨P, x, j, hx, h⟩ := exists_neck_eq hℓ hne
  obtain ⟨y, R, hxy, h'⟩ := exists_neck_succ_eq hℓ hℓ' hlt hnext hx h
  have hB : (P ++ [y]).IsLyndon := isLyndon_append_singleton hℓ h hxy
  obtain ⟨hj, -⟩ := lt_length_and_suffix hℓ hx h
  obtain ⟨-, hdvd⟩ := (mem_lyndonDivisors hn).mp hℓ
  obtain ⟨hL', hdvd'⟩ := (mem_lyndonDivisors hn).mp hℓ'
  have hlen := length_add_eq_of_neck_eq hdvd h
  have h2p : 2 * ℓ.length ≤ n :=
    not_lt.mp fun h ↦ hℓn.ne' (Nat.eq_of_dvd_of_lt_two_mul hn hdvd h)
  by_contra hne'
  have h2p' : 2 * ℓ'.length ≤ n :=
    not_lt.mp fun h ↦ hne' (Nat.eq_of_dvd_of_lt_two_mul hn hdvd' h).symm
  have hp' := length_pos_iff.mpr hL'.ne_nil
  -- `B = P y` is a Lyndon prefix of the necklace of `ℓ'` longer than `|ℓ'|`, so it is bordered
  have hBpre : P ++ [y] <+: (replicate (n / ℓ'.length) ℓ').flatten := by
    rw [← neck_eq, h']
    exact ⟨R, by simp⟩
  have hper := (hasPeriod_flatten_replicate ℓ' (n / ℓ'.length)).infix hBpre.isInfix
  have hnil := hB.eq_nil_of_prefix_of_suffix (hper.drop_prefix _) (drop_suffix _ _)
    fun heq ↦ by
      have := congrArg length heq
      simp at this
      omega
  have := congrArg length hnil
  simp at this
  omega

/-- Every Lyndon divisor other than `[⊤]` has a next Lyndon divisor. -/
private theorem exists_next {ℓ : List α} (hℓ : ℓ ∈ lyndonDivisors α n) (hne : ℓ ≠ [⊤]) :
    ∃ ℓ' ∈ lyndonDivisors α n, ℓ < ℓ' ∧ ∀ u ∈ lyndonDivisors α n, ℓ < u → ℓ' ≤ u :=
  Finset.exists_next_right ⟨[⊤], top_mem_lyndonDivisors (ne_zero_of_mem_lyndonDivisors hℓ),
    lt_of_le_of_ne (le_top_of_mem hℓ) hne⟩

/-- The tail from the block of `ℓ ≠ [⊤]` begins with the necklace of `ℓ`. -/
private theorem neck_prefix_fkmTail {ℓ : List α} (hℓ : ℓ ∈ lyndonDivisors α n)
    (hne : ℓ ≠ [⊤]) : neck n ℓ <+: fkmTail n ℓ := by
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  obtain ⟨hL, hdvd⟩ := (mem_lyndonDivisors hn).mp hℓ
  rcases (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd).eq_or_lt with hℓn | hℓn
  · rw [neck_of_length_eq hℓn hn]
    exact prefix_fkmTail hℓ
  obtain ⟨ℓ', hℓ', hlt, hnext⟩ := exists_next hℓ hne
  have hℓ'n := length_succ_eq hℓ hℓ' hlt hnext hℓn
  obtain ⟨P, x, j, hx, h⟩ := exists_neck_eq hℓ hne
  obtain ⟨y, R, -, h'⟩ := exists_neck_succ_eq hℓ hℓ' hlt hnext hx h
  obtain ⟨hj, -⟩ := lt_length_and_suffix hℓ hx h
  rw [neck_of_length_eq hℓ'n hn] at h'
  have hlen := length_add_eq_of_neck_eq hdvd h
  obtain ⟨e, he⟩ := exists_div_length_eq_succ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hL.ne_nil
  have hep : e * ℓ.length + ℓ.length = n := by
    have := Nat.div_mul_cancel hdvd
    rwa [he, add_one_mul] at this
  have hneck : neck n ℓ = ℓ ++ (replicate e ℓ).flatten := by
    rw [neck, he, replicate_succ, flatten_cons]
  -- the rest `ℓᵉ` of the necklace after `ℓ` is a prefix of `P`, hence of `ℓ'`
  have hpre : (replicate e ℓ).flatten <+: P := by
    have e₁ : (replicate e ℓ).flatten = (neck n ℓ).take (e * ℓ.length) := by
      rw [neck, he, ← take_flatten_replicate_eq (a := e) le_rfl
        (Nat.mul_le_mul_right _ (Nat.le_succ e)), take_of_length_le (by simp)]
    have hPt : (neck n ℓ).take P.length = P := by rw [h]; simp
    rw [e₁, ← hPt]
    exact take_prefix_take_left (by omega)
  rw [fkmTail_eq_append hℓ hlt hnext, hneck]
  exact (prefix_append_right_inj ℓ).mpr
    (hpre.trans ((h' ▸ prefix_append P (y :: R)).trans (prefix_fkmTail hℓ')))

/-- The tail from the block of `ℓ`, whose necklace is `P x ⊤ʲ`, begins with that necklace
followed by its first `|ℓ| - j - 1` letters. -/
private theorem neck_append_take_prefix_fkmTail {ℓ P : List α} {x : α} {j : ℕ}
    (hℓ : ℓ ∈ lyndonDivisors α n) (hx : x < ⊤) (h : neck n ℓ = P ++ x :: replicate j ⊤) :
    neck n ℓ ++ (neck n ℓ).take (ℓ.length - j - 1) <+: fkmTail n ℓ := by
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  have hne : ℓ ≠ [⊤] := by
    rintro rfl
    have hxmem : x ∈ neck n [(⊤ : α)] := by rw [h]; simp
    rw [neck_top] at hxmem
    exact hx.ne (eq_of_mem_replicate hxmem)
  obtain ⟨hL, hdvd⟩ := (mem_lyndonDivisors hn).mp hℓ
  obtain ⟨hj, -⟩ := lt_length_and_suffix hℓ hx h
  obtain ⟨ℓ', hℓ', hlt, hnext⟩ := exists_next hℓ hne
  obtain ⟨y, R, -, h'⟩ := exists_neck_succ_eq hℓ hℓ' hlt hnext hx h
  have hlen := length_add_eq_of_neck_eq hdvd h
  rw [fkmTail_eq_append hℓ hlt hnext]
  rcases (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd).eq_or_lt with hℓn | hℓn
  · -- `ℓ` is aperiodic: its necklace is `ℓ` itself
    rw [neck_of_length_eq hℓn hn] at h ⊢
    rw [prefix_append_right_inj]
    have hPt : ℓ.take (ℓ.length - j - 1) = P := by
      rw [show ℓ.length - j - 1 = P.length by omega]
      conv_lhs => rw [h]
      simp
    rw [hPt]
    by_cases hℓ'top : ℓ' = [⊤]
    · subst hℓ'top
      rw [neck_top] at h'
      obtain rfl : P = [] := by
        by_contra hP
        obtain ⟨a, P', rfl⟩ := exists_cons_of_ne_nil hP
        have ha : a = ⊤ := eq_of_mem_replicate (h' ▸ (by simp : a ∈ (a :: P') ++ y :: R))
        have h₀ := hL.getElem_zero_lt_top hne
        simp [h, ha] at h₀
      exact nil_prefix
    · exact (prefix_append P (y :: R)).trans (h' ▸ neck_prefix_fkmTail hℓ' hℓ'top)
  · -- `ℓ` is periodic: the next Lyndon word has length `n` and begins with `P`
    have hℓ'n := length_succ_eq hℓ hℓ' hlt hnext hℓn
    rw [neck_of_length_eq hℓ'n hn] at h'
    refine IsPrefix.trans ?_ ((prefix_append_right_inj ℓ).mpr (prefix_fkmTail hℓ'))
    rw [h']
    have key : neck n ℓ ++ (neck n ℓ).take (ℓ.length - j - 1) = ℓ ++ P := by
      rw [neck_append_take_eq hdvd hn (by omega),
        show n - ℓ.length + (ℓ.length - j - 1) = P.length by omega, h]
      simp
    rw [key]
    exact (prefix_append_right_inj ℓ).mpr (prefix_append _ _)

/-- The Fredricksen–Maiorana word ends with `⊤ⁿ`. -/
private theorem replicate_top_suffix_fkmWord [Nontrivial α] :
    replicate n ⊤ <:+ fkmWord α n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact nil_suffix
  obtain ⟨c, -, hc, hcmax⟩ := Finset.exists_next_left (s := Finset.univ) (x := (⊤ : α))
    (let ⟨a, ha⟩ := exists_ne (⊤ : α); ⟨a, Finset.mem_univ _, lt_top_iff_ne_top.mpr ha⟩)
  have hvL : (c :: replicate (n - 1) ⊤).IsLyndon := by
    simpa using (isLyndon_singleton c).append_replicate_of_lt hc (n - 1)
  have hvlen : (c :: replicate (n - 1) (⊤ : α)).length = n := by
    simp only [length_cons, length_replicate]
    omega
  have hv : c :: replicate (n - 1) ⊤ ∈ lyndonDivisors α n :=
    (mem_lyndonDivisors hn).mpr ⟨hvL, dvd_of_eq hvlen⟩
  -- the only Lyndon word above `c ⊤ⁿ⁻¹` is `[⊤]`
  have habove : ∀ u ∈ lyndonDivisors α n, c :: replicate (n - 1) ⊤ < u → u = [⊤] := by
    intro u hu hvu
    by_contra hne
    obtain ⟨hL, hdvd⟩ := (mem_lyndonDivisors hn).mp hu
    have h₀ := hL.getElem_zero_lt_top hne
    obtain _ | ⟨a, t⟩ := u
    · exact hL.ne_nil rfl
    have ha : a ≤ c := hcmax a (Finset.mem_univ _) h₀
    have ht : t.length ≤ n - 1 := by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
      simp only [length_cons] at this
      omega
    rcases ha.lt_or_eq with ha | rfl
    · exact lt_asymm hvu (cons_lt_cons_of_lt ha)
    · exact not_replicate_top_lt ht ((cons_lt_cons_iff.mp hvu).resolve_left (lt_irrefl _)).2
  obtain ⟨ℓ', hℓ', hlt, hnext⟩ := exists_next hv (by simp [hc.ne])
  have hT := fkmTail_eq_append hv hlt hnext
  rw [habove ℓ' hℓ' hlt, fkmTail_top hn] at hT
  have hsuf := fkmTail_suffix (n := n) (c :: replicate (n - 1) ⊤)
  rw [hT] at hsuf
  have e : c :: replicate (n - 1) ⊤ ++ [⊤] = [c] ++ replicate n ⊤ := by
    rw [cons_append, ← replicate_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    rfl
  exact IsSuffix.trans ⟨[c], e.symm⟩ hsuf

/-- The Fredricksen–Maiorana word of a nonzero order is nonempty. -/
private theorem length_fkmWord_pos (hn : n ≠ 0) : 0 < (fkmWord α n).length := by
  have h := fkmTail_suffix (n := n) [(⊤ : α)]
  rw [fkmTail_top hn] at h
  exact h.length_le

/-- The word `⊤ⁿ` occurs in `⊤ⁿ⁻¹` followed by the Fredricksen–Maiorana word. -/
private theorem replicate_top_infix :
    replicate n ⊤ <:+: replicate (n - 1) ⊤ ++ fkmWord α n := by
  rcases subsingleton_or_nontrivial α with hα | hα
  · rcases eq_or_ne n 0 with rfl | hn
    · exact nil_infix
    -- over a one-letter alphabet every word is a power of `⊤`, and the word is nonempty
    have hW := length_fkmWord_pos (α := α) hn
    have hV : replicate (n - 1) ⊤ ++ fkmWord α n =
        replicate (n - 1 + (fkmWord α n).length) ⊤ :=
      eq_replicate_iff.mpr ⟨by simp, fun _ _ ↦ Subsingleton.elim _ _⟩
    rw [hV]
    refine IsPrefix.isInfix ⟨replicate (n - 1 + (fkmWord α n).length - n) ⊤, ?_⟩
    rw [replicate_append_replicate, show n + (n - 1 + (fkmWord α n).length - n) =
      n - 1 + (fkmWord α n).length by omega]
  · exact replicate_top_suffix_fkmWord.isInfix.trans (suffix_append _ _).isInfix

/-- If the necklace of `γ` begins with `Q` but that of the Lyndon word `γ'` just before `γ`
does not, then `γ'` ends with `⊤ⁿ⁻|Q|`. -/
private theorem replicate_top_suffix_of_prefix_neck {γ γ' Q : List α}
    (hγ : γ ∈ lyndonDivisors α n) (hγ' : γ' ∈ lyndonDivisors α n) (hlt : γ' < γ)
    (hnext : ∀ u ∈ lyndonDivisors α n, γ' < u → γ ≤ u) (hQγ : Q <+: neck n γ)
    (hQγ' : ¬Q <+: neck n γ') : replicate (n - Q.length) ⊤ <:+ γ' := by
  have hn := ne_zero_of_mem_lyndonDivisors hγ
  have hγ'top : γ' ≠ [⊤] := by
    rintro rfl
    exact not_lt_of_ge (le_top_of_mem hγ) hlt
  obtain ⟨P', x', j', hx', h'⟩ := exists_neck_eq hγ' hγ'top
  obtain ⟨y, R, -, hγR⟩ := exists_neck_succ_eq hγ' hγ hlt hnext hx' h'
  obtain ⟨-, hsuf'⟩ := lt_length_and_suffix hγ' hx' h'
  have hlen' := length_add_eq_of_neck_eq ((mem_lyndonDivisors hn).mp hγ').2 h'
  have hrj : n - Q.length ≤ j' := by
    by_contra hrj
    have hQP : Q <+: P' := prefix_of_prefix_length_le hQγ
      (by rw [hγR]; exact prefix_append _ _) (by omega)
    exact hQγ' (hQP.trans (by rw [h']; exact prefix_append _ _))
  refine IsSuffix.trans ⟨replicate (j' - (n - Q.length)) ⊤, ?_⟩ hsuf'
  rw [← replicate_add, Nat.sub_add_cancel hrj]

/-- A word `⊤ʳ Q` with `Q` a prefix of a necklace and `r + |Q| = n` occurs in `⊤ⁿ⁻¹` followed by the
Fredricksen–Maiorana word. -/
private theorem replicate_append_infix {ℓ Q : List α} {r : ℕ}
    (hℓ : ℓ ∈ lyndonDivisors α n) (hQ : Q <+: neck n ℓ) (hr : r + Q.length = n) :
    replicate r ⊤ ++ Q <:+: replicate (n - 1) ⊤ ++ fkmWord α n := by
  classical
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  rcases (show r ≤ n by omega).eq_or_lt with rfl | hr0
  · rw [length_eq_zero_iff.mp (by omega : Q.length = 0), append_nil]
    exact replicate_top_infix
  -- the least Lyndon word whose necklace begins with `Q`
  obtain ⟨γ, hγ, hQγ, hmin⟩ : ∃ γ ∈ lyndonDivisors α n, Q <+: neck n γ ∧
      ∀ u ∈ lyndonDivisors α n, Q <+: neck n u → γ ≤ u := by
    have hne : ((lyndonDivisors α n).filter (Q <+: neck n ·)).Nonempty :=
      ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hQ⟩⟩
    obtain ⟨hγ, hQγ⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
    exact ⟨_, hγ, hQγ, fun u hu h ↦ Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hu, h⟩)⟩
  have hrep : replicate (n - 1) (⊤ : α) = replicate (n - 1 - r) ⊤ ++ replicate r ⊤ := by
    rw [← replicate_add, Nat.sub_add_cancel (by omega : r ≤ n - 1)]
  by_cases hγtop : γ = [⊤]
  · -- then `Q` consists of tops and the word is `⊤ⁿ`
    subst hγtop
    rw [neck_top] at hQγ
    have hw : replicate r ⊤ ++ Q = replicate n ⊤ := by
      refine eq_replicate_iff.mpr ⟨by simp only [length_append, length_replicate]; omega,
        fun b hb ↦ ?_⟩
      rcases mem_append.mp hb with hb | hb
      · exact eq_of_mem_replicate hb
      · exact eq_of_mem_replicate (hQγ.subset hb)
    rw [hw]
    exact replicate_top_infix
  by_cases hlow : ∃ c ∈ lyndonDivisors α n, c < γ
  · -- `γ` has a predecessor `γ'`, which ends with enough tops
    obtain ⟨γ', hγ', hlt, hmax⟩ := Finset.exists_next_left hlow
    have hnext : ∀ u ∈ lyndonDivisors α n, γ' < u → γ ≤ u := fun u hu h ↦
      not_lt.mp fun h' ↦ not_lt_of_ge (hmax u hu h') h
    obtain ⟨A, hA⟩ := replicate_top_suffix_of_prefix_neck hγ hγ' hlt hnext hQγ
      fun h ↦ hlt.not_ge (hmin γ' hγ' h)
    rw [show n - Q.length = r by omega] at hA
    obtain ⟨B, hB⟩ := hQγ.trans (neck_prefix_fkmTail hγ hγtop)
    have hinf : replicate r ⊤ ++ Q <:+: fkmTail n γ' :=
      ⟨A, B, by rw [fkmTail_eq_append hγ' hlt hnext, ← hA, ← hB]; simp⟩
    exact hinf.trans ((fkmTail_suffix γ').isInfix.trans (suffix_append _ _).isInfix)
  · -- `γ` is the least Lyndon word, so its tail is the whole word
    have hT : fkmTail n γ = fkmWord α n := by
      unfold fkmTail
      rw [fkmWord_eq, Finset.filter_true_of_mem fun u hu ↦ not_lt.mp fun h ↦ hlow ⟨u, hu, h⟩]
    obtain ⟨B, hB⟩ := hQγ.trans (hT ▸ neck_prefix_fkmTail hγ hγtop)
    rw [hrep, ← hB]
    exact ⟨replicate (n - 1 - r) ⊤, B, by simp only [append_assoc]⟩

/-- Every word of length `n` occurs in `⊤ⁿ⁻¹` followed by the Fredricksen–Maiorana
word of order `n`. -/
theorem infix_replicate_top_append_fkmWord {w : List α} (hw : w.length = n) :
    w <:+: replicate (n - 1) ⊤ ++ fkmWord α n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [length_eq_zero_iff.mp hw]
    exact nil_infix
  have hw0 : w ≠ [] := by
    rintro rfl
    exact hn hw.symm
  have hinfW : ∀ v, v <:+: fkmWord α n → v <:+: replicate (n - 1) ⊤ ++ fkmWord α n :=
    fun v hv ↦ hv.trans (suffix_append _ _).isInfix
  obtain ⟨ℓ, s, hL, hdvd, hs, hwℓ⟩ := exists_isLyndon_rotate_flatten_replicate hw0
  rw [hw] at hdvd hwℓ
  have hℓ : ℓ ∈ lyndonDivisors α n := (mem_lyndonDivisors hn).mpr ⟨hL, hdvd⟩
  rw [← neck_eq] at hwℓ
  by_cases hℓtop : ℓ = [⊤]
  · subst hℓtop
    rw [neck_top, rotate_replicate] at hwℓ
    rw [hwℓ]
    exact replicate_top_infix
  obtain ⟨P, x, j, hx, h⟩ := exists_neck_eq hℓ hℓtop
  obtain ⟨hj, hsuf⟩ := lt_length_and_suffix hℓ hx h
  have hNlen := length_neck hdvd
  have hpn : ℓ.length ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  rcases Nat.lt_or_ge s (ℓ.length - j) with hsj | hsj
  · -- the rotation point lies before the trailing tops of `ℓ`
    rw [rotate_eq_drop_append_take (by omega : s ≤ (neck n ℓ).length)] at hwℓ
    have hT := neck_append_take_prefix_fkmTail hℓ hx h
    obtain ⟨t, ht⟩ := take_prefix_take_left (l := neck n ℓ) (show s ≤ ℓ.length - j - 1 by omega)
    refine hinfW _ (IsInfix.trans ?_ (hT.isInfix.trans (fkmTail_suffix ℓ).isInfix))
    rw [hwℓ]
    refine ⟨(neck n ℓ).take s, t, ?_⟩
    rw [← ht]
    simp only [append_assoc]
    rw [← append_assoc, take_append_drop]
  · -- the word is `⊤ʳ` followed by a prefix of the necklace
    obtain ⟨Q, hQ, hrot⟩ := exists_rotate_neck_eq hpn hsuf hsj hs
    have hr : ℓ.length - s + Q.length = n := by
      have := congrArg length hrot
      rw [length_rotate, length_neck hdvd, length_append, length_replicate] at this
      omega
    rw [hwℓ, hrot]
    exact replicate_append_infix hℓ hQ hr

/-- Every word of length `n ≠ 0` is a cyclic factor of the Fredricksen–Maiorana word of
order `n`. -/
theorem exists_getElem?_fkmWord_eq (hn : n ≠ 0) {w : List α}
    (hw : w.length = n) : ∃ i < (fkmWord α n).length, ∀ j < w.length,
      (fkmWord α n)[(i + j) % (fkmWord α n).length]? = w[j]? := by
  rcases subsingleton_or_nontrivial α with hα | hα
  · -- over a one-letter alphabet any position of the nonempty word will do
    have hpos := length_fkmWord_pos (α := α) hn
    refine ⟨0, hpos, fun j hj ↦ ?_⟩
    rw [getElem?_eq_getElem (Nat.mod_lt _ hpos), getElem?_eq_getElem hj]
    exact congrArg some (Subsingleton.elim _ _)
  have hsuf := replicate_top_suffix_fkmWord (α := α) (n := n)
  obtain ⟨pre, post, h⟩ := infix_replicate_top_append_fkmWord (α := α) hw
  set W := fkmWord α n
  have hN : n ≤ W.length := by simpa using hsuf.length_le
  have hdrop : replicate (n - 1) (⊤ : α) = W.drop (W.length - (n - 1)) := by
    have h₁ : replicate (n - 1) (⊤ : α) <:+ W := by
      refine IsSuffix.trans ⟨replicate 1 ⊤, ?_⟩ hsuf
      rw [replicate_append_replicate, show 1 + (n - 1) = n by omega]
    have := suffix_iff_eq_drop.mp h₁
    rwa [length_replicate] at this
  rw [hdrop] at h
  refine ⟨(W.length - (n - 1) + pre.length) % W.length, Nat.mod_lt _ (by omega),
    fun j hj ↦ ?_⟩
  have ht : pre.length + j < (n - 1) + W.length := by
    have := congrArg length h
    simp only [length_append, length_drop] at this
    omega
  rw [Nat.mod_add_mod, add_assoc, ← getElem?_drop_append_self (by omega) ht, ← h,
    getElem?_append_left (by simp only [length_append]; omega),
    getElem?_append_right (by omega), Nat.add_sub_cancel_left]

end OrderTop

end FredricksenMaiorana

end List

namespace TauCeti

open List

/-- **The Fredricksen–Maiorana theorem.** For `n ≥ 1` the Fredricksen–Maiorana word of order
`n` on `k` letters has length `kⁿ` and is a de Bruijn sequence of order `n`. -/
theorem isDeBruijn_fkmWord (k n : ℕ) (hn : 1 ≤ n) :
    ∃ h : (fkmWord (Fin k) n).length = k ^ n,
      IsDeBruijn k n (fun i ↦ (fkmWord (Fin k) n).get (Fin.cast h.symm i)) := by
  have hlen : (fkmWord (Fin k) n).length = k ^ n := by
    rw [length_fkmWord (by omega), Fintype.card_fin]
  refine ⟨hlen, isDeBruijn_of_forall_exists fun u ↦ ?_⟩
  rcases k with _ | k
  · exact (u ⟨0, hn⟩).elim0
  obtain ⟨i, hi, h⟩ := exists_getElem?_fkmWord_eq (α := Fin (k + 1)) (by omega)
    (length_ofFn (f := u))
  refine ⟨⟨i, hlen ▸ hi⟩, fun j ↦ ?_⟩
  have h₁ : (fkmWord (Fin (k + 1)) n)[(i + j) % (fkmWord (Fin (k + 1)) n).length]? =
      some (u j) := by
    simpa using h j (by simp)
  obtain ⟨_, hx⟩ := List.getElem?_eq_some_iff.mp h₁
  simp only [get_eq_getElem, Fin.val_cast]
  convert hx using 3
  rw [hlen]

-- The roadmap's classical definition of the Fredricksen–Maiorana word on `Fin k` is `fkmWord`.
example (k n : ℕ) :
    (open Classical in (((n.divisors.biUnion fun d ↦
      (Finset.univ : Finset (Fin d → Fin k)).image List.ofFn).filter IsLyndon).sort
        (· ≤ ·)).flatten) = fkmWord (Fin k) n := by
  rw [fkmWord_eq]
  unfold lyndonDivisors
  congr

end TauCeti
