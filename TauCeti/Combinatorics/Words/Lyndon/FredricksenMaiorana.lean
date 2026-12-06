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
import TauCeti.Data.List.Lex

/-!
# The Fredricksen–Maiorana word

The Fredricksen–Maiorana word of order `n` on a finite linearly ordered alphabet `α` is the
concatenation, in increasing lexicographic order, of the Lyndon words on `α` whose length
divides `n`. We prove that it has length `|α|ⁿ` and that every word of length `n` occurs in it
as a cyclic factor, so that over `Fin k` it is a de Bruijn sequence of order `n`.

## Main definitions

* `List.lyndonDivisors α n`: the Lyndon words on `α` whose length divides `n`.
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
letters. The word ends with `⊤ⁿ`. A word of length `n` is a rotation of a necklace; it is found
either inside the necklace followed by its beginning, or as the tail `⊤ʳ` of the Lyndon word
just before the least Lyndon word whose necklace begins with the rest of the word. Counting
positions against words gives uniqueness.

## References

* Joe Sawada, Aaron Williams and Dennis Wong, *Generalizing the classic greedy and necklace
  constructions of de Bruijn sequences and universal cycles*, Electronic Journal of
  Combinatorics 23(1) (2016), #P1.24, Section 4, Lemmas 4–9 and Theorem 4 (pp. 12–15).
-/

public section

namespace List

/-! ### Powers of words -/

section Power

variable {α : Type*}

/-- Two prefixes of the same length of powers of a word are equal. -/
theorem take_flatten_replicate_eq {ℓ : List α} {a b m : ℕ} (ha : m ≤ a * ℓ.length)
    (hb : m ≤ b * ℓ.length) :
    (replicate a ℓ).flatten.take m = (replicate b ℓ).flatten.take m := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (by omega)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [replicate_add, flatten_append, take_append_of_le_length (by simpa using ha)]

/-- The prefix of length `e |ℓ| + r` of a power of `ℓ` with more than `e` factors, `r < |ℓ|`. -/
theorem take_flatten_replicate {ℓ : List α} {q e r : ℕ} (he : e < q) (hr : r < ℓ.length) :
    (replicate q ℓ).flatten.take (e * ℓ.length + r) = (replicate e ℓ).flatten ++ ℓ.take r := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt he
  rw [show e + c + 1 = e + (c + 1) by omega, replicate_add, flatten_append, replicate_succ,
    flatten_cons, take_append, take_of_length_le (by simp), take_append]
  simp [hr.le]

/-- The letter at position `e |ℓ| + r` of a power of `ℓ` with more than `e` factors. -/
theorem getElem_flatten_replicate {ℓ : List α} {q e r : ℕ} (hr : r < ℓ.length)
    (h : e * ℓ.length + r < (replicate q ℓ).flatten.length) :
    (replicate q ℓ).flatten[e * ℓ.length + r] = ℓ[r] := by
  have he : e < q := by
    have hlen : (replicate q ℓ).flatten.length = q * ℓ.length := by simp
    rw [hlen] at h
    by_contra hqe
    have := Nat.mul_le_mul_right ℓ.length (not_lt.mp hqe)
    omega
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt he
  simp only [show e + c + 1 = e + (c + 1) by omega, replicate_add, flatten_append,
    replicate_succ, flatten_cons]
  rw [getElem_append_right (by simp), getElem_append_left (by simp [hr])]
  simp

/-- The power `ℓ ^ (n / |ℓ|)` of `ℓ` of length `n`: for a Lyndon word `ℓ` with `|ℓ| ∣ n`, the
necklace with primitive root `ℓ`. -/
private def neck (n : ℕ) (ℓ : List α) : List α :=
  (replicate (n / ℓ.length) ℓ).flatten

private theorem length_neck {n : ℕ} {ℓ : List α} (hℓ : ℓ.length ∣ n) : (neck n ℓ).length = n := by
  simp [neck, Nat.div_mul_cancel hℓ]

private theorem neck_of_length_eq {n : ℕ} {ℓ : List α} (hℓ : ℓ.length = n) (hn : n ≠ 0) :
    neck n ℓ = ℓ := by
  subst hℓ
  simp [neck, Nat.div_self (Nat.pos_of_ne_zero hn)]

private theorem suffix_neck {n : ℕ} {ℓ : List α} (hℓ : ℓ.length ∣ n) (hn : n ≠ 0) (hℓ₀ : ℓ ≠ []) :
    ℓ <:+ neck n ℓ := by
  obtain ⟨q, hq⟩ : ∃ q, n / ℓ.length = q + 1 :=
    ⟨n / ℓ.length - 1, by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hℓ) (length_pos_iff.mpr hℓ₀)
      omega⟩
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
  have hN : neck n ℓ = (replicate q ℓ).flatten := rfl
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

/-- No word of length at most `m` exceeds the word `⊤ᵐ`. -/
theorem not_replicate_top_lt {B : List α} {m : ℕ} (h : B.length ≤ m) :
    ¬replicate m ⊤ < B := by
  induction B generalizing m with
  | nil => exact not_lt_nil _
  | cons a B ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at h; omega⟩
    rw [replicate_succ, cons_lt_cons_iff]
    rintro (ha | ⟨rfl, hB⟩)
    · exact not_lt_of_ge le_top ha
    · exact ih (by simpa using h) hB

/-- A word is at most the word `⊤ᵐ` of at least its length. -/
theorem le_replicate_top {B : List α} {m : ℕ} (h : B.length ≤ m) : B ≤ replicate m ⊤ :=
  not_lt.mp (not_replicate_top_lt h)

/-- A word larger than `⊤ᵐ` is longer than `m` and begins with `⊤ᵐ`. -/
theorem replicate_top_prefix_of_lt {B : List α} {m : ℕ} (h : replicate m ⊤ < B) :
    m < B.length ∧ replicate m ⊤ <+: B := by
  have hm : m < B.length := by
    by_contra hB
    exact not_replicate_top_lt (not_lt.mp hB) h
  refine ⟨hm, ?_⟩
  have hle : B.take m ≤ replicate m ⊤ := le_replicate_top (by simp)
  rcases hle.lt_or_eq with hlt | heq
  · exfalso
    have := take_append_lt_of_lt_of_length_le (i := m) hlt (by simp) (by simp; omega)
      (B.drop m)
    rw [take_take, min_self, take_append_drop] at this
    exact lt_asymm h this
  · exact heq ▸ take_prefix m B

/-- A Lyndon word other than `[⊤]` begins with a letter smaller than `⊤`. -/
theorem IsLyndon.getElem_zero_lt_top {w : List α} (hw : w.IsLyndon) (hne : w ≠ [⊤]) :
    w[0]'(length_pos_iff.mpr hw.ne_nil) < ⊤ := by
  obtain _ | ⟨a, t⟩ := w
  · exact absurd rfl hw.ne_nil
  refine (le_top : a ≤ ⊤).lt_of_ne fun ha ↦ ?_
  subst ha
  obtain _ | ⟨b, t'⟩ := t
  · exact hne rfl
  have h := hw.lt_drop (i := (⊤ :: b :: t').length - 1) (by simp) (by simp)
  obtain ⟨c, hc⟩ : ∃ c, (⊤ :: b :: t').drop ((⊤ :: b :: t').length - 1) = [c] :=
    ⟨_, drop_length_sub_one (by simp)⟩
  rw [hc, cons_lt_cons_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact not_lt_of_ge le_top h
  · exact not_lt_nil _ h

/-- Appending `⊤` to a Lyndon word other than `[⊤]` gives a Lyndon word. -/
theorem IsLyndon.append_top {v : List α} (hv : v.IsLyndon) (hne : v ≠ [⊤]) :
    (v ++ [⊤]).IsLyndon := by
  simpa using hv.flatten_replicate_append_take_append_singleton 1
    (i := 0) (length_pos_iff.mpr hv.ne_nil) (hv.getElem_zero_lt_top hne)

/-- Appending any number of `⊤`s to a Lyndon word other than `[⊤]` gives a Lyndon word. -/
theorem IsLyndon.append_replicate_top {v : List α} (hv : v.IsLyndon) (hne : v ≠ [⊤]) (j : ℕ) :
    (v ++ replicate j ⊤).IsLyndon := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [replicate_succ', ← append_assoc]
    refine ih.append_top fun h ↦ ?_
    rcases j with _ | j
    · exact hne (by simpa using h)
    · have hlen := congrArg length h
      have hv₀ := length_pos_iff.mpr hv.ne_nil
      simp at hlen
      omega

/-- A word containing a letter other than `⊤` is `P ++ x :: ⊤ʲ` with `x < ⊤`. -/
theorem exists_eq_append_cons_replicate_top {l : List α} (h : ∃ a ∈ l, a ≠ ⊤) :
    ∃ P x j, x < ⊤ ∧ l = P ++ x :: replicate j ⊤ := by
  induction l using reverseRecOn with
  | nil => simp at h
  | append_singleton l b ih =>
    by_cases hb : b = ⊤
    · subst hb
      obtain ⟨P, x, j, hx, rfl⟩ := ih (by simpa using h)
      exact ⟨P, x, j + 1, hx, by simp [replicate_succ']⟩
    · exact ⟨l, b, 0, lt_top_iff_ne_top.mpr hb, by simp⟩

/-- **The sandwich lemma.** A word of the same length strictly between `P x ⊤ʲ` and `P ⊤ʲ⁺¹`
begins with `P` followed by a letter larger than `x`. -/
theorem exists_eq_append_cons_of_lt_of_le {P B : List α} {x : α} {j : ℕ}
    (hB : B.length = P.length + (j + 1))
    (hlt : P ++ x :: replicate j ⊤ < B) (hle : B ≤ P ++ replicate (j + 1) ⊤) :
    ∃ y R, x < y ∧ B = P ++ y :: R := by
  obtain ⟨B₁, B₂, rfl, hB₁⟩ : ∃ B₁ B₂, B = B₁ ++ B₂ ∧ B₁.length = P.length :=
    ⟨B.take P.length, B.drop P.length, (take_append_drop _ _).symm, by simp [hB]⟩
  obtain _ | ⟨y, R⟩ := B₂
  · simp [hB₁] at hB
  rw [← not_lt, append_lt_append_iff_of_length_eq hB₁.symm, replicate_succ,
    cons_lt_cons_iff] at hle
  rw [append_lt_append_iff_of_length_eq hB₁.symm] at hlt
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · exact absurd (Or.inl hlt) hle
  rw [cons_lt_cons_iff] at hlt
  rcases hlt with hxy | ⟨rfl, hR⟩
  · exact ⟨y, R, hxy, rfl⟩
  · exfalso
    simp only [length_append, length_cons] at hB
    exact not_replicate_top_lt (by omega) hR

/-- Rotating the necklace of `ℓ`, which ends with `⊤ʲ`, at a position `s` among the last `j`
letters of `ℓ` gives `⊤^(|ℓ| - s)` followed by a prefix of the necklace. -/
private theorem exists_rotate_neck_eq {n j s : ℕ} {ℓ : List α} (hpn : ℓ.length ≤ n)
    (hsuf : replicate j ⊤ <:+ ℓ) (hsj : ℓ.length - j ≤ s) (hs : s < ℓ.length) :
    ∃ Q, Q <+: neck n ℓ ∧ (neck n ℓ).rotate s = replicate (ℓ.length - s) ⊤ ++ Q := by
  obtain ⟨e, he⟩ : ∃ e, n / ℓ.length = e + 1 :=
    ⟨n / ℓ.length - 1, by
      have := Nat.div_pos hpn (by omega : 0 < ℓ.length)
      omega⟩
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

end OrderTop

/-! ### Sorted finsets -/

section SortedFinset

variable {β : Type*} [LinearOrder β]

/-- Sorting a finset splits it at any element. -/
private theorem sort_eq_sort_filter_lt_append (T : Finset β) (a : β) :
    T.sort = (T.filter (· < a)).sort ++ (T.filter (a ≤ ·)).sort := by
  refine (Finset.sortedLT_sort T).eq_of_mem_iff ?_ fun x ↦ ?_
  · refine sortedLT_append.mpr ⟨Finset.sortedLT_sort _, Finset.sortedLT_sort _,
      fun x hx y hy ↦ ?_⟩
    simp only [Finset.mem_sort, Finset.mem_filter] at hx hy
    exact hx.2.trans_le hy.2
  · simp only [Finset.mem_sort, mem_append, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_or_ge x a with h | h
      exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx

/-- The sorted elements at least `a ∈ T` are `a` followed by those larger than `a`. -/
private theorem sort_filter_le_eq_cons (T : Finset β) {a : β} (ha : a ∈ T) :
    (T.filter (a ≤ ·)).sort = a :: (T.filter (a < ·)).sort := by
  have : T.filter (a ≤ ·) = insert a (T.filter (a < ·)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hc, hac⟩
      rcases hac.lt_or_eq with h | rfl
      exacts [Or.inr ⟨hc, h⟩, Or.inl rfl]
    · rintro (rfl | ⟨hc, hac⟩)
      exacts [⟨ha, le_rfl⟩, ⟨hc, hac.le⟩]
  rw [this, Finset.sort_insert]
  · exact fun c hc ↦ (Finset.mem_filter.mp hc).2.le
  · exact fun h ↦ lt_irrefl a (Finset.mem_filter.mp h).2

/-- The elements larger than `a` are those at least its successor `b`. -/
private theorem filter_lt_eq_filter_le (T : Finset β) {a b : β} (hab : a < b)
    (hnext : ∀ c ∈ T, a < c → b ≤ c) : T.filter (a < ·) = T.filter (b ≤ ·) := by
  ext c
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, hnext c hc h⟩, fun ⟨hc, h⟩ ↦ ⟨hc, hab.trans_le h⟩⟩

end SortedFinset

/-! ### The Fredricksen–Maiorana word -/

section FredricksenMaiorana

variable {α : Type*} [LinearOrder α] [Fintype α]

variable (α) in
/-- The Lyndon words on `α` whose length divides `n`. -/
def lyndonDivisors (n : ℕ) : Finset (List α) :=
  (n.divisors.biUnion fun d ↦ (Finset.univ : Finset (Fin d → α)).image ofFn).filter IsLyndon

/-- For `n ≠ 0`, the elements of `lyndonDivisors α n` are the Lyndon words whose length
divides `n`. -/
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
/-- The Fredricksen–Maiorana word of order `n` on the alphabet `α`: the concatenation, in
increasing lexicographic order, of the Lyndon words on `α` whose length divides `n`. -/
def fkmWord (n : ℕ) : List α :=
  (lyndonDivisors α n).sort.flatten

/-- The part of the Fredricksen–Maiorana word from the block of `ℓ` on. -/
private def fkmTail (n : ℕ) (ℓ : List α) : List α :=
  ((lyndonDivisors α n).filter (ℓ ≤ ·)).sort.flatten

variable {n : ℕ}

private theorem fkmTail_suffix (ℓ : List α) : fkmTail n ℓ <:+ fkmWord α n := by
  unfold fkmTail fkmWord
  rw [sort_eq_sort_filter_lt_append (lyndonDivisors α n) ℓ, flatten_append]
  exact suffix_append _ _

private theorem fkmTail_eq_append {ℓ ℓ' : List α} (hℓ : ℓ ∈ lyndonDivisors α n) (hlt : ℓ < ℓ')
    (hnext : ∀ u ∈ lyndonDivisors α n, ℓ < u → ℓ' ≤ u) :
    fkmTail n ℓ = ℓ ++ fkmTail n ℓ' := by
  unfold fkmTail
  rw [sort_filter_le_eq_cons _ hℓ, filter_lt_eq_filter_le _ hlt hnext, flatten_cons]

private theorem prefix_fkmTail {ℓ : List α} (hℓ : ℓ ∈ lyndonDivisors α n) :
    ℓ <+: fkmTail n ℓ := by
  unfold fkmTail
  rw [sort_filter_le_eq_cons _ hℓ, flatten_cons]
  exact prefix_append _ _

/-- `lyndonDivisors α 0` is empty. -/
private theorem ne_zero_of_mem_lyndonDivisors {ℓ : List α} (hℓ : ℓ ∈ lyndonDivisors α n) :
    n ≠ 0 := by
  rintro rfl
  simp [lyndonDivisors] at hℓ

private theorem neck_lt_neck_iff {ℓ u : List α} (hℓ : ℓ ∈ lyndonDivisors α n)
    (hu : u ∈ lyndonDivisors α n) : neck n ℓ < neck n u ↔ ℓ < u := by
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  rw [mem_lyndonDivisors hn] at hℓ hu
  exact hℓ.1.flatten_replicate_div_length_lt_iff hu.1 hn hℓ.2 hu.2

/-- The Fredricksen–Maiorana word of order `n ≠ 0` has length `|α|ⁿ`. -/
theorem length_fkmWord (hn : n ≠ 0) : (fkmWord α n).length = Fintype.card α ^ n := by
  have hsum : (fkmWord α n).length = ∑ ℓ ∈ lyndonDivisors α n, ℓ.length := by
    rw [fkmWord, length_flatten, Finset.sum_eq_multiset_sum,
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
  have hlen := length_neck hℓ.2
  rw [h] at hlen
  simp only [length_append, length_cons, length_replicate] at hlen
  set m := P.length
  have hqp : n / ℓ.length * ℓ.length = n := Nat.div_mul_cancel hℓ.2
  have he : m / ℓ.length < n / ℓ.length :=
    (Nat.div_lt_iff_lt_mul hp).mpr (by rw [hqp]; omega)
  have hr : m % ℓ.length < ℓ.length := Nat.mod_lt _ hp
  have hm : m / ℓ.length * ℓ.length + m % ℓ.length = m := Nat.div_add_mod' m ℓ.length
  have h' : (replicate (n / ℓ.length) ℓ).flatten = P ++ x :: replicate j ⊤ := h
  have hP : P = (replicate (m / ℓ.length) ℓ).flatten ++ ℓ.take (m % ℓ.length) := by
    rw [← take_flatten_replicate he hr, hm, h']
    simp [m]
  have hx : ℓ[m % ℓ.length] = x := by
    have hlt : m / ℓ.length * ℓ.length + m % ℓ.length <
        (replicate (n / ℓ.length) ℓ).flatten.length := by
      change _ < (neck n ℓ).length
      rw [length_neck hℓ.2]
      omega
    have k₁ := getElem?_eq_getElem hlt
    rw [getElem_flatten_replicate hr hlt, hm, h'] at k₁
    simpa [m] using k₁.symm
  have := hℓ.1.flatten_replicate_append_take_append_singleton (m / ℓ.length) hr (hx ▸ hxy)
  rwa [← append_assoc, ← hP] at this

/-- The tail from the block of the largest Lyndon word `[⊤]` is `[⊤]`. -/
private theorem fkmTail_top (hn : n ≠ 0) : fkmTail n [(⊤ : α)] = [⊤] := by
  unfold fkmTail
  rw [sort_filter_le_eq_cons _ (top_mem_lyndonDivisors hn)]
  simpa using fun (u : List α) (hu : u ∈ lyndonDivisors α n) (h : [⊤] < u) ↦
    (absurd h (not_lt.mpr (le_top_of_mem hu)) : u = [])

/-- **(c1) The necklace after a given one.** If the necklace of `ℓ` is `P x ⊤ʲ` and `ℓ'` is
the next Lyndon word after `ℓ`, then the necklace of `ℓ'` is `P y R` with `y > x`. -/
private theorem exists_neck_succ_eq {ℓ ℓ' P : List α} {x : α} {j : ℕ}
    (hℓ : ℓ ∈ lyndonDivisors α n) (hℓ' : ℓ' ∈ lyndonDivisors α n) (hlt : ℓ < ℓ')
    (hnext : ∀ u ∈ lyndonDivisors α n, ℓ < u → ℓ' ≤ u)
    (hx : x < ⊤) (h : neck n ℓ = P ++ x :: replicate j ⊤) :
    ∃ y R, x < y ∧ neck n ℓ' = P ++ y :: R := by
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  have hlen : P.length + (j + 1) = n := by
    have := length_neck ((mem_lyndonDivisors hn).mp hℓ).2
    rw [h] at this
    simpa using this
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
        simpa [replicate_succ] using hPtop.append_replicate_top hne j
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

/-- **(c2)** The Lyndon word after one of length smaller than `n` has length `n`. -/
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
  have hlen : P.length + (j + 1) = n := by
    have := length_neck hdvd
    rw [h] at this
    simpa using this
  have h2p : 2 * ℓ.length ≤ n :=
    not_lt.mp fun h ↦ hℓn.ne' (Nat.eq_of_dvd_of_lt_two_mul hn hdvd h)
  by_contra hne'
  have h2p' : 2 * ℓ'.length ≤ n :=
    not_lt.mp fun h ↦ hne' (Nat.eq_of_dvd_of_lt_two_mul hn hdvd' h).symm
  have hp' := length_pos_iff.mpr hL'.ne_nil
  -- `B = P y` is a Lyndon prefix of the necklace of `ℓ'` longer than `|ℓ'|`, so it is bordered
  have hBpre : P ++ [y] <+: (replicate (n / ℓ'.length) ℓ').flatten := by
    change _ <+: neck n ℓ'
    rw [h']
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

/-- **(c3)** The tail from the block of `ℓ ≠ [⊤]` begins with the necklace of `ℓ`. -/
private theorem neck_prefix_fkmTail {ℓ : List α} (hℓ : ℓ ∈ lyndonDivisors α n)
    (hne : ℓ ≠ [⊤]) : neck n ℓ <+: fkmTail n ℓ := by
  have hn := ne_zero_of_mem_lyndonDivisors hℓ
  obtain ⟨hL, hdvd⟩ := (mem_lyndonDivisors hn).mp hℓ
  rcases (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd).eq_or_lt with hℓn | hℓn
  · rw [neck_of_length_eq hℓn hn]
    exact prefix_fkmTail hℓ
  obtain ⟨ℓ', hℓ', hlt, hnext⟩ := Finset.exists_next_right
    ⟨[⊤], top_mem_lyndonDivisors hn, lt_of_le_of_ne (le_top_of_mem hℓ) hne⟩
  have hℓ'n := length_succ_eq hℓ hℓ' hlt hnext hℓn
  obtain ⟨P, x, j, hx, h⟩ := exists_neck_eq hℓ hne
  obtain ⟨y, R, -, h'⟩ := exists_neck_succ_eq hℓ hℓ' hlt hnext hx h
  obtain ⟨hj, -⟩ := lt_length_and_suffix hℓ hx h
  rw [neck_of_length_eq hℓ'n hn] at h'
  have hlen : P.length + (j + 1) = n := by
    have := length_neck hdvd
    rw [h] at this
    simpa using this
  obtain ⟨e, he⟩ : ∃ e, n / ℓ.length = e + 1 :=
    ⟨n / ℓ.length - 1, by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
        (length_pos_iff.mpr hL.ne_nil)
      omega⟩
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

/-- **(c4)** The tail from the block of `ℓ`, whose necklace is `α = P x ⊤ʲ`, begins with `α`
followed by the first `|ℓ| - j - 1` letters of `α`. -/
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
  obtain ⟨ℓ', hℓ', hlt, hnext⟩ := Finset.exists_next_right
    ⟨[⊤], top_mem_lyndonDivisors hn, lt_of_le_of_ne (le_top_of_mem hℓ) hne⟩
  obtain ⟨y, R, -, h'⟩ := exists_neck_succ_eq hℓ hℓ' hlt hnext hx h
  have hlen : P.length + (j + 1) = n := by
    have := length_neck hdvd
    rw [h] at this
    simpa using this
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

/-- **(c5)** The Fredricksen–Maiorana word ends with `⊤ⁿ`. -/
private theorem replicate_top_suffix_fkmWord [Nontrivial α] :
    replicate n ⊤ <:+ fkmWord α n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact nil_suffix
  obtain ⟨c, -, hc, hcmax⟩ := Finset.exists_next_left (s := Finset.univ) (x := (⊤ : α))
    (let ⟨a, ha⟩ := exists_ne (⊤ : α); ⟨a, Finset.mem_univ _, lt_top_iff_ne_top.mpr ha⟩)
  have hvL : (c :: replicate (n - 1) ⊤).IsLyndon := by
    simpa using (isLyndon_singleton c).append_replicate_top (by simp [hc.ne]) (n - 1)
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
  obtain ⟨ℓ', hℓ', hlt, hnext⟩ := Finset.exists_next_right
    ⟨[⊤], top_mem_lyndonDivisors hn, lt_of_le_of_ne (le_top_of_mem hv) (by simp [hc.ne])⟩
  have hT := fkmTail_eq_append hv hlt hnext
  rw [habove ℓ' hℓ' hlt, fkmTail_top hn] at hT
  have hsuf := fkmTail_suffix (n := n) (c :: replicate (n - 1) ⊤)
  rw [hT] at hsuf
  have e : c :: replicate (n - 1) ⊤ ++ [⊤] = [c] ++ replicate n ⊤ := by
    rw [cons_append, ← replicate_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    rfl
  exact IsSuffix.trans ⟨[c], e.symm⟩ hsuf

/-- The word `⊤ⁿ` occurs in `⊤ⁿ⁻¹` followed by the Fredricksen–Maiorana word. -/
private theorem replicate_top_infix :
    replicate n ⊤ <:+: replicate (n - 1) ⊤ ++ fkmWord α n := by
  rcases subsingleton_or_nontrivial α with hα | hα
  · rcases eq_or_ne n 0 with rfl | hn
    · exact nil_infix
    -- over a one-letter alphabet every word is a power of `⊤`, and the word is nonempty
    have h₁ := fkmTail_suffix (n := n) [(⊤ : α)]
    rw [fkmTail_top hn] at h₁
    have hW := h₁.length_le
    rw [length_singleton] at hW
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
  have hlen' : P'.length + (j' + 1) = n := by
    have := length_neck ((mem_lyndonDivisors hn).mp hγ').2
    rw [h'] at this
    simpa using this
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
      unfold fkmTail fkmWord
      rw [Finset.filter_true_of_mem fun u hu ↦ not_lt.mp fun h ↦ hlow ⟨u, hu, h⟩]
    obtain ⟨B, hB⟩ := hQγ.trans (hT ▸ neck_prefix_fkmTail hγ hγtop)
    rw [hrep, ← hB]
    exact ⟨replicate (n - 1 - r) ⊤, B, by simp only [append_assoc]⟩

/-- **(d)** Every word of length `n` occurs in `⊤ⁿ⁻¹` followed by the Fredricksen–Maiorana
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
  change w = (neck n ℓ).rotate s at hwℓ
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

/-- The cyclic word `W` read from position `|W| - m` on. -/
private theorem getElem?_drop_append_self {β : Type*} {W : List β} {m t : ℕ}
    (hm : m ≤ W.length) (ht : t < m + W.length) :
    (W.drop (W.length - m) ++ W)[t]? = W[(W.length - m + t) % W.length]? := by
  rcases Nat.lt_or_ge t m with h | h
  · rw [getElem?_append_left (by simp only [length_drop]; omega), getElem?_drop,
      Nat.mod_eq_of_lt (by omega)]
  · rw [getElem?_append_right (by simp only [length_drop]; omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), length_drop,
      show t - (W.length - (W.length - m)) = W.length - m + t - W.length by omega]

/-- Every word of length `n ≠ 0` is a cyclic factor of the Fredricksen–Maiorana word of
order `n`. -/
theorem exists_getElem?_fkmWord_eq (hn : n ≠ 0) {w : List α}
    (hw : w.length = n) : ∃ i < (fkmWord α n).length, ∀ j < w.length,
      (fkmWord α n)[(i + j) % (fkmWord α n).length]? = w[j]? := by
  rcases subsingleton_or_nontrivial α with hα | hα
  · -- over a one-letter alphabet any position of the nonempty word will do
    have h₁ := fkmTail_suffix (n := n) [(⊤ : α)]
    rw [fkmTail_top hn] at h₁
    have hpos := h₁.length_le
    rw [length_singleton] at hpos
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
  unfold fkmWord lyndonDivisors
  congr

end TauCeti
