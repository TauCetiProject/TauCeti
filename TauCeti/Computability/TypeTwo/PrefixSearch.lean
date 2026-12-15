/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Code
public import TauCeti.Computability.TypeTwo.Basic
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Staged.Search

/-!
# The prefix-search program

One oracle program `e` reads an advice stream `p` and an input stream `x` through the joined
oracle `join p x`. On input `n` it looks along the prefixes of `x` for the first one whose advice
entry `p (Nat.pair n (prefixCode x m))` is positive, and returns that entry minus one; it diverges
when every entry along the prefixes vanishes. The program is chosen once, for every advice stream
and every input.

The program searches over stages `k`. At stage `k` it sees the first `k` oracle answers, so the
input entries below `k / 2` and the advice entries at addresses below `k`. A primitive recursive
decoder walks the prefix lengths `m = 0, 1, …` on these answers: it returns the entry minus one at
the first visible prefix whose entry is positive, and stops with nothing at the first prefix that
is not yet visible. It never skips an undecided prefix, so whenever it answers, the answer belongs
to the least successful prefix; and once that prefix and the addresses below it are visible, every
later stage answers. Tau Ceti's `Code.exists_code_rfindOpt_answers` turns the decoder into one
program, whose value is the answer of the first stage that answers.

## Main results

* `TauCeti.TypeTwo.exists_prefixSearch`: one program returns the first positive advice entry along
  the prefixes of the input, minus one, and diverges when there is none.
-/

public section

open TauCeti.Oracle.Single

namespace TauCeti.TypeTwo

/-- The first `m` input entries, newest first, read from the odd addresses of a list of oracle
answers: the candidate for `PiNat.res x m`. -/
private def answerPrefix (L : List ℕ) : ℕ → List ℕ
  | 0 => []
  | m + 1 => L.getD (2 * m + 1) 0 :: answerPrefix L m

/-- The advice address of the `m`-th prefix read from a list of answers. -/
private def adviceAddress (n : ℕ) (L : List ℕ) (m : ℕ) : ℕ :=
  2 * Nat.pair n (Encodable.encode (answerPrefix L m))

/-- One step of the search: the test at prefix length `m`, given the result `rest` of the search
from `m + 1`. -/
private def searchStep (n k : ℕ) (L : List ℕ) (m : ℕ) (rest : Option ℕ) : Option ℕ :=
  if 2 * m ≤ k ∧ adviceAddress n L m < k then
    if 0 < L.getD (adviceAddress n L m) 0 then some (L.getD (adviceAddress n L m) 0 - 1) else rest
  else none

/-- The bounded prefix search on the first `k` answers `L`, from prefix length `m`, with `fuel`
steps: it returns the first positive visible entry minus one, and stops at the first prefix that is
not yet visible. -/
private def searchFrom (n k : ℕ) (L : List ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, m => searchStep n k L m (searchFrom n k L fuel (m + 1))

private theorem getD_map_range {O : ℕ → ℕ} {k j : ℕ} (hj : j < k) :
    ((List.range k).map O).getD j 0 = O j := by
  simp [List.getD_eq_getElem?_getD, hj]

private theorem answerPrefix_eq_res {L : List ℕ} {x : ℕ → ℕ} :
    ∀ {m}, (∀ i < m, L.getD (2 * i + 1) 0 = x i) → answerPrefix L m = PiNat.res x m
  | 0, _ => rfl
  | m + 1, h => by
    rw [answerPrefix, PiNat.res_succ, h m (by omega),
      answerPrefix_eq_res fun i hi => h i (by omega)]

variable {p x : ℕ → ℕ} {n k : ℕ}

/-- On the answers of `join p x`, a visible prefix has the advice address of its prefix code, and
the entry there is the advice entry. -/
private theorem adviceAddress_eq {m : ℕ} (hm : 2 * m ≤ k) :
    adviceAddress n ((List.range k).map (join p x)) m = 2 * Nat.pair n (prefixCode x m) := by
  rw [adviceAddress, prefixCode_def, answerPrefix_eq_res fun i hi => by
    rw [getD_map_range (by omega), join_two_mul_add_one]]

/-- **Soundness of the bounded search.** A result of the search from `m₀` on the answers of
`join p x` is the first positive entry at or after `m₀`, minus one. -/
private theorem searchFrom_sound :
    ∀ {fuel m₀ v}, searchFrom n k ((List.range k).map (join p x)) fuel m₀ = some v →
      ∃ m, m₀ ≤ m ∧ 0 < p (Nat.pair n (prefixCode x m)) ∧
        (∀ i, m₀ ≤ i → i < m → p (Nat.pair n (prefixCode x i)) = 0) ∧
        v = p (Nat.pair n (prefixCode x m)) - 1
  | 0, _, _, h => by simp [searchFrom] at h
  | fuel + 1, m₀, v, h => by
    rw [searchFrom, searchStep] at h
    split_ifs at h with hc hpos
    · rw [adviceAddress_eq hc.1] at hc hpos h
      rw [getD_map_range hc.2, join_two_mul] at hpos h
      exact ⟨m₀, le_rfl, hpos, fun i h1 h2 => absurd h2 (not_lt.2 h1), (Option.some.inj h).symm⟩
    · obtain ⟨m, hm, hpos', hzero, rfl⟩ := searchFrom_sound h
      rw [adviceAddress_eq hc.1, getD_map_range (by rw [← adviceAddress_eq hc.1]; exact hc.2),
        join_two_mul] at hpos
      refine ⟨m, by omega, hpos', fun i h1 h2 => ?_, rfl⟩
      rcases eq_or_lt_of_le h1 with rfl | h1
      · omega
      · exact hzero i h1 h2

/-- **Eventual success of the bounded search.** If the entry at prefix length `m` is the first
positive one, the search finds it once the prefix and the addresses up to `m` are visible. -/
private theorem searchFrom_eq_some {m : ℕ} (hpos : 0 < p (Nat.pair n (prefixCode x m)))
    (hzero : ∀ i < m, p (Nat.pair n (prefixCode x i)) = 0)
    (hA : ∀ i ≤ m, 2 * Nat.pair n (prefixCode x i) < k) :
    ∀ {fuel m₀}, m₀ ≤ m → m - m₀ < fuel →
      searchFrom n k ((List.range k).map (join p x)) fuel m₀ =
        some (p (Nat.pair n (prefixCode x m)) - 1)
  | 0, _, _, h => by omega
  | fuel + 1, m₀, h₀, hf => by
    -- the prefix code of length `m₀` is at least `m₀`, so its address bounds `2 * m₀`
    have h2 : 2 * m₀ ≤ k := by
      have := (PiNat.res_length x m₀).symm.trans_le (Encodable.length_le_encode (PiNat.res x m₀))
      have := Nat.right_le_pair n (prefixCode x m₀)
      have := hA m₀ h₀
      rw [prefixCode_def] at *
      omega
    rw [searchFrom, searchStep,
      ite_eq_left_of_eq_true _ _ (eq_true ⟨h2, by rw [adviceAddress_eq h2]; exact hA m₀ h₀⟩),
      adviceAddress_eq h2, getD_map_range (hA m₀ h₀), join_two_mul]
    rcases eq_or_lt_of_le h₀ with rfl | hlt
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
    · rw [hzero m₀ hlt, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl 0))]
      exact searchFrom_eq_some hpos hzero hA (by omega) (by omega)

/-- The search stage `k` of the prefix-search program: the bounded search on the first `k` answers.
-/
private def prefixSearchStep (q : ℕ × ℕ × List ℕ) : Option ℕ :=
  searchFrom q.1 q.2.1 q.2.2 (q.2.1 + 1) 0

/-- At each prefix length the first positive entry is unique. -/
private theorem eq_of_first_pos {E : ℕ → ℕ} {m m' : ℕ} (hm : 0 < E m) (hz : ∀ i < m, E i = 0)
    (hm' : 0 < E m') (hz' : ∀ i < m', E i = 0) : m = m' := by
  rcases lt_trichotomy m m' with h | h | h
  · exact absurd (hz' m h) hm.ne'
  · exact h
  · exact absurd (hz m' h) hm'.ne'

/-- **The unbounded search, correct.** If the entry at prefix length `m` is the first positive one,
the search over all stages returns it minus one. -/
private theorem rfindOpt_prefixSearchStep_eq_some {m : ℕ}
    (hpos : 0 < p (Nat.pair n (prefixCode x m)))
    (hzero : ∀ i < m, p (Nat.pair n (prefixCode x i)) = 0) :
    Nat.rfindOpt (fun k => prefixSearchStep (n, k, (List.range k).map (join p x))) =
      Part.some (p (Nat.pair n (prefixCode x m)) - 1) := by
  -- a stage that sees the prefix and all its addresses
  obtain ⟨K, hA⟩ : ∃ K, ∀ i ≤ m, 2 * Nat.pair n (prefixCode x i) < K := by
    refine ⟨∑ i ∈ Finset.range (m + 1), (2 * Nat.pair n (prefixCode x i) + 1), fun i hi => ?_⟩
    have := Finset.single_le_sum (f := fun i => 2 * Nat.pair n (prefixCode x i) + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : i < m + 1))
    omega
  have hK : prefixSearchStep (n, K, (List.range K).map (join p x)) =
      some (p (Nat.pair n (prefixCode x m)) - 1) :=
    searchFrom_eq_some hpos hzero hA (Nat.zero_le _) (by
      change m - 0 < K + 1
      have := hA m le_rfl
      have := (PiNat.res_length x m).symm.trans_le (Encodable.length_le_encode (PiNat.res x m))
      have := Nat.right_le_pair n (prefixCode x m)
      rw [prefixCode_def] at *
      omega)
  have ha : (Nat.rfindOpt fun k => prefixSearchStep (n, k, (List.range k).map (join p x))).Dom :=
    Nat.rfindOpt_dom.2 ⟨K, _, Option.mem_def.2 hK⟩
  refine Part.eq_some_iff.2 ?_
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.get_mem ha)
  obtain ⟨m', -, hpos', hzero', hv⟩ := searchFrom_sound hk
  obtain rfl := eq_of_first_pos (E := fun i => p (Nat.pair n (prefixCode x i))) hpos hzero hpos'
    fun i hi => hzero' i (Nat.zero_le _) hi
  exact hv ▸ Part.get_mem ha

/-- **The unbounded search diverges** when every entry along the prefixes vanishes. -/
private theorem rfindOpt_prefixSearchStep_eq_none (h : ∀ m, p (Nat.pair n (prefixCode x m)) = 0) :
    Nat.rfindOpt (fun k => prefixSearchStep (n, k, (List.range k).map (join p x))) = Part.none :=
  Part.eq_none_iff.2 fun a ha => by
    obtain ⟨k, hk⟩ := Nat.rfindOpt_spec ha
    obtain ⟨m, -, hpos, -⟩ := searchFrom_sound hk
    exact hpos.ne' (h m)

/-! ### Primitive recursiveness -/

private theorem answerPrefix_eq_map (L : List ℕ) :
    ∀ m, answerPrefix L m = (List.range m).reverse.map fun i => L.getD (2 * i + 1) 0
  | 0 => rfl
  | m + 1 => by
    rw [answerPrefix, answerPrefix_eq_map L m, List.range_succ, List.reverse_append]
    simp

private theorem primrec_answerPrefix : Primrec₂ answerPrefix :=
  (Primrec.list_map (Primrec.list_reverse.comp (Primrec.list_range.comp Primrec.snd))
    ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))).to₂).of_eq
    fun a => (answerPrefix_eq_map a.1 a.2).symm

private theorem primrec_adviceAddress :
    Primrec fun q : ℕ × List ℕ × ℕ => adviceAddress q.1 q.2.1 q.2.2 :=
  Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp Primrec.fst
    (Primrec.encode.comp (primrec_answerPrefix.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))))

private theorem searchFrom_succ (n k : ℕ) (L : List ℕ) (fuel m : ℕ) :
    searchFrom n k L (fuel + 1) m = searchStep n k L m (searchFrom n k L fuel (m + 1)) := by
  rw [searchFrom]

/-- The search run backwards from the last prefix length: stage `j` is the search from `k + 1 - j`
with `j` steps of fuel. -/
private def searchBack (n k : ℕ) (L : List ℕ) (j : ℕ) : Option ℕ :=
  Nat.rec none (fun j ih => searchStep n k L (k - j) ih) j

private theorem searchBack_succ (n k : ℕ) (L : List ℕ) (j : ℕ) :
    searchBack n k L (j + 1) = searchStep n k L (k - j) (searchBack n k L j) :=
  rfl

private theorem searchBack_eq (n k : ℕ) (L : List ℕ) :
    ∀ j ≤ k + 1, searchBack n k L j = searchFrom n k L j (k + 1 - j)
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := searchBack_eq n k L j (by omega)
    rw [searchBack_succ, ih, show k + 1 - (j + 1) = k - j by omega, searchFrom_succ,
      show k - j + 1 = k + 1 - j by omega]

private theorem prefixSearchStep_eq_searchBack (q : ℕ × ℕ × List ℕ) :
    prefixSearchStep q = searchBack q.1 q.2.1 q.2.2 (q.2.1 + 1) := by
  rw [searchBack_eq _ _ _ _ le_rfl, Nat.sub_self]
  rfl

private theorem primrec_searchStep :
    Primrec fun r : (ℕ × ℕ × List ℕ) × ℕ × Option ℕ =>
      searchStep r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2 := by
  have hn : Primrec fun r : (ℕ × ℕ × List ℕ) × ℕ × Option ℕ => r.1.1 := Primrec.fst.comp Primrec.fst
  have hk : Primrec fun r : (ℕ × ℕ × List ℕ) × ℕ × Option ℕ => r.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hL : Primrec fun r : (ℕ × ℕ × List ℕ) × ℕ × Option ℕ => r.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hm : Primrec fun r : (ℕ × ℕ × List ℕ) × ℕ × Option ℕ => r.2.1 := Primrec.fst.comp Primrec.snd
  have hrest : Primrec fun r : (ℕ × ℕ × List ℕ) × ℕ × Option ℕ => r.2.2 :=
    Primrec.snd.comp Primrec.snd
  have ha : Primrec fun r : (ℕ × ℕ × List ℕ) × ℕ × Option ℕ =>
      adviceAddress r.1.1 r.1.2.2 r.2.1 :=
    primrec_adviceAddress.comp (Primrec.pair hn (Primrec.pair hL hm))
  have he : Primrec fun r : (ℕ × ℕ × List ℕ) × ℕ × Option ℕ =>
      r.1.2.2.getD (adviceAddress r.1.1 r.1.2.2 r.2.1) 0 :=
    (Primrec.list_getD 0).comp hL ha
  exact Primrec.ite
    (PrimrecPred.and (Primrec.nat_le.comp (Primrec.nat_mul.comp (Primrec.const 2) hm) hk)
      (Primrec.nat_lt.comp ha hk))
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) he)
      (Primrec.option_some.comp (Primrec.nat_sub.comp he (Primrec.const 1))) hrest)
    (Primrec.const none)

private theorem primrec_prefixSearchStep : Primrec prefixSearchStep := by
  have hrec : Primrec₂ fun (a : ℕ × ℕ × List ℕ) (j : ℕ) => searchBack a.1 a.2.1 a.2.2 j :=
    Primrec.nat_rec (Primrec.const none)
      (primrec_searchStep.comp (Primrec.pair Primrec.fst (Primrec.pair
        (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))).to₂
  exact (hrec.comp Primrec.id (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).of_eq
    fun q => (prefixSearchStep_eq_searchBack q).symm

/-! ### The prefix-search program -/

/-- The prefix-search program: on input `n` it returns `p (Nat.pair n (prefixCode x m)) - 1`
for the least `m` at which that entry is positive, and diverges when there is no such `m`. -/
theorem exists_prefixSearch :
    ∃ e : Code,
      (∀ p x n m, 0 < p (Nat.pair n (prefixCode x m)) →
        (∀ i < m, p (Nat.pair n (prefixCode x i)) = 0) →
          Code.eval (join p x : ℕ →. ℕ) e n = Part.some (p (Nat.pair n (prefixCode x m)) - 1)) ∧
      ∀ p x n, (∀ m, p (Nat.pair n (prefixCode x m)) = 0) →
        Code.eval (join p x : ℕ →. ℕ) e n = Part.none := by
  obtain ⟨c, hc⟩ := Code.exists_code_rfindOpt_answers primrec_prefixSearchStep
  exact ⟨c, fun p x n _ hpos hzero => (hc _ n).trans (rfindOpt_prefixSearchStep_eq_some hpos hzero),
    fun p x n h => (hc _ n).trans (rfindOpt_prefixSearchStep_eq_none h)⟩

end TauCeti.TypeTwo
