/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Lyndon.Basic
import Mathlib.Data.Fintype.Lattice

/-!
# Products and standard factorizations of Lyndon words

The concatenation of two Lyndon words in strictly increasing order is Lyndon.
Every Lyndon word of length at least two has a unique splitting into nonempty words
whose second factor is the least nonempty proper suffix. Both factors are Lyndon,
and the first factor is smaller than the original word, which is smaller than the second.
This standard factorization permits recursive constructions on Lyndon words.

## References

* Darij Grinberg and Victor Reiner, *Hopf Algebras in Combinatorics*,
  arXiv:1409.8356v7, Proposition 6.1.16(a) and Theorem 6.1.30.
-/

public section

namespace List

variable {α : Type*} [LinearOrder α] {w u v : List α}

/-- The product of two Lyndon words in strictly increasing order is Lyndon. -/
theorem IsLyndon.append (hu : u.IsLyndon) (hv : v.IsLyndon) (huv : u < v) :
    (u ++ v).IsLyndon := by
  have hlt : u ++ v < v := (hv.append_lt_iff hu.ne_nil).mpr huv
  refine isLyndon_iff.mpr ⟨by simp [hu.ne_nil], fun i hi hiw ↦ ?_⟩
  by_cases hiu : i < u.length
  · rw [drop_append_of_le_length hiu.le]
    apply append_lt_append_of_lt_of_not_prefix (hu.lt_drop hi hiu)
    intro hp
    have := hp.length_le
    simp only [length_drop] at this
    omega
  · rw [drop_append]
    have heq : u.drop i = [] := drop_eq_nil_iff.mpr (by omega)
    rw [heq, nil_append]
    rcases eq_or_lt_of_le (Nat.le_of_not_gt hiu) with rfl | hui
    · simpa using hlt
    · exact hlt.trans (hv.lt_drop (by omega) (by simp only [length_append] at hiw; omega))

/-- In the standard factorization of a Lyndon word, both factors are Lyndon and
lie on opposite sides of the original word in lexicographic order. -/
theorem IsLyndon.standard_factorization (hw : w.IsLyndon) (hu : u ≠ []) (hv : v ≠ [])
    (huv : w = u ++ v)
    (hmin : ∀ s, s ≠ [] → s <:+ w → s ≠ w → v ≤ s) :
    u.IsLyndon ∧ v.IsLyndon ∧ u < w ∧ w < v := by
  subst w
  have hwv := hw.lt_of_append hu hv
  have huvlt : u < v := lt_of_le_of_lt (prefix_append u v).le' hwv
  have hvL : v.IsLyndon := by
    obtain ⟨t, ht, htL, htle⟩ := exists_isLyndon_suffix_le hv
    have hne : t ≠ u ++ v := by
      intro heq
      have := ht.length_le
      rw [heq, length_append] at this
      have := length_pos_iff.mpr hu
      omega
    have heq : t = v := le_antisymm (htle _ suffix_rfl hv)
      (hmin _ htL.ne_nil (ht.trans (suffix_append u v)) hne)
    exact heq ▸ htL
  obtain ⟨t, ht, htL, htle⟩ := exists_isLyndon_suffix_le hu
  have htu : t = u := by
    by_contra hne
    have htuv : t ++ v <:+ u ++ v := by
      obtain ⟨p, rfl⟩ := ht
      exact ⟨p, by simp⟩
    have hnew : t ++ v ≠ u ++ v := by simpa using hne
    have htv : t < v := (htle _ suffix_rfl hu).trans_lt huvlt
    exact not_lt_of_ge (hmin _ (by simp [hv]) htuv hnew)
      ((hvL.append_lt_iff htL.ne_nil).mpr htv)
  exact ⟨htu ▸ htL, hvL, lt_append_of_ne_nil u hv, hwv⟩

/-- Every Lyndon word of length at least two has a unique standard factorization:
its second factor is the least nonempty proper suffix, both factors are Lyndon,
and the first factor is smaller than the word, which is smaller than the second. -/
theorem IsLyndon.existsUnique_standard_factorization (hw : w.IsLyndon)
    (hlen : 2 ≤ w.length) :
    ∃! p : List α × List α,
      p.1.IsLyndon ∧ p.2.IsLyndon ∧ w = p.1 ++ p.2 ∧ p.1 < w ∧ w < p.2 ∧
        ∀ s, s ≠ [] → s <:+ w → s ≠ w → p.2 ≤ s := by
  let : Nonempty (Fin (w.length - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i : Fin (w.length - 1) ↦ w.drop (i + 1))
  have hiw : (i : ℕ) + 1 < w.length := by omega
  have hu : w.take (i + 1) ≠ [] := by
    simp [take_eq_nil_iff, hw.ne_nil]
  have hv : w.drop (i + 1) ≠ [] := by simpa using hiw
  have hmin : ∀ s, s ≠ [] → s <:+ w → s ≠ w → w.drop (i + 1) ≤ s := by
    intro s hs hsuf hne
    have hslen := hsuf.length_le
    have hlt : s.length < w.length := lt_of_le_of_ne hslen (fun h ↦ hne (hsuf.eq_of_length h))
    have hspos := length_pos_iff.mpr hs
    have hj : w.length - s.length - 1 < w.length - 1 := by omega
    have h := hi ⟨w.length - s.length - 1, hj⟩
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ w.length - s.length),
      ← suffix_iff_eq_drop.mp hsuf] using h
  have hsplit := (take_append_drop (i + 1) w).symm
  obtain ⟨huL, hvL, huw, hwv⟩ := hw.standard_factorization hu hv hsplit hmin
  refine ⟨(w.take (i + 1), w.drop (i + 1)), ⟨huL, hvL, hsplit, huw, hwv, hmin⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨_, hvL', hsplit', _, hwv', hmin'⟩
  have hvw : v <:+ w := hsplit' ▸ suffix_append u v
  have hvne : v ≠ w := ne_of_gt hwv'
  have hv₀ := hvL'.ne_nil
  have heq : v = w.drop (i + 1) := le_antisymm
    (hmin' _ hv (drop_suffix _ w) (ne_of_gt hwv)) (hmin _ hv₀ hvw hvne)
  apply Prod.ext
  · have h := hsplit'.symm.trans hsplit
    rw [heq, append_left_inj] at h
    exact h
  · exact heq

end List
