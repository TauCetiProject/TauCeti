/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.Lex
public import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.List.TakeDrop

/-!
# Lyndon words

A Lyndon word is a nonempty list strictly smaller in lexicographic order than each
of its nonempty proper suffixes. We characterize these words by comparisons of
the two parts of every nontrivial splitting, and by strict minimality among rotations.
In particular, a Lyndon word has no nonempty proper border, and over an alphabet with a top
letter `⊤`, every Lyndon word other than `[⊤]` begins below `⊤`. These characterizations
are the basic order properties used in factorization and enumeration of words.

## References

* Darij Grinberg and Victor Reiner, *Hopf Algebras in Combinatorics*,
  arXiv:1409.8356v7, Definition 6.1.13 and Theorem 6.1.20.
-/

public section

namespace List

variable {α : Type*} [LinearOrder α] {w u v : List α}

/-- A Lyndon word is nonempty and strictly smaller than each nonempty proper suffix. -/
def IsLyndon (w : List α) : Prop :=
  w ≠ [] ∧ ∀ i, 0 < i → i < w.length → w < w.drop i

/-- A word is Lyndon exactly when it is nonempty and smaller than every nonempty proper suffix. -/
theorem isLyndon_iff : w.IsLyndon ↔
    w ≠ [] ∧ ∀ i, 0 < i → i < w.length → w < w.drop i := Iff.rfl

instance : DecidablePred (IsLyndon (α := α)) := fun w ↦
  decidable_of_iff (w ≠ [] ∧ ∀ i < w.length, 0 < i → w < w.drop i)
    (by rw [isLyndon_iff]; exact and_congr Iff.rfl (forall_congr' fun _ ↦ forall_comm))

/-- A Lyndon word is nonempty. -/
theorem IsLyndon.ne_nil (hw : w.IsLyndon) : w ≠ [] := (isLyndon_iff.mp hw).1

/-- A Lyndon word is strictly smaller than each nonempty proper suffix. -/
theorem IsLyndon.lt_drop (hw : w.IsLyndon) {i : ℕ} (hi : 0 < i) (hiw : i < w.length) :
    w < w.drop i := (isLyndon_iff.mp hw).2 i hi hiw

/-- The empty word is not Lyndon. -/
@[simp] theorem not_isLyndon_nil : ¬ ([] : List α).IsLyndon := by
  simp [isLyndon_iff]

/-- Every one-letter word is Lyndon. -/
@[simp] theorem isLyndon_singleton (a : α) : IsLyndon [a] := by
  simp only [isLyndon_iff, ne_eq, cons_ne_self, not_false_eq_true, length_singleton, true_and]
  intro i hi hilt
  omega

/-- A splitting formulation of the proper-suffix definition of Lyndon words. -/
theorem isLyndon_iff_append : w.IsLyndon ↔
    w ≠ [] ∧ ∀ u v, u ≠ [] → v ≠ [] → w = u ++ v → w < v := by
  constructor
  · refine fun hw ↦ ⟨hw.ne_nil, fun u v hu hv heq ↦ ?_⟩
    have h := hw.lt_drop (length_pos_iff.mpr hu)
      (by rw [heq, length_append]; exact Nat.lt_add_of_pos_right (length_pos_iff.mpr hv))
    simpa [heq] using h
  · rintro ⟨hw, h⟩
    refine isLyndon_iff.mpr ⟨hw, fun i hi hilt ↦ ?_⟩
    exact h (w.take i) (w.drop i)
      (length_pos_iff.mp (by simp only [length_take]; omega)) (by simpa using hilt)
      (take_append_drop i w).symm

/-- Removing a nonempty initial part of a Lyndon word leaves a larger word. -/
theorem IsLyndon.lt_of_append (hw : (u ++ v).IsLyndon) (hu : u ≠ []) (hv : v ≠ []) :
    u ++ v < v :=
  (isLyndon_iff_append.mp hw).2 u v hu hv rfl

/-- A nonempty proper suffix of a Lyndon word is strictly larger than the word. -/
theorem IsLyndon.lt_of_suffix (hw : w.IsLyndon) (hv : v <:+ w) (hv₀ : v ≠ [])
    (hne : v ≠ w) : w < v := by
  obtain ⟨u, rfl⟩ := hv
  exact hw.lt_of_append (by rintro rfl; simp at hne) hv₀

/-- A Lyndon word is at most each of its nonempty suffixes. -/
theorem IsLyndon.le_of_suffix (hw : w.IsLyndon) (hv : v <:+ w) (hv₀ : v ≠ []) :
    w ≤ v := by
  rcases eq_or_ne v w with rfl | hne
  · exact le_rfl
  · exact (hw.lt_of_suffix hv hv₀ hne).le

/-- A proper border of a Lyndon word is empty. -/
theorem IsLyndon.eq_nil_of_prefix_of_suffix (hw : w.IsLyndon) (hp : v <+: w)
    (hs : v <:+ w) (hne : v ≠ w) : v = [] := by
  by_contra hv
  exact not_lt_of_ge hp.le' (hw.lt_of_suffix hs hv hne)

/-- Prepending a nonempty word to a Lyndon word gives a smaller word precisely when
the prepended word is smaller. -/
theorem IsLyndon.append_lt_iff (hv : v.IsLyndon) (hu : u ≠ []) :
    u ++ v < v ↔ u < v := by
  constructor
  · exact fun h ↦ lt_of_le_of_lt (prefix_append u v).le' h
  · intro h
    by_cases hp : u <+: v
    · obtain ⟨t, rfl⟩ := hp
      have ht : t ≠ [] := by rintro rfl; simp at h
      exact append_left_lt (hv.lt_of_append hu ht)
    · exact append_lt_of_lt_of_not_prefix h hp

/-- Every nonempty word has a Lyndon suffix that is at most every nonempty suffix. -/
theorem exists_isLyndon_suffix_le (hw : w ≠ []) :
    ∃ v, v <:+ w ∧ v.IsLyndon ∧ ∀ x, x <:+ w → x ≠ [] → v ≤ x := by
  let : Nonempty (Fin w.length) := ⟨⟨0, length_pos_iff.mpr hw⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_min (fun j : Fin w.length ↦ w.drop j)
  have hjlen := j.isLt
  have hmin : ∀ k, k < w.length → w.drop j ≤ w.drop k :=
    fun k hk ↦ hj ⟨k, hk⟩
  have hv : (w.drop j).IsLyndon := by
    refine isLyndon_iff.mpr ⟨by simp, fun k hk hklen ↦ ?_⟩
    rw [drop_drop]
    apply lt_of_le_of_ne (hmin (j + k) (by simp only [length_drop] at hklen; omega))
    intro heq
    have : w.length - j = w.length - (j + k) := by simpa using congrArg length heq
    omega
  refine ⟨w.drop j, drop_suffix j w, hv, fun x hx hx₀ ↦ ?_⟩
  have hxlen := hx.length_le
  have hxpos := length_pos_iff.mpr hx₀
  rw [suffix_iff_eq_drop.mp hx]
  exact hmin _ (by omega)

/-- A Lyndon word is characterized by its initial part being smaller than its final
part at every nontrivial splitting. -/
theorem isLyndon_iff_take_lt_drop : w.IsLyndon ↔
    w ≠ [] ∧ ∀ i, 0 < i → i < w.length → w.take i < w.drop i := by
  constructor
  · refine fun hw ↦ ⟨hw.ne_nil, fun i hi hilt ↦ ?_⟩
    exact lt_of_le_of_lt (take_prefix i w).le' (hw.lt_drop hi hilt)
  · rintro ⟨hw, h⟩
    obtain ⟨v, ⟨u, rfl⟩, hv, hmin⟩ := exists_isLyndon_suffix_le hw
    rcases eq_or_ne u [] with rfl | hu
    · simpa using hv
    have hsplit := h u.length (length_pos_iff.mpr hu)
      (by simpa [length_pos_iff] using hv.ne_nil)
    simp only [take_left, drop_left] at hsplit
    exact ((not_lt_of_ge (hmin _ suffix_rfl (by simp [hv.ne_nil])))
      ((hv.append_lt_iff hu).mpr hsplit)).elim

-- The least suffix can be moved to the front without increasing the word.
private theorem min_suffix_swap_le (hv : v.IsLyndon)
    (hmin : ∀ x, x <:+ u ++ v → x ≠ [] → v ≤ x) : v ++ u ≤ u ++ v := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    subst n
    rcases eq_or_ne u [] with rfl | hu
    · simp
    by_cases hp : v <+: u
    · obtain ⟨t, rfl⟩ := hp
      have htlen : t.length < (v ++ t).length := by simpa [length_pos_iff] using hv.ne_nil
      have ht := ih t.length htlen (u := t) (fun x hx hx₀ ↦
        hmin x (by simpa only [append_assoc] using hx.trans (suffix_append v (t ++ v))) hx₀) rfl
      apply le_of_not_gt
      intro h
      exact not_lt_of_ge ht ((append_left_lt_iff v).mp (by simpa only [append_assoc] using h))
    · have hnp : ¬ v <+: u ++ v := by
        intro hp'
        have huv := (prefix_or_prefix_of_prefix (prefix_append u v) hp').resolve_right hp
        obtain ⟨t, rfl⟩ := huv
        have htpre : t <+: u ++ t := (prefix_append_right_inj u).mp hp'
        have htne : t ≠ u ++ t := by simpa using hu
        have ht₀ := hv.eq_nil_of_prefix_of_suffix htpre (suffix_append u t) htne
        exact hp (by simp [ht₀])
      have hne : v ≠ u ++ v := by simpa using hu
      exact (append_lt_of_lt_of_not_prefix
        (lt_of_le_of_ne (hmin _ suffix_rfl (by simp [hv.ne_nil])) hne) hnp).le

/-- A Lyndon word is strictly smaller than every rotation at a nontrivial position. -/
theorem IsLyndon.lt_rotate (hw : w.IsLyndon) {i : ℕ} (hi : 0 < i) (hiw : i < w.length) :
    w < w.rotate i := by
  rw [rotate_eq_drop_append_take hiw.le]
  exact Lex.append_right (· < ·) (w.take i) (hw.lt_drop hi hiw)

/-- Lyndon words are exactly the nonempty words strictly smaller than every rotation
at a nontrivial position. Strictness excludes powers of shorter words. -/
theorem isLyndon_iff_lt_rotate : w.IsLyndon ↔
    w ≠ [] ∧ ∀ i, 0 < i → i < w.length → w < w.rotate i := by
  constructor
  · exact fun hw ↦ ⟨hw.ne_nil, fun _ ↦ hw.lt_rotate⟩
  · rintro ⟨hw, h⟩
    obtain ⟨v, ⟨u, rfl⟩, hv, hmin⟩ := exists_isLyndon_suffix_le hw
    rcases eq_or_ne u [] with rfl | hu
    · simpa using hv
    have hlt := h u.length (length_pos_iff.mpr hu)
      (by simpa [length_pos_iff] using hv.ne_nil)
    rw [rotate_eq_drop_append_take (by simp), take_left, drop_left] at hlt
    exact (not_lt_of_ge (min_suffix_swap_le hv hmin) hlt).elim

section OrderTop

variable [OrderTop α]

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

end OrderTop

end List
