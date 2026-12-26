/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

/-!
# The discrete Vervaat transform

For a word `w` of natural numbers, `List.vervaatIndex w` is the first time in `[1, w.length]` at
which the Łukasiewicz path of `w` attains its minimum on that interval. The exceptional value for
the empty word is `1`. `List.vervaatIndex_eq_iff` characterizes the index by strict inequalities
before it and weak inequalities after it. If `w.sum < w.length`, the path is negative at this index,
which is therefore also its first minimum over `[0, w.length]`
(`List.lukasiewiczPath_vervaatIndex_lt`).

If `w.sum + 1 = w.length`, then `List.isForestCode_one_rotate_vervaatIndex` says that rotation by
the Vervaat index codes a tree, and `List.isForestCode_one_rotate_iff` identifies this as the only
such rotation with index below `w.length`. The endpoint index `w.length` normalizes to zero;
`List.isForestCode_one_iff_vervaatIndex_eq_length` characterizes this case without a rotation.

Rotating a plane tree's degree word by a marked index gives a bijection between marked trees of a
fixed size and words with the corresponding length and sum. The theorem
`PlaneTree.injective_rotate_degrees` gives the exact injectivity-and-range statement, while
`PlaneTree.markedTreeEquivRotatedDegrees` packages the bijection and exposes both inverse formulas.

## References

* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  Exercise 6.1.1, p. 125.
* I. Kortchemski, *random-trees-lean* v1.0.1, module `BGW.Tree.CycleLemma`. Here the first
  minimum is taken over positive path times `[1, n]` in place of `[0, n)`.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), proof of Theorem 14.5, pp. 63–64.
-/

public section

namespace List

/-- The first time in `[1, w.length]` at which the Łukasiewicz path of `w` attains its minimum on
that interval. By convention, this is `1` when `w` is empty. -/
def vervaatIndex (w : List ℕ) : ℕ :=
  ((List.range w.length).argmin fun i ↦ w.lukasiewiczPath (i + 1)).getD 0 + 1

/-- Unfolding `List.vervaatIndex`. -/
theorem vervaatIndex_def (w : List ℕ) :
    w.vervaatIndex =
      ((List.range w.length).argmin fun i ↦ w.lukasiewiczPath (i + 1)).getD 0 + 1 := by
  rw [vervaatIndex]

/-- The empty-word convention for the Vervaat index. -/
@[simp] theorem vervaatIndex_nil : ([] : List ℕ).vervaatIndex = 1 := by
  rw [vervaatIndex_def]
  decide

/-- Every Vervaat index is positive, including the conventional value on the empty word. -/
@[simp] theorem one_le_vervaatIndex (w : List ℕ) : 1 ≤ w.vervaatIndex := by
  simp [vervaatIndex]

/-- For a nonempty word, a time `m` is the Vervaat index exactly when it lies in
`[1, w.length]` and the path at `m` is strictly below its value at each earlier positive
time and no larger than its value at each later time up to `w.length`. -/
theorem vervaatIndex_eq_iff {w : List ℕ} (hw : w ≠ []) {m : ℕ} :
    w.vervaatIndex = m ↔
      1 ≤ m ∧ m ≤ w.length ∧
        (∀ j, 1 ≤ j → j < m → w.lukasiewiczPath m < w.lukasiewiczPath j) ∧
        ∀ j, m ≤ j → j ≤ w.length → w.lukasiewiczPath m ≤ w.lukasiewiczPath j := by
  have hne : (List.range w.length).argmin (fun i ↦ w.lukasiewiczPath (i + 1)) ≠ none := by
    rw [ne_eq, List.argmin_eq_none]
    simpa [List.range_eq_nil, List.length_eq_zero_iff] using hw
  obtain ⟨k, harg⟩ := Option.ne_none_iff_exists'.1 hne
  have hspec := List.argmin_eq_some_iff.1 harg
  have hk : k < w.length := List.mem_range.1 hspec.1
  have hmin : ∀ j, j < w.length →
      w.lukasiewiczPath (k + 1) ≤ w.lukasiewiczPath (j + 1) := by
    intro j hj
    exact hspec.2.1 j (List.mem_range.2 hj)
  have hindex : w.vervaatIndex = k + 1 := by simp [vervaatIndex_def, harg]
  have idx (i : ℕ) (hi : i < w.length) : (List.range w.length).idxOf i = i := by
    simpa only [List.get_eq_getElem, List.getElem_range] using
      List.idxOf_get (List.idxOf_lt_length_iff.mpr (List.mem_range.mpr hi))
  have hbefore : ∀ j, 1 ≤ j → j < k + 1 →
      w.lukasiewiczPath (k + 1) < w.lukasiewiczPath j := by
    intro j hj hjk
    have hle : w.lukasiewiczPath (k + 1) ≤ w.lukasiewiczPath j := by
      simpa only [Nat.sub_add_cancel hj] using hmin (j - 1) (by omega)
    apply lt_of_le_of_ne hle
    intro heq
    have hfirst := hspec.2.2 (j - 1) (List.mem_range.2 (by omega)) (by
      simpa only [Nat.sub_add_cancel hj] using heq.ge)
    rw [idx k hk, idx (j - 1) (by omega)] at hfirst
    omega
  rw [hindex]
  constructor
  · rintro rfl
    refine ⟨by omega, by omega, hbefore, fun j hj hj' ↦ ?_⟩
    have hj₁ : 1 ≤ j := by omega
    simpa only [Nat.sub_add_cancel hj₁] using hmin (j - 1) (by omega)
  · rintro ⟨hm, hmn, hlt, hle⟩
    rcases lt_trichotomy m (k + 1) with hmk | hmk | hmk
    · have ha := hbefore m hm hmk
      have hb := hle (k + 1) hmk.le (by omega)
      omega
    · exact hmk.symm
    · have ha := hlt (k + 1) (by omega) hmk
      have hb := hmin (m - 1) (by omega)
      simp only [Nat.sub_add_cancel hm] at hb
      omega

/-- For a nonempty word, the Vervaat index is at most its length. -/
theorem vervaatIndex_le_length {w : List ℕ} (hw : w ≠ []) : w.vervaatIndex ≤ w.length :=
  ((vervaatIndex_eq_iff hw).1 rfl).2.1

/-- If the letters of a word add up to less than its length, the value of its Łukasiewicz path at
the Vervaat index is less than all earlier values, including the value `0` at time `0`. -/
theorem lukasiewiczPath_vervaatIndex_lt {w : List ℕ} (hw : w.sum < w.length) {j : ℕ}
    (hj : j < w.vervaatIndex) : w.lukasiewiczPath w.vervaatIndex < w.lukasiewiczPath j := by
  obtain ⟨-, hn, hlt, hle⟩ := (vervaatIndex_eq_iff (length_pos_iff.1 (Nat.zero_lt_of_lt hw))).1 rfl
  rcases j.eq_zero_or_pos with rfl | hj0
  · have hend := hle _ hn le_rfl
    rw [lukasiewiczPath_length] at hend
    rw [lukasiewiczPath_zero]
    omega
  · exact hlt j hj0 hj

/-- Under the sum condition, rotating a word by its Vervaat index codes a tree. At the endpoint
index `w.length`, this rotation is the word itself. -/
theorem isForestCode_one_rotate_vervaatIndex {w : List ℕ} (hsum : w.sum + 1 = w.length) :
    (w.rotate w.vervaatIndex).IsForestCode 1 := by
  have hw : w ≠ [] := by rintro rfl; simp at hsum
  have hmn := vervaatIndex_le_length hw
  obtain ⟨-, -, hlt, hle⟩ := (vervaatIndex_eq_iff hw).1 rfl
  have hend := lukasiewiczPath_length_eq_neg_one hsum
  rw [isForestCode_iff, length_rotate]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [lukasiewiczPath_rotate_of_le hmn hk.le]
    split_ifs with hkm
    · have h := hle (w.vervaatIndex + k) (by omega) (by omega)
      omega
    · have h := hlt (k - (w.length - w.vervaatIndex)) (by omega) (by omega)
      omega
  · simpa using lukasiewiczPath_length_eq_neg_one (w := w.rotate w.vervaatIndex) (by simpa)

/-- **The discrete Vervaat transform.** Under the sum condition, exactly one rotation with index
below `w.length` codes a tree: the rotation by the Vervaat index, normalized modulo the length. -/
theorem isForestCode_one_rotate_iff {w : List ℕ} (hsum : w.sum + 1 = w.length)
    {i : ℕ} (hi : i < w.length) :
    (w.rotate i).IsForestCode 1 ↔ i = w.vervaatIndex % w.length := by
  obtain ⟨j, -, hunique⟩ : ∃! i, i < w.length ∧ (w.rotate i).IsForestCode 1 := by
    simpa only [Finset.mem_filter, Finset.mem_range] using
      Finset.card_eq_one_iff_existsUnique.1 (card_filter_isForestCode_rotate hsum)
  have hmod : w.vervaatIndex % w.length < w.length := Nat.mod_lt _ (by omega)
  have hcode : (w.rotate (w.vervaatIndex % w.length)).IsForestCode 1 := by
    rw [rotate_mod]
    exact isForestCode_one_rotate_vervaatIndex hsum
  constructor
  · exact fun hi' ↦ hunique i ⟨hi, hi'⟩ |>.trans (hunique _ ⟨hmod, hcode⟩).symm
  · rintro rfl
    exact hcode

/-- Under the sum condition `w.sum + 1 = w.length`, the endpoint form of the discrete Vervaat
transform says that a word already codes a tree exactly when its first minimum over positive times
occurs at the endpoint. -/
theorem isForestCode_one_iff_vervaatIndex_eq_length {w : List ℕ}
    (hsum : w.sum + 1 = w.length) :
    w.IsForestCode 1 ↔ w.vervaatIndex = w.length := by
  have hw : w ≠ [] := by rintro rfl; simp at hsum
  have hzero := isForestCode_one_rotate_iff (w := w) hsum (i := 0)
    (List.length_pos_iff.mpr hw)
  rw [rotate_zero] at hzero
  rw [hzero]
  have hm := one_le_vervaatIndex w
  have hmn := vervaatIndex_le_length hw
  rcases Nat.eq_or_lt_of_le hmn with heq | hlt
  · simp [heq]
  · rw [Nat.mod_eq_of_lt hlt]
    omega

end List

namespace TauCeti.PlaneTree

private theorem vervaatIndex_bounds {w : List ℕ} {n : ℕ}
    (hw : w ≠ []) (hlen : w.length = n) :
    1 ≤ w.vervaatIndex ∧ w.vervaatIndex ≤ n :=
  ⟨List.one_le_vervaatIndex w, hlen ▸ List.vervaatIndex_le_length hw⟩

private theorem complement_shift {n v : ℕ} (hv : 1 ≤ v) (hvn : v ≤ n) :
    v + (n - v) % n = n ∧ n - (n - v) % n = v := by
  by_cases hend : v = n
  · simp [hend]
  · rw [Nat.mod_eq_of_lt (by omega : n - v < n)]
    omega

private theorem mark_eq_complement_vervaatIndex {n : ℕ} (t : PlaneTree Unit)
    (ht : t.size = n) (i : Fin n) :
    (i : ℕ) = (n - (t.degrees.rotate i).vervaatIndex) % n := by
  set w := t.degrees.rotate (i : ℕ)
  have hn : 0 < n := by rw [← ht]; exact t.size_pos
  have hlen : w.length = n := by simp [w, ht]
  have hsum : w.sum + 1 = w.length := by
    dsimp [w]
    rw [List.length_rotate, t.length_degrees, (List.rotate_perm _ _).sum_eq,
      t.sum_degrees_add_one]
  have hw : w ≠ [] := by
    intro hnil
    rw [hnil] at hsum
    simp at hsum
  have hback : t.degrees = w.rotate (n - (i : ℕ)) := by
    have hb : t.degrees = w.rotate (w.length - (i : ℕ) % w.length) :=
      List.rotate_eq_iff.1 rfl
    simpa only [hlen, Nat.mod_eq_of_lt i.isLt] using hb
  have hcode : (w.rotate ((n - (i : ℕ)) % n)).IsForestCode 1 := by
    have hmod : w.rotate ((n - (i : ℕ)) % n) = w.rotate (n - (i : ℕ)) := by
      simpa only [hlen] using List.rotate_mod w (n - (i : ℕ))
    rw [hmod, ← hback]
    exact t.isForestCode_degrees
  have hshift : (n - (i : ℕ)) % n = w.vervaatIndex % n := by
    have hu := (List.isForestCode_one_rotate_iff hsum
      (i := (n - (i : ℕ)) % n) (by simpa only [hlen] using Nat.mod_lt (n - (i : ℕ)) hn)).1 hcode
    simpa only [hlen] using hu
  obtain ⟨hvi_one, hvi⟩ := vervaatIndex_bounds hw hlen
  by_cases hend : w.vervaatIndex = n
  · simp only [hend, Nat.sub_self, Nat.zero_mod]
    have hcomp : (n - (i : ℕ)) % n = 0 := by simpa only [hend, Nat.mod_self] using hshift
    by_cases hi : (i : ℕ) = 0
    · exact hi
    · rw [Nat.mod_eq_of_lt (by omega : n - (i : ℕ) < n)] at hcomp
      omega
  · have hvilt : w.vervaatIndex < n := by omega
    rw [Nat.mod_eq_of_lt hvilt] at hshift
    by_cases hi : (i : ℕ) = 0
    · rw [hi] at hshift
      simp only [Nat.sub_zero, Nat.mod_self] at hshift
      omega
    · rw [Nat.mod_eq_of_lt (by omega : n - (i : ℕ) < n)] at hshift
      rw [Nat.mod_eq_of_lt (by omega : n - w.vervaatIndex < n)]
      omega

private theorem inverse_data_of_rotate_eq {n : ℕ} {t : PlaneTree Unit}
    (ht : t.size = n) {i : Fin n} {w : List ℕ} (hrot : t.degrees.rotate i = w) :
    (i : ℕ) = (n - w.vervaatIndex) % n ∧ t.degrees = w.rotate w.vervaatIndex := by
  have hi := mark_eq_complement_vervaatIndex t ht i
  rw [hrot] at hi
  refine ⟨hi, ?_⟩
  have hlen : w.length = n := by
    rw [← hrot, List.length_rotate, t.length_degrees, ht]
  have hw : w ≠ [] := by
    intro hnil
    rw [hnil] at hlen
    simp only [List.length_nil] at hlen
    omega
  obtain ⟨hvi_one, hvi⟩ := vervaatIndex_bounds hw hlen
  have hb := List.rotate_eq_iff.1 hrot
  rwa [hlen, Nat.mod_eq_of_lt i.isLt, hi, (complement_shift hvi_one hvi).2] at hb

/-- Rotation of depth-first degree words is injective on plane trees of a fixed size with a
marked index, and its range is exactly the words of that length whose letters sum to one less
than their length. At size zero the domain and codomain are both empty, by `Fin 0` and the
length/sum condition respectively. -/
theorem injective_rotate_degrees (n : ℕ) :
    Function.Injective (fun p : {t : PlaneTree Unit // t.size = n} × Fin n ↦
        p.1.val.degrees.rotate p.2) ∧
      Set.range (fun p : {t : PlaneTree Unit // t.size = n} × Fin n ↦
        p.1.val.degrees.rotate p.2) =
        {w : List ℕ | w.length = n ∧ w.sum + 1 = n} := by
  constructor
  · rintro ⟨⟨s, hs⟩, i⟩ ⟨⟨t, ht⟩, j⟩ hrot
    dsimp only at hrot
    have hij : (i : ℕ) = (j : ℕ) := by
      rw [mark_eq_complement_vervaatIndex s hs i, mark_eq_complement_vervaatIndex t ht j, hrot]
    have hij' : i = j := Fin.ext hij
    subst j
    have hst : s = t := PlaneTree.degrees_injective (List.rotate_injective i hrot)
    subst t
    rfl
  · ext w
    constructor
    · rintro ⟨⟨⟨t, ht⟩, i⟩, rfl⟩
      exact ⟨by simp [ht], by
        rw [(List.rotate_perm _ _).sum_eq, t.sum_degrees_add_one, ht]⟩
    · rintro ⟨hlen, hsum_n⟩
      have hsum : w.sum + 1 = w.length := by omega
      have hcode : (w.rotate w.vervaatIndex).IsForestCode 1 :=
        List.isForestCode_one_rotate_vervaatIndex hsum
      have hmem : w.rotate w.vervaatIndex ∈ Set.range
          (PlaneTree.degrees : PlaneTree Unit → List ℕ) := by
        rw [PlaneTree.range_degrees]
        exact hcode
      obtain ⟨t, ht⟩ := hmem
      have hts : t.size = n := by rw [← t.length_degrees, ht, List.length_rotate, hlen]
      have hn : 0 < n := by omega
      let i : Fin n := ⟨(n - w.vervaatIndex) % n, Nat.mod_lt _ hn⟩
      refine ⟨⟨⟨t, hts⟩, i⟩, ?_⟩
      dsimp only [Fin.val_mk]
      rw [ht, List.rotate_rotate]
      have hw : w ≠ [] := by rintro rfl; simp at hsum
      obtain ⟨hvi_one, hvi⟩ := vervaatIndex_bounds hw hlen
      rw [(complement_shift hvi_one hvi).1, ← hlen, List.rotate_length]

/-- The canonical equivalence between plane trees of size `n` with a marked index and degree
words of length `n` satisfying `w.sum + 1 = n`. The forward map rotates the tree's degree word by
the mark. -/
noncomputable def markedTreeEquivRotatedDegrees (n : ℕ) :
    {t : PlaneTree Unit // t.size = n} × Fin n ≃
      {w : List ℕ // w.length = n ∧ w.sum + 1 = n} :=
  (Equiv.ofInjective _ (injective_rotate_degrees n).1).trans
    (Set.equivOfEq (injective_rotate_degrees n).2)

/-- The forward map of `markedTreeEquivRotatedDegrees` is rotation by the mark. -/
@[simp] theorem markedTreeEquivRotatedDegrees_apply (n : ℕ)
    (p : {t : PlaneTree Unit // t.size = n} × Fin n) :
    (markedTreeEquivRotatedDegrees n p : List ℕ) = p.1.val.degrees.rotate p.2 := by
  rfl

private theorem markedTreeEquivRotatedDegrees_symm_data {n : ℕ}
    (w : {w : List ℕ // w.length = n ∧ w.sum + 1 = n}) :
    ((((markedTreeEquivRotatedDegrees n).symm w).2 : Fin n) : ℕ) =
        (n - w.val.vervaatIndex) % n ∧
      ((markedTreeEquivRotatedDegrees n).symm w).1.val.degrees =
        w.val.rotate w.val.vervaatIndex := by
  apply inverse_data_of_rotate_eq ((markedTreeEquivRotatedDegrees n).symm w).1.property
  rw [← markedTreeEquivRotatedDegrees_apply]
  exact congrArg Subtype.val ((markedTreeEquivRotatedDegrees n).apply_symm_apply w)

/-- The tree recovered by the inverse marked-tree equivalence has the degree word obtained by
rotating the input at its Vervaat index. At the endpoint index this is rotation by the word's
length, hence the identity. -/
@[simp] theorem markedTreeEquivRotatedDegrees_symm_apply_degrees {n : ℕ}
    (w : {w : List ℕ // w.length = n ∧ w.sum + 1 = n}) :
    ((markedTreeEquivRotatedDegrees n).symm w).1.val.degrees =
      w.val.rotate w.val.vervaatIndex :=
  (markedTreeEquivRotatedDegrees_symm_data w).2

/-- The mark recovered by the inverse marked-tree equivalence is the complementary cyclic shift
`(n - w.vervaatIndex) % n`. The recovered mark is zero when the Vervaat index equals `n`. -/
@[simp] theorem markedTreeEquivRotatedDegrees_symm_apply_mark {n : ℕ}
    (w : {w : List ℕ // w.length = n ∧ w.sum + 1 = n}) :
    ((((markedTreeEquivRotatedDegrees n).symm w).2 : Fin n) : ℕ) =
      (n - w.val.vervaatIndex) % n :=
  (markedTreeEquivRotatedDegrees_symm_data w).1

end TauCeti.PlaneTree
