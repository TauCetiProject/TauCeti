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
before it and weak inequalities after it.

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

/-- Under the sum condition, rotating a word by its Vervaat index codes a tree. At the endpoint
index `w.length`, this rotation is the word itself. -/
theorem isForestCode_one_rotate_vervaatIndex {w : List ℕ} (hsum : w.sum + 1 = w.length) :
    (w.rotate w.vervaatIndex).IsForestCode 1 := by
  have hw : w ≠ [] := by rintro rfl; simp at hsum
  have hmn := vervaatIndex_le_length hw
  obtain ⟨-, -, hlt, hle⟩ := (vervaatIndex_eq_iff hw).1 rfl
  have hend : w.lukasiewiczPath w.length = -1 := by
    rw [lukasiewiczPath_length]
    omega
  rw [isForestCode_iff, length_rotate]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [lukasiewiczPath_rotate_of_le hmn hk.le]
    split_ifs with hkm
    · have h := hle (w.vervaatIndex + k) (by omega) (by omega)
      omega
    · have h := hlt (k - (w.length - w.vervaatIndex)) (by omega) (by omega)
      omega
  · have h := lukasiewiczPath_length (w.rotate w.vervaatIndex)
    rw [length_rotate, (rotate_perm w w.vervaatIndex).sum_eq] at h
    omega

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

private theorem mark_eq_complement_vervaatIndex {n : ℕ} (t : PlaneTree Unit)
    (ht : t.size = n) (i : Fin n) :
    (i : ℕ) = (n - (t.degrees.rotate i).vervaatIndex) % n := by
  let w := t.degrees.rotate (i : ℕ)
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
  have hvi := List.vervaatIndex_le_length hw
  have hvi_one := List.one_le_vervaatIndex w
  rw [hlen] at hvi
  change (i : ℕ) = (n - w.vervaatIndex) % n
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
    change s.degrees.rotate (i : ℕ) = t.degrees.rotate (j : ℕ) at hrot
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
      change t.degrees.rotate ((n - w.vervaatIndex) % n) = w
      rw [ht, List.rotate_rotate]
      have hw : w ≠ [] := by rintro rfl; simp at hsum
      have hvi := List.vervaatIndex_le_length hw
      have hvi_one := List.one_le_vervaatIndex w
      have hshift : w.vervaatIndex + (n - w.vervaatIndex) % n = n := by
        by_cases hend : w.vervaatIndex = n
        · simp [hend]
        · rw [Nat.mod_eq_of_lt (by omega : n - w.vervaatIndex < n)]
          omega
      rw [hshift, ← hlen, List.rotate_length]

/-- The canonical equivalence between plane trees of size `n` with a marked index and degree
words of length `n` satisfying `w.sum + 1 = n`. The forward map rotates the tree's degree word by
the mark. -/
noncomputable def markedTreeEquivRotatedDegrees (n : ℕ) :
    {t : PlaneTree Unit // t.size = n} × Fin n ≃
      {w : List ℕ // w.length = n ∧ w.sum + 1 = n} :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.1.val.degrees.rotate p.2, by
      have hmem : p.1.val.degrees.rotate (p.2 : ℕ) ∈ Set.range
          (fun q : {t : PlaneTree Unit // t.size = n} × Fin n ↦
            q.1.val.degrees.rotate q.2) := ⟨p, rfl⟩
      rw [(injective_rotate_degrees n).2] at hmem
      exact hmem⟩)
    (by
      constructor
      · intro p q hpq
        exact (injective_rotate_degrees n).1 (congrArg Subtype.val hpq)
      · intro w
        have hmem : w.val ∈ Set.range (fun p : {t : PlaneTree Unit // t.size = n} × Fin n ↦
            p.1.val.degrees.rotate p.2) := by
          rw [(injective_rotate_degrees n).2]
          exact w.property
        obtain ⟨p, hp⟩ := hmem
        exact ⟨p, Subtype.ext hp⟩)

/-- The forward map of `markedTreeEquivRotatedDegrees` is rotation by the mark. -/
@[simp] theorem markedTreeEquivRotatedDegrees_apply (n : ℕ)
    (p : {t : PlaneTree Unit // t.size = n} × Fin n) :
    (markedTreeEquivRotatedDegrees n p : List ℕ) = p.1.val.degrees.rotate p.2 := by
  rw [markedTreeEquivRotatedDegrees]
  rfl

/-- The tree recovered by the inverse marked-tree equivalence has the degree word obtained by
rotating the input at its Vervaat index. At the endpoint index this is rotation by the word's
length, hence the identity. -/
@[simp] theorem markedTreeEquivRotatedDegrees_symm_apply_degrees {n : ℕ}
    (w : {w : List ℕ // w.length = n ∧ w.sum + 1 = n}) :
    ((markedTreeEquivRotatedDegrees n).symm w).1.val.degrees =
      w.val.rotate w.val.vervaatIndex := by
  let p := (markedTreeEquivRotatedDegrees n).symm w
  have hforward : p.1.val.degrees.rotate p.2 = w.val := by
    have h := congrArg Subtype.val ((markedTreeEquivRotatedDegrees n).apply_symm_apply w)
    exact h
  have hback : p.1.val.degrees =
      w.val.rotate (n - ((n - w.val.vervaatIndex) % n)) := by
    have hb := List.rotate_eq_iff.1 hforward
    rw [w.property.1, Nat.mod_eq_of_lt p.2.isLt,
      mark_eq_complement_vervaatIndex p.1.val p.1.property p.2, hforward] at hb
    exact hb
  have hn : 0 < n := by omega
  have hw : w.val ≠ [] := by
    intro hnil
    have hlength := w.property.1
    rw [hnil] at hlength
    simp only [List.length_nil] at hlength
    omega
  have hvi := List.vervaatIndex_le_length hw
  have hvi_one := List.one_le_vervaatIndex w.val
  rw [w.property.1] at hvi
  change p.1.val.degrees = w.val.rotate w.val.vervaatIndex
  by_cases hend : w.val.vervaatIndex = n
  · simpa [hend] using hback
  · have hvilt : w.val.vervaatIndex < n := by omega
    have hcompl : n - w.val.vervaatIndex < n := by omega
    rw [Nat.mod_eq_of_lt hcompl] at hback
    have harith : n - (n - w.val.vervaatIndex) = w.val.vervaatIndex := by omega
    rwa [harith] at hback

/-- The mark recovered by the inverse marked-tree equivalence is the complementary cyclic shift
`(n - w.vervaatIndex) % n`. The recovered mark is zero when the Vervaat index equals `n`. -/
@[simp] theorem markedTreeEquivRotatedDegrees_symm_apply_mark {n : ℕ}
    (w : {w : List ℕ // w.length = n ∧ w.sum + 1 = n}) :
    ((((markedTreeEquivRotatedDegrees n).symm w).2 : Fin n) : ℕ) =
      (n - w.val.vervaatIndex) % n := by
  let p := (markedTreeEquivRotatedDegrees n).symm w
  have hforward : p.1.val.degrees.rotate p.2 = w.val := by
    have h := congrArg Subtype.val ((markedTreeEquivRotatedDegrees n).apply_symm_apply w)
    exact h
  have hmark := mark_eq_complement_vervaatIndex p.1.val p.1.property p.2
  rw [hforward] at hmark
  exact hmark

end TauCeti.PlaneTree
