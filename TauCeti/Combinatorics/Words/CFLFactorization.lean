/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Lyndon

/-!
# Chen–Fox–Lyndon factorization

Every finite word over a linearly ordered alphabet has a unique factorization into
Lyndon words in nonincreasing lexicographic order. The last factor is the least
nonempty suffix of the word. This identifies the factors intrinsically and allows
the factorization to be recovered by successively removing least suffixes.

## References

* Darij Grinberg and Victor Reiner, *Hopf Algebras in Combinatorics*,
  arXiv:1409.8356v7, Definition 6.1.25, Theorem 6.1.27 and Lemma 6.1.28.
-/

public section

namespace List

variable {α : Type*} [LinearOrder α] {w u v x : List α} {l m : List (List α)}

/-- A Chen–Fox–Lyndon factorization consists of Lyndon words in nonincreasing
lexicographic order whose concatenation is the given word. -/
structure IsCFLFactorization (w : List α) (l : List (List α)) : Prop where
  /-- Each factor is a Lyndon word. -/
  isLyndon : ∀ x ∈ l, x.IsLyndon
  /-- The factors are nonincreasing. -/
  pairwise : l.Pairwise (· ≥ ·)
  /-- Concatenating the factors recovers the word. -/
  flatten_eq : l.flatten = w

/-- Only the empty word has an empty Chen–Fox–Lyndon factorization. -/
@[simp] theorem isCFLFactorization_nil_iff : IsCFLFactorization w [] ↔ w = [] := by
  constructor
  · exact fun h ↦ h.flatten_eq.symm
  · rintro rfl
    exact ⟨by simp, by simp, rfl⟩

/-- The empty word has only the empty Chen–Fox–Lyndon factorization. -/
@[simp] theorem isCFLFactorization_nil_left_iff : IsCFLFactorization [] l ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons a l =>
      have ha := h.isLyndon a (by simp)
      have heq := h.flatten_eq
      simp only [flatten_cons, append_eq_nil_iff] at heq
      exact (ha.ne_nil heq.1).elim
  · rintro rfl
    simp

/-- Appending a last factor is valid exactly when it is Lyndon and no larger
than any of the preceding factors. -/
@[simp] theorem isCFLFactorization_append_singleton_iff :
    IsCFLFactorization (u ++ v) (l ++ [v]) ↔
      IsCFLFactorization u l ∧ v.IsLyndon ∧ ∀ x ∈ l, v ≤ x := by
  constructor
  · intro h
    have hp := pairwise_append.mp h.pairwise
    refine ⟨⟨fun x hx ↦ h.isLyndon x (mem_append_left _ hx), hp.1, ?_⟩,
      h.isLyndon v (by simp), fun x hx ↦ hp.2.2 x hx v (by simp)⟩
    simpa using h.flatten_eq
  · rintro ⟨h, hv, hle⟩
    refine ⟨?_, ?_, by simp [h.flatten_eq]⟩
    · intro x hx
      rcases mem_append.mp hx with hx | hx
      · exact h.isLyndon x hx
      · simpa using (mem_singleton.mp hx ▸ hv)
    · exact pairwise_append.mpr ⟨h.pairwise, by simp, by simpa using hle⟩

/-- A one-factor Chen–Fox–Lyndon factorization is exactly a Lyndon word itself. -/
@[simp] theorem isCFLFactorization_singleton_iff :
    IsCFLFactorization w [v] ↔ w = v ∧ v.IsLyndon := by
  constructor
  · intro h
    exact ⟨by simpa using h.flatten_eq.symm, h.isLyndon v (by simp)⟩
  · rintro ⟨rfl, hv⟩
    exact ⟨by simpa, by simp, by simp⟩

/-- The last factor of a Chen–Fox–Lyndon factorization is at most every nonempty
suffix of the word. -/
theorem IsCFLFactorization.le_of_suffix (h : IsCFLFactorization w (l ++ [v]))
    (hs : x <:+ w) (hx : x ≠ []) : v ≤ x := by
  induction l generalizing w x with
  | nil =>
    obtain ⟨heq, hv⟩ := isCFLFactorization_singleton_iff.mp h
    rw [heq] at hs
    rcases eq_or_ne x v with rfl | hne
    · exact le_rfl
    · exact (hv.lt_of_suffix hs hx hne).le
  | cons a l ih =>
    have ha := h.isLyndon a (by simp)
    have htail : IsCFLFactorization (l.flatten ++ v) (l ++ [v]) := by
      refine ⟨fun x hx ↦ h.isLyndon x (by simp [hx]), h.pairwise.tail, by simp⟩
    have hva : v ≤ a := (pairwise_cons.mp h.pairwise).1 v (by simp)
    have hw : w = a ++ (l.flatten ++ v) := by simpa using h.flatten_eq.symm
    rw [hw] at hs
    rcases suffix_or_suffix_of_suffix hs (suffix_append a (l.flatten ++ v)) with hxTail | hTailx
    · exact ih htail hxTail hx
    · obtain ⟨t, rfl⟩ := hTailx
      rcases eq_or_ne t [] with rfl | ht
      · exact ih htail suffix_rfl hx
      have htpre : t <:+ a := suffix_append_self_iff.mp hs
      have hat : a ≤ t := by
        rcases eq_or_ne t a with rfl | hne
        · exact le_rfl
        · exact (ha.lt_of_suffix htpre ht hne).le
      exact hva.trans (hat.trans (prefix_append t _).le')

/-- Two Chen–Fox–Lyndon factorizations of the same word have identical factors. -/
theorem IsCFLFactorization.eq (h : IsCFLFactorization w l)
    (h' : IsCFLFactorization w m) : l = m := by
  induction l using reverseRecOn generalizing w m with
  | nil =>
    have hw := isCFLFactorization_nil_iff.mp h
    subst w
    exact (isCFLFactorization_nil_left_iff.mp h').symm
  | append_singleton l v ih =>
    rcases eq_nil_or_concat m with rfl | ⟨k, z, rfl⟩
    · have hw := isCFLFactorization_nil_iff.mp h'
      subst w
      have := isCFLFactorization_nil_left_iff.mp h
      simp at this
    simp only [concat_eq_append] at h' ⊢
    have hv := h.isLyndon v (by simp)
    have hz := h'.isLyndon z (by simp)
    have hvs : v <:+ w := by
      rw [← h.flatten_eq]
      simp
    have hzs : z <:+ w := by
      rw [← h'.flatten_eq]
      simp
    have hvz : v = z := le_antisymm (h.le_of_suffix hzs hz.ne_nil)
      (h'.le_of_suffix hvs hv.ne_nil)
    subst z
    have heq : l.flatten = k.flatten := by
      simpa using h.flatten_eq.trans h'.flatten_eq.symm
    have hl : IsCFLFactorization l.flatten l :=
      ⟨fun x hx ↦ h.isLyndon x (mem_append_left _ hx),
        (pairwise_append.mp h.pairwise).1, rfl⟩
    have hk : IsCFLFactorization l.flatten k :=
      ⟨fun x hx ↦ h'.isLyndon x (mem_append_left _ hx),
        (pairwise_append.mp h'.pairwise).1, heq.symm⟩
    exact congrArg (· ++ [v]) (ih hl hk)

/-- Every word has a unique factorization into Lyndon words in nonincreasing
lexicographic order (the Chen–Fox–Lyndon theorem). -/
theorem existsUnique_isCFLFactorization (w : List α) :
    ∃! l, IsCFLFactorization w l := by
  suffices hex : ∃ l, IsCFLFactorization w l from
    let ⟨l, hl⟩ := hex
    ⟨l, hl, fun m hm ↦ hm.eq hl⟩
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    subst n
    rcases eq_or_ne w [] with rfl | hw
    · exact ⟨[], by simp⟩
    obtain ⟨v, ⟨u, rfl⟩, hv, hmin⟩ := exists_isLyndon_suffix_le hw
    have hu : u.length < (u ++ v).length := by
      simpa [length_pos_iff] using hv.ne_nil
    obtain ⟨l, hl⟩ := ih u.length hu u rfl
    refine ⟨l ++ [v], isCFLFactorization_append_singleton_iff.mpr ⟨hl, hv, ?_⟩⟩
    rcases eq_nil_or_concat l with rfl | ⟨k, z, rfl⟩
    · simp
    simp only [concat_eq_append] at hl ⊢
    have hz := hl.isLyndon z (by simp)
    have hzs : z ++ v <:+ u ++ v := by
      rw [← hl.flatten_eq]
      simp only [flatten_append, flatten_singleton, suffix_append_self_iff]
      exact suffix_append _ _
    have hvz : v ≤ z := by
      apply le_of_not_gt
      intro hlt
      exact not_lt_of_ge (hmin _ hzs (by simp [hv.ne_nil]))
        ((hv.append_lt_iff hz.ne_nil).mpr hlt)
    intro x hx
    rcases mem_append.mp hx with hx | hx
    · exact hvz.trans ((pairwise_append.mp hl.pairwise).2.2 x hx z (by simp))
    · obtain rfl := mem_singleton.mp hx
      exact hvz

end List
