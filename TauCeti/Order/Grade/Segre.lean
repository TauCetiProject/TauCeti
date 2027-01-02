/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade
import TauCeti.Order.Flag.Grade

/-!
# Segre products of graded posets

For posets `P` and `Q` graded by `ℕ`, the *Segre product* `P ∗ Q` consists of the pairs `(p, q)` in
`P × Q` whose components have the same grade, with the componentwise order. It is graded by this
common grade, and its minimal elements have grade `0` if those of `P` and `Q` do. This is the
analogue for posets of the Segre product of graded rings. The Segre product of two binomial posets
is again binomial, whereas their product `P × Q`, graded by the sum of the grades, need not be.

## Main definitions

* `TauCeti.SegreProduct P Q`: the pairs in `P × Q` whose components have the same grade.
* `TauCeti.SegreProduct.instGradeOrder`, `TauCeti.SegreProduct.instGradeMinOrder`: its grading by
  `ℕ`.

## Main results

* `TauCeti.SegreProduct.grade_eq_fst`, `TauCeti.SegreProduct.grade_eq_snd`: the grade of an element
  of `P ∗ Q` is the grade of either of its components.
* `TauCeti.SegreProduct.le_iff`, `TauCeti.SegreProduct.lt_iff`, `TauCeti.SegreProduct.covBy_iff`:
  each of `x ≤ y`, `x < y` and `x ⋖ y` holds in `P ∗ Q` exactly when it holds in both components.
* `TauCeti.SegreProduct.card_filter_covBy_Icc`: the elements of an interval covering its bottom are
  the pairs of elements of the component intervals covering the corresponding components.
* `TauCeti.SegreProduct.natCard_flag_Icc_eq_mul`: an interval in `P ∗ Q` has as many flags as the
  product of the numbers of flags of its two component intervals.
* `TauCeti.SegreProduct.nonempty_nat_orderEmbedding`: if `P` and `Q` contain infinite ascending
  chains, then so does `P ∗ Q`.
* `TauCeti.segreProductNatOrderIso`: for a `ℕ`-graded partial order `P`, the Segre product `P ∗ ℕ`
  is isomorphic to `P`, via `(p, n) ↦ p` with inverse `p ↦ (p, grade ℕ p)`; in particular
  `ℕ ∗ ℕ ≃o ℕ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18, Example 3.18.3(d).
-/

public section

open scoped Finset

namespace TauCeti

/-- The *Segre product* `P ∗ Q` of two `ℕ`-graded posets: the pairs in `P × Q` whose components have
the same grade, with the componentwise order. -/
abbrev SegreProduct (P Q : Type*) [Preorder P] [Preorder Q] [GradeOrder ℕ P] [GradeOrder ℕ Q] :
    Type _ :=
  {x : P × Q // grade ℕ x.1 = grade ℕ x.2}

namespace SegreProduct

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

section GradeOrder

variable [GradeOrder ℕ P] [GradeOrder ℕ Q]

/-- In the Segre product, `x ≤ y` exactly when this holds in both components. -/
theorem le_iff {x y : SegreProduct P Q} :
    x ≤ y ↔ (x : P × Q).1 ≤ (y : P × Q).1 ∧ (x : P × Q).2 ≤ (y : P × Q).2 :=
  Subtype.coe_le_coe.symm.trans Prod.le_def

/-- In the Segre product, `x < y` exactly when both components of `x` are less than those of `y`. -/
theorem lt_iff {x y : SegreProduct P Q} :
    x < y ↔ (x : P × Q).1 < (y : P × Q).1 ∧ (x : P × Q).2 < (y : P × Q).2 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    Subtype.coe_lt_coe.1 (Prod.lt_iff.2 (.inl ⟨h.1, h.2.le⟩))⟩
  obtain ⟨h₁, h₂⟩ := le_iff.1 h.le
  -- As `x ≤ y`, each component is unchanged exactly when the common grade is.
  have key : (x : P × Q).1 = (y : P × Q).1 ↔ (x : P × Q).2 = (y : P × Q).2 := by
    rw [← h₁.grade_sub_grade_eq_zero_iff, ← h₂.grade_sub_grade_eq_zero_iff, x.property, y.property]
  exact ⟨h₁.lt_of_ne fun e ↦ h.ne (Subtype.ext (Prod.ext e (key.1 e))),
    h₂.lt_of_ne fun e ↦ h.ne (Subtype.ext (Prod.ext (key.2 e) e))⟩

/-- The grading of the Segre product by the common grade of the two components. -/
instance instGradeOrder : GradeOrder ℕ (SegreProduct P Q) where
  grade x := grade ℕ (x : P × Q).1
  grade_strictMono _ _ h := grade_strictMono (lt_iff.1 h).1
  covBy_grade x y h := by
    -- Covers of the components of `x` below those of `y` form a pair, which is `y` as `x ⋖ y`.
    obtain ⟨h₁, h₂⟩ := lt_iff.1 h.lt
    obtain ⟨u, hxu, huy⟩ := exists_covBy_le_of_lt h₁
    obtain ⟨v, hxv, hvy⟩ := exists_covBy_le_of_lt h₂
    let w : SegreProduct P Q :=
      ⟨(u, v), by rw [hxu.grade_eq_add_one, hxv.grade_eq_add_one, x.property]⟩
    obtain rfl : w = y :=
      eq_of_le_of_not_lt (le_iff.2 ⟨huy, hvy⟩) (h.2 (lt_iff.2 ⟨hxu.lt, hxv.lt⟩))
    exact hxu.grade ℕ

/-- The grade of an element of the Segre product is the grade of its first component. -/
@[simp]
theorem grade_eq_fst (x : SegreProduct P Q) : grade ℕ x = grade ℕ (x : P × Q).1 :=
  (rfl)

/-- The grade of an element of the Segre product is the grade of its second component. -/
theorem grade_eq_snd (x : SegreProduct P Q) : grade ℕ x = grade ℕ (x : P × Q).2 :=
  x.grade_eq_fst.trans x.property

/-- In the Segre product, `x ⋖ y` exactly when both components of `x` are covered by those of
`y`. -/
theorem covBy_iff {x y : SegreProduct P Q} :
    x ⋖ y ↔ (x : P × Q).1 ⋖ (y : P × Q).1 ∧ (x : P × Q).2 ⋖ (y : P × Q).2 := by
  have h₀ := covBy_iff_lt_covBy_grade (𝕆 := ℕ) (a := x) (b := y)
  have h₁ := covBy_iff_lt_covBy_grade (𝕆 := ℕ) (a := (x : P × Q).1) (b := (y : P × Q).1)
  have h₂ := covBy_iff_lt_covBy_grade (𝕆 := ℕ) (a := (x : P × Q).2) (b := (y : P × Q).2)
  rw [← grade_eq_fst, ← grade_eq_fst] at h₁
  rw [← grade_eq_snd, ← grade_eq_snd] at h₂
  rw [h₀, h₁, h₂, lt_iff, and_and_and_comm, and_self]

/-- In the Segre product `P ∗ Q`, the elements of an interval `[s, t]` covering `s` are the pairs of
elements of the component intervals covering the corresponding components of `s`. -/
theorem card_filter_covBy_Icc [LocallyFiniteOrder P] [LocallyFiniteOrder Q]
    [LocallyFiniteOrder (SegreProduct P Q)] (s t : SegreProduct P Q)
    [DecidablePred (s ⋖ ·)]
    [DecidablePred ((s : P × Q).1 ⋖ ·)]
    [DecidablePred ((s : P × Q).2 ⋖ ·)] :
    #{u ∈ Finset.Icc s t | s ⋖ u} =
      #{u ∈ Finset.Icc (s : P × Q).1 (t : P × Q).1 | (s : P × Q).1 ⋖ u} *
        #{v ∈ Finset.Icc (s : P × Q).2 (t : P × Q).2 | (s : P × Q).2 ⋖ v} := by
  classical
  have h : {u ∈ Finset.Icc s t | s ⋖ u} =
      ({u ∈ Finset.Icc (s : P × Q).1 (t : P × Q).1 | (s : P × Q).1 ⋖ u} ×ˢ
        {v ∈ Finset.Icc (s : P × Q).2 (t : P × Q).2 | (s : P × Q).2 ⋖ v}).subtype _ := by
    ext u
    simp only [Finset.mem_subtype, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product,
      SegreProduct.le_iff, SegreProduct.covBy_iff]
    tauto
  rw [h, Finset.card_subtype, Finset.filter_true_of_mem, Finset.card_product]
  intro u hu
  simp only [Finset.mem_product, Finset.mem_filter] at hu
  rw [hu.1.2.grade_eq_add_one, hu.2.2.grade_eq_add_one, s.property]

private def projFst {s t : SegreProduct P Q} (x : Set.Icc s t) :
    Set.Icc (s : P × Q).1 (t : P × Q).1 :=
  ⟨((x.val : SegreProduct P Q) : P × Q).1, by
    have hx := x.property
    exact ⟨(le_iff.1 hx.1).1, (le_iff.1 hx.2).1⟩⟩

private lemma projFst_mono {s t : SegreProduct P Q} :
    Monotone (projFst (P := P) (Q := Q) (s := s) (t := t)) := by
  intro x y h
  have h' : x.val ≤ y.val := h
  exact (le_iff.1 h').1

private def projSnd {s t : SegreProduct P Q} (x : Set.Icc s t) :
    Set.Icc (s : P × Q).2 (t : P × Q).2 :=
  ⟨((x.val : SegreProduct P Q) : P × Q).2, by
    have hx := x.property
    exact ⟨(le_iff.1 hx.1).2, (le_iff.1 hx.2).2⟩⟩

private lemma projSnd_mono {s t : SegreProduct P Q} :
    Monotone (projSnd (P := P) (Q := Q) (s := s) (t := t)) := by
  intro x y h
  have h' : x.val ≤ y.val := h
  exact (le_iff.1 h').2

private lemma isChain_fstFlag {s t : SegreProduct P Q} (F : Flag (Set.Icc s t)) :
    IsChain (· ≤ ·) (projFst '' (F : Set (Set.Icc s t))) :=
  F.chain_le.image ({ toFun := projFst, monotone' := projFst_mono } : OrderHom _ _)

private lemma isChain_sndFlag {s t : SegreProduct P Q} (F : Flag (Set.Icc s t)) :
    IsChain (· ≤ ·) (projSnd '' (F : Set (Set.Icc s t))) :=
  F.chain_le.image ({ toFun := projSnd, monotone' := projSnd_mono } : OrderHom _ _)


private noncomputable def fstFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F : Flag (Set.Icc s t)) : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1) := by
  refine Flag.ofIsChain (projFst '' (F : Set (Set.Icc s t))) (isChain_fstFlag F) ?_
  · intro y hy
    have hk1 : grade ℕ s ≤ grade ℕ y.val := by
      simpa only [grade_eq_fst] using grade_mono y.property.1
    have hk2 : grade ℕ y.val ≤ grade ℕ t := by
      simpa only [grade_eq_fst] using grade_mono y.property.2
    obtain ⟨u, ⟨huF, hgrade⟩, -⟩ := F.existsUnique_mem_Icc_grade_eq hst hk1 hk2
    have hgrade' : grade ℕ y.val = grade ℕ (projFst u).val := by
      rw [show (projFst u).val = ((u.val : SegreProduct P Q) : P × Q).1 from rfl,
        ← grade_eq_fst u.val]
      exact hgrade.symm
    rcases hy (projFst u) ⟨u, huF, rfl⟩ with h | h
    · have hyu : y = projFst u := by
        apply Subtype.ext
        have h' : y.val ≤ (projFst u).val := h
        refine le_antisymm h' ?_
        by_contra hnot
        have hne : y.val ≠ (projFst u).val := fun heq => hnot (le_of_eq heq.symm)
        have hlt : y.val < (projFst u).val := h'.lt_of_ne hne
        exact (grade_strictMono hlt).ne hgrade'
      exact ⟨u, huF, hyu.symm⟩
    · have hyu : projFst u = y := by
        apply Subtype.ext
        have h' : (projFst u).val ≤ y.val := h
        refine le_antisymm h' ?_
        by_contra hnot
        have hne : (projFst u).val ≠ y.val := fun heq => hnot (le_of_eq heq.symm)
        have hlt : (projFst u).val < y.val := h'.lt_of_ne hne
        exact (grade_strictMono hlt).ne hgrade'.symm
      exact ⟨u, huF, hyu⟩

private noncomputable def sndFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F : Flag (Set.Icc s t)) : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2) := by
  refine Flag.ofIsChain (projSnd '' (F : Set (Set.Icc s t))) (isChain_sndFlag F) ?_
  · intro y hy
    have hk1 : grade ℕ s ≤ grade ℕ y.val := by
      simpa only [grade_eq_snd] using grade_mono y.property.1
    have hk2 : grade ℕ y.val ≤ grade ℕ t := by
      simpa only [grade_eq_snd] using grade_mono y.property.2
    obtain ⟨u, ⟨huF, hgrade⟩, -⟩ := F.existsUnique_mem_Icc_grade_eq hst hk1 hk2
    have hgrade' : grade ℕ y.val = grade ℕ (projSnd u).val := by
      rw [show (projSnd u).val = ((u.val : SegreProduct P Q) : P × Q).2 from rfl,
        ← grade_eq_snd u.val]
      exact hgrade.symm
    rcases hy (projSnd u) ⟨u, huF, rfl⟩ with h | h
    · have hyu : y = projSnd u := by
        apply Subtype.ext
        have h' : y.val ≤ (projSnd u).val := h
        refine le_antisymm h' ?_
        by_contra hnot
        have hne : y.val ≠ (projSnd u).val := fun heq => hnot (le_of_eq heq.symm)
        have hlt : y.val < (projSnd u).val := h'.lt_of_ne hne
        exact (grade_strictMono hlt).ne hgrade'
      exact ⟨u, huF, hyu.symm⟩
    · have hyu : projSnd u = y := by
        apply Subtype.ext
        have h' : (projSnd u).val ≤ y.val := h
        refine le_antisymm h' ?_
        by_contra hnot
        have hne : (projSnd u).val ≠ y.val := fun heq => hnot (le_of_eq heq.symm)
        have hlt : (projSnd u).val < y.val := h'.lt_of_ne hne
        exact (grade_strictMono hlt).ne hgrade'.symm
      exact ⟨u, huF, hyu⟩

private lemma mem_fstFlag {s t : SegreProduct P Q} {hst : s ≤ t}
    {F : Flag (Set.Icc s t)} {y : Set.Icc (s : P × Q).1 (t : P × Q).1} :
    y ∈ fstFlag hst F ↔ ∃ x ∈ F, projFst x = y := by
  unfold fstFlag
  rw [Flag.mem_ofIsChain]
  rfl

private lemma mem_sndFlag {s t : SegreProduct P Q} {hst : s ≤ t}
    {F : Flag (Set.Icc s t)} {y : Set.Icc (s : P × Q).2 (t : P × Q).2} :
    y ∈ sndFlag hst F ↔ ∃ x ∈ F, projSnd x = y := by
  unfold sndFlag
  rw [Flag.mem_ofIsChain]
  rfl

private noncomputable def pairOf {s t : SegreProduct P Q}
    (y₁ : Set.Icc (s : P × Q).1 (t : P × Q).1)
    (y₂ : Set.Icc (s : P × Q).2 (t : P × Q).2)
    (hgrade : grade ℕ y₁.val = grade ℕ y₂.val) : Set.Icc s t :=
  ⟨⟨(y₁.val, y₂.val), hgrade⟩, by
    exact ⟨le_iff.2 ⟨y₁.property.1, y₂.property.1⟩,
      le_iff.2 ⟨y₁.property.2, y₂.property.2⟩⟩⟩

private lemma projFst_pairOf {s t : SegreProduct P Q}
    (y₁ : Set.Icc (s : P × Q).1 (t : P × Q).1)
    (y₂ : Set.Icc (s : P × Q).2 (t : P × Q).2)
    (hgrade : grade ℕ y₁.val = grade ℕ y₂.val) :
    projFst (pairOf y₁ y₂ hgrade) = y₁ := by
  apply Subtype.ext
  rfl

private lemma projSnd_pairOf {s t : SegreProduct P Q}
    (y₁ : Set.Icc (s : P × Q).1 (t : P × Q).1)
    (y₂ : Set.Icc (s : P × Q).2 (t : P × Q).2)
    (hgrade : grade ℕ y₁.val = grade ℕ y₂.val) :
    projSnd (pairOf y₁ y₂ hgrade) = y₂ := by
  apply Subtype.ext
  rfl

private lemma exists_pair_fst {s t : SegreProduct P Q} (hst : s ≤ t)
    (F₂ : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2))
    (y₁ : Set.Icc (s : P × Q).1 (t : P × Q).1) :
    ∃ y₂ : Set.Icc (s : P × Q).2 (t : P × Q).2,
      y₂ ∈ F₂ ∧ grade ℕ y₁.val = grade ℕ y₂.val := by
  have hst₂ : (s : P × Q).2 ≤ (t : P × Q).2 := (le_iff.1 hst).2
  have hk1 : grade ℕ (s : P × Q).2 ≤ grade ℕ y₁.val := by
    rw [s.property.symm]
    exact grade_mono y₁.property.1
  have hk2 : grade ℕ y₁.val ≤ grade ℕ (t : P × Q).2 := by
    rw [← t.property]
    exact grade_mono y₁.property.2
  obtain ⟨y₂, ⟨hy₂, hgrade₂⟩, -⟩ := F₂.existsUnique_mem_Icc_grade_eq hst₂ hk1 hk2
  exact ⟨y₂, hy₂, hgrade₂.symm⟩

private lemma exists_pair_snd {s t : SegreProduct P Q} (hst : s ≤ t)
    (F₁ : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1))
    (y₂ : Set.Icc (s : P × Q).2 (t : P × Q).2) :
    ∃ y₁ : Set.Icc (s : P × Q).1 (t : P × Q).1,
      y₁ ∈ F₁ ∧ grade ℕ y₁.val = grade ℕ y₂.val := by
  have hst₁ : (s : P × Q).1 ≤ (t : P × Q).1 := (le_iff.1 hst).1
  have hk1 : grade ℕ (s : P × Q).1 ≤ grade ℕ y₂.val := by
    rw [s.property]
    exact grade_mono y₂.property.1
  have hk2 : grade ℕ y₂.val ≤ grade ℕ (t : P × Q).1 := by
    rw [t.property]
    exact grade_mono y₂.property.2
  obtain ⟨y₁, ⟨hy₁, hgrade₁⟩, -⟩ := F₁.existsUnique_mem_Icc_grade_eq hst₁ hk1 hk2
  exact ⟨y₁, hy₁, hgrade₁⟩

private lemma comparable_of_proj_comparable {x y : SegreProduct P Q}
    (h₁ : ((x : P × Q).1 ≤ (y : P × Q).1 ∨ (y : P × Q).1 ≤ (x : P × Q).1))
    (h₂ : ((x : P × Q).2 ≤ (y : P × Q).2 ∨ (y : P × Q).2 ≤ (x : P × Q).2)) :
    x ≤ y ∨ y ≤ x := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (le_iff.2 ⟨h₁, h₂⟩)
  · have hle : grade ℕ x ≤ grade ℕ y := by
      rw [grade_eq_fst, grade_eq_fst]
      exact grade_mono h₁
    have hge : grade ℕ y ≤ grade ℕ x := by
      rw [grade_eq_snd, grade_eq_snd]
      exact grade_mono h₂
    have hgrade : grade ℕ x = grade ℕ y := le_antisymm hle hge
    have h2' : (x : P × Q).2 ≤ (y : P × Q).2 := by
      by_contra hnot
      have hne : (y : P × Q).2 ≠ (x : P × Q).2 := fun heq => hnot (le_of_eq heq.symm)
      have hlt : (y : P × Q).2 < (x : P × Q).2 := h₂.lt_of_ne hne
      have hltg : grade ℕ (y : P × Q).2 < grade ℕ (x : P × Q).2 := grade_strictMono hlt
      rw [← grade_eq_snd, ← grade_eq_snd] at hltg
      exact hltg.ne hgrade.symm
    exact Or.inl (le_iff.2 ⟨h₁, h2'⟩)
  · have hle : grade ℕ y ≤ grade ℕ x := by
      rw [grade_eq_fst, grade_eq_fst]
      exact grade_mono h₁
    have hge : grade ℕ x ≤ grade ℕ y := by
      rw [grade_eq_snd, grade_eq_snd]
      exact grade_mono h₂
    have hgrade : grade ℕ x = grade ℕ y := le_antisymm hge hle
    have h2' : (y : P × Q).2 ≤ (x : P × Q).2 := by
      by_contra hnot
      have hne : (x : P × Q).2 ≠ (y : P × Q).2 := fun heq => hnot (le_of_eq heq.symm)
      have hlt : (x : P × Q).2 < (y : P × Q).2 := h₂.lt_of_ne hne
      have hltg : grade ℕ (x : P × Q).2 < grade ℕ (y : P × Q).2 := grade_strictMono hlt
      rw [← grade_eq_snd, ← grade_eq_snd] at hltg
      exact hltg.ne hgrade
    exact Or.inr (le_iff.2 ⟨h₁, h2'⟩)
  · exact Or.inr (le_iff.2 ⟨h₁, h₂⟩)

private lemma isChain_pairSet {s t : SegreProduct P Q}
    (F₁ : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1))
    (F₂ : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)) :
    IsChain (· ≤ ·) {x : Set.Icc s t | projFst x ∈ F₁ ∧ projSnd x ∈ F₂} := by
  intro x hx y hy _
  exact comparable_of_proj_comparable (F₁.le_or_le hx.1 hy.1) (F₂.le_or_le hx.2 hy.2)

private noncomputable def pairFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F₁ : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1))
    (F₂ : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)) : Flag (Set.Icc s t) := by
  refine Flag.ofIsChain {x : Set.Icc s t | projFst x ∈ F₁ ∧ projSnd x ∈ F₂}
    (isChain_pairSet F₁ F₂) ?_
  · intro x hx
    constructor
    · rw [Flag.mem_iff_forall_le_or_ge]
      intro y₁ hy₁
      obtain ⟨y₂, hy₂, hgrade⟩ := exists_pair_fst hst F₂ y₁
      let y := pairOf y₁ y₂ hgrade
      have hyS : y ∈ {z : Set.Icc s t | projFst z ∈ F₁ ∧ projSnd z ∈ F₂} :=
        ⟨by rw [projFst_pairOf]; exact hy₁, by rw [projSnd_pairOf]; exact hy₂⟩
      rcases hx y hyS with h | h
      · exact Or.inl (by simpa [y, projFst_pairOf] using projFst_mono h)
      · exact Or.inr (by simpa [y, projFst_pairOf] using projFst_mono h)
    · rw [Flag.mem_iff_forall_le_or_ge]
      intro y₂ hy₂
      obtain ⟨y₁, hy₁, hgrade⟩ := exists_pair_snd hst F₁ y₂
      let y := pairOf y₁ y₂ hgrade
      have hyS : y ∈ {z : Set.Icc s t | projFst z ∈ F₁ ∧ projSnd z ∈ F₂} :=
        ⟨by rw [projFst_pairOf]; exact hy₁, by rw [projSnd_pairOf]; exact hy₂⟩
      rcases hx y hyS with h | h
      · exact Or.inl (by simpa [y, projSnd_pairOf] using projSnd_mono h)
      · exact Or.inr (by simpa [y, projSnd_pairOf] using projSnd_mono h)

private lemma mem_pairFlag {s t : SegreProduct P Q} {hst : s ≤ t}
    {F₁ : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1)}
    {F₂ : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)} {x : Set.Icc s t} :
    x ∈ pairFlag hst F₁ F₂ ↔ projFst x ∈ F₁ ∧ projSnd x ∈ F₂ := by
  unfold pairFlag
  rw [Flag.mem_ofIsChain]
  rfl

private theorem pairFlag_fstFlag_sndFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F : Flag (Set.Icc s t)) :
    pairFlag hst (fstFlag hst F) (sndFlag hst F) = F := by
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    have hpair := (mem_pairFlag.1 hx)
    have hx1 := hpair.1
    have hx2 := hpair.2
    rw [Flag.mem_iff_forall_le_or_ge]
    intro w hw
    have hw1 : projFst w ∈ fstFlag hst F := (mem_fstFlag.2 ⟨w, hw, rfl⟩)
    have hw2 : projSnd w ∈ sndFlag hst F := (mem_sndFlag.2 ⟨w, hw, rfl⟩)
    exact comparable_of_proj_comparable ((fstFlag hst F).le_or_le hx1 hw1)
      ((sndFlag hst F).le_or_le hx2 hw2)
  · intro hx
    rw [mem_pairFlag]
    exact ⟨(mem_fstFlag.2 ⟨x, hx, rfl⟩), (mem_sndFlag.2 ⟨x, hx, rfl⟩)⟩

private theorem fstFlag_pairFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F₁ : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1))
    (F₂ : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)) :
    fstFlag hst (pairFlag hst F₁ F₂) = F₁ := by
  apply SetLike.ext
  intro y
  rw [mem_fstFlag]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_pairFlag.1 hx).1
  · intro hy
    obtain ⟨y₂, hy₂, hgrade⟩ := exists_pair_fst hst F₂ y
    refine ⟨pairOf y y₂ hgrade, ?_, projFst_pairOf y y₂ hgrade⟩
    rw [mem_pairFlag]
    exact ⟨by rw [projFst_pairOf]; exact hy,
      by rw [projSnd_pairOf]; exact hy₂⟩

private theorem sndFlag_pairFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F₁ : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1))
    (F₂ : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)) :
    sndFlag hst (pairFlag hst F₁ F₂) = F₂ := by
  apply SetLike.ext
  intro y
  rw [mem_sndFlag]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_pairFlag.1 hx).2
  · intro hy
    obtain ⟨y₁, hy₁, hgrade⟩ := exists_pair_snd hst F₁ y
    refine ⟨pairOf y₁ y hgrade, ?_, projSnd_pairOf y₁ y hgrade⟩
    rw [mem_pairFlag]
    exact ⟨by rw [projFst_pairOf]; exact hy₁,
      by rw [projSnd_pairOf]; exact hy⟩

private noncomputable def flagIccEquiv {s t : SegreProduct P Q} (hst : s ≤ t) :
    Flag (Set.Icc s t) ≃
      Flag (Set.Icc (s : P × Q).1 (t : P × Q).1) ×
        Flag (Set.Icc (s : P × Q).2 (t : P × Q).2) :=
  { toFun := fun F => (fstFlag hst F, sndFlag hst F)
    invFun := fun p => pairFlag hst p.1 p.2
    left_inv := pairFlag_fstFlag_sndFlag hst
    right_inv := fun p => Prod.ext (fstFlag_pairFlag hst p.1 p.2)
      (sndFlag_pairFlag hst p.1 p.2) }

/-- An interval `[s, t]` of the Segre product `P ∗ Q` has as many flags as the product of the
numbers of flags of the two component intervals. -/
theorem natCard_flag_Icc_eq_mul {s t : SegreProduct P Q} (hst : s ≤ t) :
    Nat.card (Flag (Set.Icc s t)) =
      Nat.card (Flag (Set.Icc (s : P × Q).1 (t : P × Q).1)) *
        Nat.card (Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (flagIccEquiv hst)

/-- If `P` and `Q` contain infinite ascending chains, then so does their Segre product. -/
theorem nonempty_nat_orderEmbedding (hP : Nonempty (ℕ ↪o P)) (hQ : Nonempty (ℕ ↪o Q)) :
    Nonempty (ℕ ↪o SegreProduct P Q) := by
  obtain ⟨f⟩ := hP
  obtain ⟨g⟩ := hQ
  -- Pair two chains without gaps which start at the same grade.
  obtain ⟨u, hu⟩ := f.exists_grade_eq_add (le_max_left _ (grade ℕ (g 0)))
  obtain ⟨v, hv⟩ := g.exists_grade_eq_add (le_max_right (grade ℕ (f 0)) _)
  exact ⟨.ofStrictMono (fun n ↦ ⟨(u n, v n), (hu n).trans (hv n).symm⟩) fun _ _ h ↦
    lt_iff.2 ⟨u.strictMono h, v.strictMono h⟩⟩

end GradeOrder

section GradeMinOrder

variable [GradeMinOrder ℕ P] [GradeMinOrder ℕ Q]

/-- If `P` and `Q` have least elements, then so does their Segre product: it is the pair of these
elements, which both have grade `0`. -/
instance instOrderBot [OrderBot P] [OrderBot Q] : OrderBot (SegreProduct P Q) :=
  Subtype.orderBot (by simp)

/-- If the minimal elements of `P` and `Q` have grade `0`, then so do those of their Segre
product. -/
instance instGradeMinOrder : GradeMinOrder ℕ (SegreProduct P Q) where
  isMin_grade x hx := by
    obtain ⟨u, hux, hu⟩ := exists_le_grade_eq (Nat.zero_le (grade ℕ (x : P × Q).1))
    obtain ⟨v, hvx, hv⟩ := exists_le_grade_eq (Nat.zero_le (grade ℕ (x : P × Q).2))
    -- The pair `(u, v)` lies below the minimal element `x`, so it is `x`.
    have hxu := le_iff.1 (hx (b := ⟨(u, v), hu.trans hv.symm⟩) (le_iff.2 ⟨hux, hvx⟩))
    exact isMin_iff_eq_bot.2 ((grade_eq_fst x).trans (by rw [hux.antisymm' hxu.1, hu, bot_eq_zero]))

end GradeMinOrder

end SegreProduct

/-- For a `ℕ`-graded partial order `P`, the order isomorphism from the Segre product `P ∗ ℕ` to `P`
sending `(p, n)` to `p`, with inverse `p ↦ (p, grade ℕ p)`. -/
def segreProductNatOrderIso (P : Type*) [PartialOrder P] [GradeOrder ℕ P] :
    SegreProduct P ℕ ≃o P :=
  { toFun := fun x => x.val.1
    invFun := fun p => ⟨(p, grade ℕ p), by simp⟩
    left_inv := fun x => by
      rcases x with ⟨⟨a, b⟩, hab⟩
      simp only [grade_self] at hab
      subst hab
      rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by
      intro x y
      constructor
      · intro h
        have hx : grade ℕ (x : P × ℕ).1 = (x : P × ℕ).2 := by simpa using x.property
        have hy : grade ℕ (y : P × ℕ).1 = (y : P × ℕ).2 := by simpa using y.property
        refine SegreProduct.le_iff.2 ⟨h, ?_⟩
        rw [← hx, ← hy]
        exact grade_mono h
      · intro h
        exact (SegreProduct.le_iff.1 h).1 }

/-- The order isomorphism `P ∗ ℕ ≃o P` sends `(p, n)` to `p`. -/
@[simp]
theorem segreProductNatOrderIso_apply {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
    (x : SegreProduct P ℕ) :
    segreProductNatOrderIso P x = x.val.1 :=
  (rfl)

/-- The inverse of the order isomorphism `P ∗ ℕ ≃o P` sends `p` to `(p, grade ℕ p)`. -/
@[simp]
theorem segreProductNatOrderIso_symm_apply {P : Type*} [PartialOrder P] [GradeOrder ℕ P] (p : P) :
    (segreProductNatOrderIso P).symm p = ⟨(p, grade ℕ p), by simp⟩ :=
  (rfl)

end TauCeti
