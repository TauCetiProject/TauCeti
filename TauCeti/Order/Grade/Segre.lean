/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade
import TauCeti.Order.Chain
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
* `TauCeti.SegreProduct.natCard_flag_Icc_eq_mul`: an interval in `P ∗ Q` has as many flags as the
  product of the numbers of flags of its two component intervals.
* `TauCeti.SegreProduct.flagIccEquiv`: the flags of an interval in `P ∗ Q` correspond to pairs of
  flags of its two component intervals.
* `TauCeti.SegreProduct.nonempty_nat_orderEmbedding`: if `P` and `Q` contain infinite ascending
  chains, then so does `P ∗ Q`.
* `TauCeti.segreProductNatOrderIso`: for a `ℕ`-graded partial order `P`, the Segre product `P ∗ ℕ`
  is isomorphic to `P`, via `(p, n) ↦ p` with inverse `p ↦ (p, grade ℕ p)`; in particular
  `ℕ ∗ ℕ ≃o ℕ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18, Example 3.18.3(d).
-/

public section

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

private def projFst {s t : SegreProduct P Q} :
    Set.Icc s t →o Set.Icc (s : P × Q).1 (t : P × Q).1 where
  toFun x :=
    ⟨((x.val : SegreProduct P Q) : P × Q).1, by
      have hx := x.property
      exact ⟨(le_iff.1 hx.1).1, (le_iff.1 hx.2).1⟩⟩
  monotone' := by
    intro x y h
    exact (le_iff.1 (show (x.val : SegreProduct P Q) ≤ y.val from h)).1

private def projSnd {s t : SegreProduct P Q} :
    Set.Icc s t →o Set.Icc (s : P × Q).2 (t : P × Q).2 where
  toFun x :=
    ⟨((x.val : SegreProduct P Q) : P × Q).2, by
      have hx := x.property
      exact ⟨(le_iff.1 hx.1).2, (le_iff.1 hx.2).2⟩⟩
  monotone' := by
    intro x y h
    exact (le_iff.1 (show (x.val : SegreProduct P Q) ≤ y.val from h)).2

private def fstFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F : Flag (Set.Icc s t)) : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1) :=
  Flag.imageOfGrade projFst
    (fun x => by rw [grade_eq_fst]; rfl)
    (by simp) (by simp) hst F

private def sndFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F : Flag (Set.Icc s t)) : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2) :=
  Flag.imageOfGrade projSnd
    (fun x => by rw [grade_eq_snd]; rfl)
    (by rw [grade_eq_snd]) (by rw [grade_eq_snd]) hst F

private lemma mem_fstFlag {s t : SegreProduct P Q} {hst : s ≤ t}
    {F : Flag (Set.Icc s t)} {y : Set.Icc (s : P × Q).1 (t : P × Q).1} :
    y ∈ fstFlag hst F ↔ ∃ x ∈ F, projFst x = y := by
  unfold fstFlag
  rw [Flag.mem_imageOfGrade]

private lemma mem_sndFlag {s t : SegreProduct P Q} {hst : s ≤ t}
    {F : Flag (Set.Icc s t)} {y : Set.Icc (s : P × Q).2 (t : P × Q).2} :
    y ∈ sndFlag hst F ↔ ∃ x ∈ F, projSnd x = y := by
  unfold sndFlag
  rw [Flag.mem_imageOfGrade]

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

private lemma grade_pairOf {s t : SegreProduct P Q}
    (y₁ : Set.Icc (s : P × Q).1 (t : P × Q).1)
    (y₂ : Set.Icc (s : P × Q).2 (t : P × Q).2)
    (hgrade : grade ℕ y₁.val = grade ℕ y₂.val) :
    grade ℕ (pairOf y₁ y₂ hgrade).val = grade ℕ y₁.val := by
  rw [grade_eq_fst]
  rfl

private lemma isChain_pairSet {s t : SegreProduct P Q}
    (F₁ : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1))
    (F₂ : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)) :
    IsChain (· ≤ ·) {x : Set.Icc s t | projFst x ∈ F₁ ∧ projSnd x ∈ F₂} := by
  have le_of_grade_le {x y : Set.Icc s t}
      (hx : projFst x ∈ F₁ ∧ projSnd x ∈ F₂)
      (hy : projFst y ∈ F₁ ∧ projSnd y ∈ F₂)
      (hle : grade ℕ x.val ≤ grade ℕ y.val) : x ≤ y := by
    refine Subtype.coe_le_coe.2 (SegreProduct.le_iff.2 ⟨?_, ?_⟩)
    · have hstrict : StrictMonoOn
          (fun z : Set.Icc (s : P × Q).1 (t : P × Q).1 => grade ℕ (z : P)) F₁ :=
        fun _ _ _ _ h => grade_strictMono h
      have hle' : grade ℕ (projFst x : P) ≤ grade ℕ (projFst y : P) := by
        rw [show (projFst x : P) = ((x.val : P × Q).1) from rfl,
          show (projFst y : P) = ((y.val : P × Q).1) from rfl]
        simpa only [SegreProduct.grade_eq_fst] using hle
      have hcomp := (F₁.chain_le.le_iff_le_of_strictMonoOn hstrict hx.1 hy.1).2 hle'
      exact Subtype.coe_le_coe.1 hcomp
    · have hstrict : StrictMonoOn
          (fun z : Set.Icc (s : P × Q).2 (t : P × Q).2 => grade ℕ (z : Q)) F₂ :=
        fun _ _ _ _ h => grade_strictMono h
      have hle' : grade ℕ (projSnd x : Q) ≤ grade ℕ (projSnd y : Q) := by
        rw [show (projSnd x : Q) = ((x.val : P × Q).2) from rfl,
          show (projSnd y : Q) = ((y.val : P × Q).2) from rfl]
        simpa only [SegreProduct.grade_eq_snd] using hle
      have hcomp := (F₂.chain_le.le_iff_le_of_strictMonoOn hstrict hx.2 hy.2).2 hle'
      exact Subtype.coe_le_coe.1 hcomp
  intro x hx y hy _
  rcases le_total (grade ℕ x.val) (grade ℕ y.val) with hle | hle
  · exact Or.inl (le_of_grade_le hx hy hle)
  · exact Or.inr (le_of_grade_le hy hx hle)

private def pairFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F₁ : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1))
    (F₂ : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)) : Flag (Set.Icc s t) :=
  Flag.ofIsChainOfGrade {x : Set.Icc s t | projFst x ∈ F₁ ∧ projSnd x ∈ F₂}
    (isChain_pairSet F₁ F₂) fun k hak hkb => by
      have hst₁ : (s : P × Q).1 ≤ (t : P × Q).1 := (le_iff.1 hst).1
      have hst₂ : (s : P × Q).2 ≤ (t : P × Q).2 := (le_iff.1 hst).2
      have hak₁ : grade ℕ (s : P × Q).1 ≤ k := by rw [← grade_eq_fst]; exact hak
      have hkb₁ : k ≤ grade ℕ (t : P × Q).1 := by rw [← grade_eq_fst]; exact hkb
      have hak₂ : grade ℕ (s : P × Q).2 ≤ k := by rw [← grade_eq_snd]; exact hak
      have hkb₂ : k ≤ grade ℕ (t : P × Q).2 := by rw [← grade_eq_snd]; exact hkb
      obtain ⟨y₁, ⟨hy₁, hgy₁⟩, -⟩ := F₁.existsUnique_mem_Icc_grade_eq hst₁ hak₁ hkb₁
      obtain ⟨y₂, ⟨hy₂, hgy₂⟩, -⟩ := F₂.existsUnique_mem_Icc_grade_eq hst₂ hak₂ hkb₂
      refine ⟨pairOf y₁ y₂ (hgy₁.trans hgy₂.symm), ⟨?_, ?_⟩, ?_⟩
      · rw [projFst_pairOf]; exact hy₁
      · rw [projSnd_pairOf]; exact hy₂
      · rw [grade_pairOf, hgy₁]

private lemma mem_pairFlag {s t : SegreProduct P Q} {hst : s ≤ t}
    {F₁ : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1)}
    {F₂ : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)} {x : Set.Icc s t} :
    x ∈ pairFlag hst F₁ F₂ ↔ projFst x ∈ F₁ ∧ projSnd x ∈ F₂ := by
  unfold pairFlag
  rw [Flag.mem_ofIsChainOfGrade]
  rfl

private theorem pairFlag_fstFlag_sndFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F : Flag (Set.Icc s t)) :
    pairFlag hst (fstFlag hst F) (sndFlag hst F) = F := by
  refine (Flag.ext (F.maxChain.2
    (pairFlag hst (fstFlag hst F) (sndFlag hst F)).chain_le ?_)).symm
  intro x hx
  change x ∈ pairFlag hst (fstFlag hst F) (sndFlag hst F)
  rw [mem_pairFlag]
  exact ⟨mem_fstFlag.2 ⟨x, hx, rfl⟩, mem_sndFlag.2 ⟨x, hx, rfl⟩⟩

private theorem fstFlag_pairFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F₁ : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1))
    (F₂ : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)) :
    fstFlag hst (pairFlag hst F₁ F₂) = F₁ := by
  refine Flag.ext ((fstFlag hst (pairFlag hst F₁ F₂)).maxChain.2 F₁.chain_le ?_)
  intro y hy
  change y ∈ fstFlag hst (pairFlag hst F₁ F₂) at hy
  rw [mem_fstFlag] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact (mem_pairFlag.1 hx).1

private theorem sndFlag_pairFlag {s t : SegreProduct P Q} (hst : s ≤ t)
    (F₁ : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1))
    (F₂ : Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)) :
    sndFlag hst (pairFlag hst F₁ F₂) = F₂ := by
  refine Flag.ext ((sndFlag hst (pairFlag hst F₁ F₂)).maxChain.2 F₂.chain_le ?_)
  intro y hy
  change y ∈ sndFlag hst (pairFlag hst F₁ F₂) at hy
  rw [mem_sndFlag] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact (mem_pairFlag.1 hx).2

/-- The flags of an interval `[s, t]` of the Segre product `P ∗ Q` correspond to pairs of flags of
the two component intervals. -/
noncomputable def flagIccEquiv {s t : SegreProduct P Q} (hst : s ≤ t) :
    Flag (Set.Icc s t) ≃
      Flag (Set.Icc (s : P × Q).1 (t : P × Q).1) ×
        Flag (Set.Icc (s : P × Q).2 (t : P × Q).2) :=
  { toFun := fun F => (fstFlag hst F, sndFlag hst F)
    invFun := fun p => pairFlag hst p.1 p.2
    left_inv := pairFlag_fstFlag_sndFlag hst
    right_inv := fun p => Prod.ext (fstFlag_pairFlag hst p.1 p.2)
      (sndFlag_pairFlag hst p.1 p.2) }

/-- A flag of the first component interval lies in the first component of `flagIccEquiv` exactly
when it is the first projection of an element of the original flag. -/
@[simp]
theorem mem_flagIccEquiv_fst {s t : SegreProduct P Q} {hst : s ≤ t} {F : Flag (Set.Icc s t)}
    {y : Set.Icc (s : P × Q).1 (t : P × Q).1} :
    y ∈ (flagIccEquiv hst F).1 ↔
      ∃ x ∈ F, (((x : Set.Icc s t).val : P × Q).1 = (y : P)) := by
  change y ∈ fstFlag hst F ↔ _
  rw [mem_fstFlag]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    apply Subtype.ext
    rw [show (projFst x : P) = ((x.val : P × Q).1) from rfl]
    exact hxy

/-- A flag of the second component interval lies in the second component of `flagIccEquiv` exactly
when it is the second projection of an element of the original flag. -/
@[simp]
theorem mem_flagIccEquiv_snd {s t : SegreProduct P Q} {hst : s ≤ t} {F : Flag (Set.Icc s t)}
    {y : Set.Icc (s : P × Q).2 (t : P × Q).2} :
    y ∈ (flagIccEquiv hst F).2 ↔
      ∃ x ∈ F, (((x : Set.Icc s t).val : P × Q).2 = (y : Q)) := by
  change y ∈ sndFlag hst F ↔ _
  rw [mem_sndFlag]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    apply Subtype.ext
    rw [show (projSnd x : Q) = ((x.val : P × Q).2) from rfl]
    exact hxy

/-- An element of `[s, t]` lies in the inverse image under `flagIccEquiv` of a pair of component
flags exactly when its two projections lie in the respective flags. -/
@[simp]
theorem mem_flagIccEquiv_symm {s t : SegreProduct P Q} {hst : s ≤ t}
  {p : Flag (Set.Icc (s : P × Q).1 (t : P × Q).1) ×
      Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)} {x : Set.Icc s t} :
    x ∈ (flagIccEquiv hst).symm p ↔
      (⟨(((x : Set.Icc s t).val : P × Q).1),
          ⟨(SegreProduct.le_iff.1 x.property.1).1,
            (SegreProduct.le_iff.1 x.property.2).1⟩⟩ :
        Set.Icc (s : P × Q).1 (t : P × Q).1) ∈ p.1 ∧
      (⟨(((x : Set.Icc s t).val : P × Q).2),
          ⟨(SegreProduct.le_iff.1 x.property.1).2,
            (SegreProduct.le_iff.1 x.property.2).2⟩⟩ :
        Set.Icc (s : P × Q).2 (t : P × Q).2) ∈ p.2 := by
  change x ∈ pairFlag hst p.1 p.2 ↔ _
  rw [mem_pairFlag]
  rfl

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
  Equiv.toOrderIso
    { toFun := fun x => x.val.1
      invFun := fun p => ⟨(p, grade ℕ p), by simp⟩
      left_inv := fun x => by
        rcases x with ⟨⟨a, b⟩, hab⟩
        simp only [grade_self] at hab
        subst hab
        rfl
      right_inv := fun _ => rfl }
    (fun _ _ h => (SegreProduct.le_iff.1 h).1)
    (fun _ _ h => SegreProduct.le_iff.2 ⟨h, grade_mono h⟩)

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
