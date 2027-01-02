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
* `TauCeti.SegreProduct.natCard_flag_Icc_eq_mul`: an interval of length two in `P ∗ Q` has as many
  flags as the product of the numbers of flags of its two component intervals.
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

open scoped Classical in
/-- In the Segre product `P ∗ Q`, the elements of an interval `[s, t]` covering `s` are the pairs of
elements of the component intervals covering the corresponding components of `s`. -/
theorem card_filter_covBy_Icc [LocallyFiniteOrder P] [LocallyFiniteOrder Q]
    [LocallyFiniteOrder (SegreProduct P Q)] (s t : SegreProduct P Q) :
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

open scoped Classical in
/-- A length-two interval `[s, t]` of the Segre product `P ∗ Q` has as many flags as the product of
the numbers of flags of the two component intervals. -/
theorem natCard_flag_Icc_eq_mul [LocallyFiniteOrder P] [LocallyFiniteOrder Q]
    {s t : SegreProduct P Q}
    (hst : s ≤ t) (hgrade : grade ℕ t = grade ℕ s + 2) :
    Nat.card (Flag (Set.Icc s t)) =
      Nat.card (Flag (Set.Icc (s : P × Q).1 (t : P × Q).1)) *
        Nat.card (Flag (Set.Icc (s : P × Q).2 (t : P × Q).2)) := by
  classical
  have hst₁ : (s : P × Q).1 ≤ (t : P × Q).1 := (SegreProduct.le_iff.1 hst).1
  have hst₂ : (s : P × Q).2 ≤ (t : P × Q).2 := (SegreProduct.le_iff.1 hst).2
  have hgr₁ : grade ℕ (t : P × Q).1 = grade ℕ (s : P × Q).1 + 2 := by
    simpa only [SegreProduct.grade_eq_fst] using hgrade
  have hgr₂ : grade ℕ (t : P × Q).2 = grade ℕ (s : P × Q).2 + 2 := by
    simpa only [SegreProduct.grade_eq_snd] using hgrade
  have hcover : #{u ∈ Finset.Icc s t | grade ℕ u = grade ℕ s + 1} =
      #{u ∈ Finset.Icc s t | s ⋖ u} := by
    congr 1
    exact Finset.filter_congr fun u hu =>
      ((Finset.mem_Icc.1 hu).1.covBy_iff_grade_eq_add_one).symm
  have hcover₁ : #{u ∈ Finset.Icc (s : P × Q).1 (t : P × Q).1 |
        grade ℕ u = grade ℕ (s : P × Q).1 + 1} =
      #{u ∈ Finset.Icc (s : P × Q).1 (t : P × Q).1 | (s : P × Q).1 ⋖ u} := by
    congr 1
    exact Finset.filter_congr fun u hu =>
      ((Finset.mem_Icc.1 hu).1.covBy_iff_grade_eq_add_one).symm
  have hcover₂ : #{u ∈ Finset.Icc (s : P × Q).2 (t : P × Q).2 |
        grade ℕ u = grade ℕ (s : P × Q).2 + 1} =
      #{u ∈ Finset.Icc (s : P × Q).2 (t : P × Q).2 | (s : P × Q).2 ⋖ u} := by
    congr 1
    exact Finset.filter_congr fun u hu =>
      ((Finset.mem_Icc.1 hu).1.covBy_iff_grade_eq_add_one).symm
  rw [hst.natCard_flag_Icc_eq_card_filter_grade hgrade,
    hst₁.natCard_flag_Icc_eq_card_filter_grade hgr₁,
    hst₂.natCard_flag_Icc_eq_card_filter_grade hgr₂,
    hcover, card_filter_covBy_Icc, hcover₁, hcover₂]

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
-- `@[expose]` is forced by the exported `rfl`-unfold evaluation lemmas below: public theorems
-- proved by unfolding the body require the body to be exposed.
@[expose]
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
  rfl

/-- The inverse of the order isomorphism `P ∗ ℕ ≃o P` sends `p` to `(p, grade ℕ p)`. -/
@[simp]
theorem segreProductNatOrderIso_symm_apply {P : Type*} [PartialOrder P] [GradeOrder ℕ P] (p : P) :
    (segreProductNatOrderIso P).symm p = ⟨(p, grade ℕ p), by simp⟩ :=
  rfl

end TauCeti
