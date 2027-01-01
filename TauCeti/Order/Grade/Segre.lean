/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade
import TauCeti.Order.Flag.Grade
import TauCeti.Order.Grade.Height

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
* `TauCeti.SegreProduct.nonempty_nat_orderEmbedding`: if `P` and `Q` contain infinite ascending
  chains, then so does `P ∗ Q`.
* `TauCeti.segreProductNatOrderIso`: the Segre product `ℕ ∗ ℕ` is isomorphic to `ℕ`, via
  `(n, n) ↦ n` with inverse `n ↦ (n, n)`.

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

/-- The order isomorphism from the Segre product `ℕ ∗ ℕ` to `ℕ` sending `(n, n)` to `n`, with
inverse `n ↦ (n, n)`. -/
def segreProductNatOrderIso : SegreProduct ℕ ℕ ≃o ℕ :=
  (StrictMono.orderIsoOfRightInverse
    (fun n : ℕ => (⟨(n, n), by simp⟩ : SegreProduct ℕ ℕ))
    (fun _ _ h => SegreProduct.lt_iff.2 ⟨h, h⟩)
    (fun x => x.val.1) fun x => by
      rcases x with ⟨⟨a, b⟩, hab⟩
      simp only [grade_self] at hab
      subst hab
      rfl).symm

/-- The order isomorphism `ℕ ∗ ℕ ≃o ℕ` sends `(m, n)` to `m`. -/
@[simp]
theorem segreProductNatOrderIso_apply (x : SegreProduct ℕ ℕ) :
    segreProductNatOrderIso x = x.val.1 := by
  simpa only [grade_self, SegreProduct.grade_eq_fst] using
    OrderIso.grade_apply segreProductNatOrderIso x

/-- The inverse of the order isomorphism `ℕ ∗ ℕ ≃o ℕ` sends `n` to `(n, n)`. -/
@[simp]
theorem segreProductNatOrderIso_symm_apply (n : ℕ) :
    segreProductNatOrderIso.symm n = ⟨(n, n), by simp⟩ := by
  apply segreProductNatOrderIso.injective
  rw [segreProductNatOrderIso.apply_symm_apply, segreProductNatOrderIso_apply]

end TauCeti
