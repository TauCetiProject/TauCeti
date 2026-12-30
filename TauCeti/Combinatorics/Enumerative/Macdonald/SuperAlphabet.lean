/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macdonald.AttackCharacteristic
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.Finset.Involution
import TauCeti.Algebra.BigOperators.Group.Finset.Piecewise
import TauCeti.Logic.Equiv.BitFlip

/-!
# Super alphabets for attack characteristic functions

A signed word consists of a word of absolute labels and a function marking the negative
positions. Order the letters by absolute label, with the positive copy immediately before
the negative copy. Equal negative letters count as an inversion. Thus an attack between
equal absolute labels contributes exactly when its **first** position is negative.

This file treats the finite word sum on the right of Carlsson–Mellit (3.3). In particular,
on substituting positive letters of weight `q * x` and negative letters of weight `-x`,
the sum reduces to words with no repeated label along an attack, with an overall factor
of `(q - 1) ^ n`. The cancellation works separately for every absolute word, over any
commutative ring. It uses interval closure in the reading order, so it applies also when
the original positions of a path have been reordered.

## References

* E. Carlsson and A. Mellit, *A proof of the shuffle conjecture*, arXiv:1508.06239v3,
  §3.1, (3.3) and the proofs of Propositions 3.4 and 3.5.
* J. Haglund, M. Haiman and N. Loehr, *A combinatorial formula for Macdonald polynomials*,
  arXiv:math/0409538v1, Lemma 5.1.
-/

public section

namespace TauCeti.MacdonaldParkingFunctions

noncomputable section

open Finset Function

variable {ι κ α R : Type*} {E : Finset (ι × ι)} {w : ι → α}

section

variable [LT α] [DecidableLT α] [DecidableEq α]

/-- Inversions in a signed word in the interleaved order. The absolute labels are `w`,
and `s i = true` marks a negative letter. -/
def superAttackInv (E : Finset (ι × ι)) (w : ι → α) (s : ι → Bool) : ℕ :=
  #{e ∈ E | w e.2 < w e.1 ∨ w e.1 = w e.2 ∧ s e.1 = true}

theorem superAttackInv_def (E : Finset (ι × ι)) (w : ι → α) (s : ι → Bool) :
    superAttackInv E w s = #{e ∈ E | w e.2 < w e.1 ∨ w e.1 = w e.2 ∧ s e.1 = true} :=
  (rfl)

@[simp]
theorem superAttackInv_empty (w : ι → α) (s : ι → Bool) : superAttackInv ∅ w s = 0 := by
  simp [superAttackInv]

@[simp]
theorem superAttackInv_false (E : Finset (ι × ι)) (w : ι → α) :
    superAttackInv E w (fun _ ↦ false) = attackInv E w := by
  simp [superAttackInv, attackInv_def]

/-- For a nonattacking absolute word, the signs do not affect the inversion count. -/
theorem superAttackInv_eq_attackInv (hw : ∀ e ∈ E, w e.1 ≠ w e.2) (s : ι → Bool) :
    superAttackInv E w s = attackInv E w := by
  rw [superAttackInv_def, attackInv_def]
  exact congrArg card (filter_congr fun e he ↦ by simp [hw e he])

end

/-- With all signs negative, the inversions are weak descents. -/
theorem superAttackInv_true [PartialOrder α] [DecidableLT α] [DecidableEq α] [DecidableLE α]
    (E : Finset (ι × ι)) (w : ι → α) :
    superAttackInv E w (fun _ ↦ true) = #{e ∈ E | w e.2 ≤ w e.1} := by
  simp [superAttackInv, le_iff_lt_or_eq, eq_comm]

/-! ### The choice of a repeated label -/

section Flip

variable [LinearOrder α] [LinearOrder κ] (p : ι → κ)

private theorem exists_last_attack (h : ∃ e ∈ E, w e.1 = w e.2) :
    ∃ e ∈ E, w e.1 = w e.2 ∧
      (∀ d ∈ E, w d.1 = w d.2 → w e.1 ≤ w d.1) ∧
      (∀ d ∈ E, w d.1 = w e.1 → w d.2 = w e.1 → p d.2 ≤ p e.2) ∧
      (∀ i, (i, e.2) ∈ E → w i = w e.1 → p i ≤ p e.1) := by
  classical
  obtain ⟨a, ha, hmin⟩ := exists_min_image {e ∈ E | w e.1 = w e.2} (fun e ↦ w e.1)
    (filter_nonempty_iff.mpr h)
  obtain ⟨ha, ha'⟩ := mem_filter.mp ha
  obtain ⟨b, hb, hmax⟩ := exists_max_image {e ∈ E | w e.1 = w a.1 ∧ w e.2 = w a.1}
    (fun e ↦ p e.2) ⟨a, mem_filter.mpr ⟨ha, rfl, ha'.symm⟩⟩
  obtain ⟨hb, hb₁, hb₂⟩ := mem_filter.mp hb
  obtain ⟨c, hc, hlast⟩ := exists_max_image {e ∈ E | w e.1 = w a.1 ∧ e.2 = b.2}
    (fun e ↦ p e.1) ⟨b, mem_filter.mpr ⟨hb, hb₁, rfl⟩⟩
  obtain ⟨hc, hc₁, hc₂⟩ := mem_filter.mp hc
  refine ⟨c, hc, by rw [hc₁, hc₂, hb₂], ?_, ?_, ?_⟩
  · intro d hd heq
    rw [hc₁]
    exact hmin d (mem_filter.mpr ⟨hd, heq⟩)
  · rw [hc₁, hc₂]
    exact fun d hd hi hj ↦ hmax d (mem_filter.mpr ⟨hd, hi, hj⟩)
  · rw [hc₁, hc₂]
    exact fun i hi heq ↦ hlast (i, b.2) (mem_filter.mpr ⟨hi, heq, rfl⟩)

variable [DecidableEq ι]

/-- The Haglund–Haiman–Loehr sign flip for the absolute word `w` in reading order `p`.
For the smallest label repeated on an attack, take the last such right endpoint and
flip the sign of its last attacking occurrence of that label. Fix all signs if no
label repeats on an attack. The choice depends only on the absolute word. -/
def attackSignFlip (E : Finset (ι × ι)) (w : ι → α) (s : ι → Bool) : ι → Bool :=
  if h : ∃ e ∈ E, w e.1 = w e.2 then
    let u := (exists_last_attack p h).choose.1
    bitFlip u s
  else s

/-- The selected pair `(u,v)` is the same for every signing of `w`. -/
theorem exists_attackSignFlip_eq_update (h : ∃ e ∈ E, w e.1 = w e.2) :
    ∃ u v, (u, v) ∈ E ∧ w u = w v ∧
      (∀ d ∈ E, w d.1 = w d.2 → w u ≤ w d.1) ∧
      (∀ d ∈ E, w d.1 = w u → w d.2 = w u → p d.2 ≤ p v) ∧
      (∀ i, (i, v) ∈ E → w i = w u → p i ≤ p u) ∧
      ∀ s, attackSignFlip p E w s = update s u (!s u) := by
  obtain ⟨he, heq, hmin, hmax, hlast⟩ := (exists_last_attack p h).choose_spec
  exact ⟨(exists_last_attack p h).choose.1, (exists_last_attack p h).choose.2, he, heq, hmin,
    hmax, hlast, fun s ↦ by simp only [attackSignFlip, dite_eq_left h, bitFlip_apply]⟩

/-- Precisely the words with no repeated absolute label on an attack are fixed. -/
@[simp]
theorem attackSignFlip_eq_self_iff (E : Finset (ι × ι)) (w : ι → α) (s : ι → Bool) :
    attackSignFlip p E w s = s ↔ ∀ e ∈ E, w e.1 ≠ w e.2 := by
  rw [attackSignFlip]
  split <;> simp [bitFlip_apply] <;> grind

theorem attackSignFlip_involutive (E : Finset (ι × ι)) (w : ι → α) :
    Involutive (attackSignFlip p E w) := by
  intro s
  simp only [attackSignFlip]
  split <;> simp only [bitFlip_bitFlip]

@[simp]
theorem attackSignFlip_attackSignFlip (E : Finset (ι × ι)) (w : ι → α) (s : ι → Bool) :
    attackSignFlip p E w (attackSignFlip p E w s) = s :=
  attackSignFlip_involutive p E w s

@[simp]
theorem attackSignFlip_empty (w : ι → α) (s : ι → Bool) :
    attackSignFlip p ∅ w s = s :=
  (attackSignFlip_eq_self_iff p ∅ w s).mpr (by simp)

variable {p}

/-- Interval closure forces the selected left endpoint to have exactly one outgoing
attack to an equal letter. An intermediate equal letter would itself attack `v`. -/
private theorem exists_unique_outgoing_flip (hE : IsAttackSet p E) (hp : Injective p)
    (h : ∃ e ∈ E, w e.1 = w e.2) :
    ∃ u v, (u, v) ∈ E ∧ w u = w v ∧ (∀ j, (u, j) ∈ E → w u = w j → j = v) ∧
      ∀ s, attackSignFlip p E w s = update s u (!s u) := by
  obtain ⟨u, v, huv, heq, -, hmax, hlast, hflip⟩ := exists_attackSignFlip_eq_update p h
  refine ⟨u, v, huv, heq, ?_, hflip⟩
  intro j hj hlabel
  refine hp (le_antisymm (hmax (u, j) hj rfl hlabel.symm) (le_of_not_gt fun hlt ↦ ?_))
  have hjv := hE.mem_of_le huv (hE.lt hj).le hlt le_rfl
  exact (hE.lt hj).not_ge (hlast j hjv hlabel.symm)

private theorem superAttackInv_update {u v : ι} (huv : (u, v) ∈ E) (heq : w u = w v)
    (huniq : ∀ j, (u, j) ∈ E → w u = w j → j = v) (s : ι → Bool) (b : Bool) :
    superAttackInv E w (update s u b) =
      superAttackInv (E.erase (u, v)) w s + if b then 1 else 0 := by
  simp only [superAttackInv_def, card_filter]
  rw [← sum_erase_add _ _ huv]
  congr 1
  · apply sum_congr rfl
    rintro ⟨i, j⟩ hij
    by_cases hi : i = u
    · subst i
      have hne : w u ≠ w j := fun h ↦
        ne_of_mem_erase hij (Prod.ext rfl (huniq j (mem_of_mem_erase hij) h))
      simp [hne]
    · simp [hi]
  · simp [heq]

variable [Fintype ι]

/-- The sign flip preserves the exponent of `q` after substituting `q X` in the positive
alphabet. One positive letter is exchanged for one inversion or conversely. -/
theorem card_filter_add_superAttackInv_attackSignFlip (hE : IsAttackSet p E) (hp : Injective p)
    (w : ι → α) (s : ι → Bool) :
    #{i | attackSignFlip p E w s i = false} + superAttackInv E w (attackSignFlip p E w s) =
      #{i | s i = false} + superAttackInv E w s := by
  by_cases h : ∀ e ∈ E, w e.1 ≠ w e.2
  · rw [(attackSignFlip_eq_self_iff p E w s).mpr h]
  push Not at h
  obtain ⟨u, v, huv, heq, huniq, hflip⟩ := exists_unique_outgoing_flip hE hp h
  have horig := superAttackInv_update huv heq huniq s (s u)
  rw [update_eq_self] at horig
  rw [hflip, superAttackInv_update huv heq huniq, ← bitFlip_apply, horig]
  cases hs : s u
  · rw [← card_false_bitFlip_add_one_of_false u hs]
    simp [add_assoc, add_comm 1]
  · rw [card_false_bitFlip_of_true u hs]
    simp [add_assoc, add_comm 1]

/-- Off the fixed points, the sign flip negates the signed monomial. -/
theorem prod_attackSignFlip [CommMonoid R] [HasDistribNeg R] (x : α → R) (s : ι → Bool)
    (h : attackSignFlip p E w s ≠ s) :
    (∏ i, if attackSignFlip p E w s i then -x (w i) else x (w i)) =
      -∏ i, if s i then -x (w i) else x (w i) := by
  rw [Ne, attackSignFlip_eq_self_iff] at h
  push Not at h
  obtain ⟨u, _, _, _, _, _, _, hflip⟩ := exists_attackSignFlip_eq_update p h
  let f (i : ι) := if s i then -x (w i) else x (w i)
  have hprod := prod_update_mul_of_mem (mem_univ u) f (-1)
  simp only [mul_neg_one] at hprod
  refine Eq.trans ?_ hprod
  apply prod_congr rfl
  intro i _
  rw [hflip]
  refine (Function.apply_update (fun j (b : Bool) ↦ if b then -x (w j) else x (w j))
    s u (!s u) i).trans ?_
  have hneg : (if !s u then -x (w u) else x (w u)) = -f u := by
    cases hs : s u <;> simp [f, hs]
  rw [hneg]

end Flip

/-! ### Summing over all signs -/

variable [Fintype ι] [CommRing R]

private theorem signed_weight_eq [LT α] [DecidableLT α] [DecidableEq α]
    (E : Finset (ι × ι)) (w : ι → α) (s : ι → Bool)
    (q : R) (x : α → R) :
    q ^ superAttackInv E w s * (∏ i, if s i then -x (w i) else q * x (w i)) =
      q ^ (#{i | s i = false} + superAttackInv E w s) *
        ∏ i, if s i then -x (w i) else x (w i) := by
  rw [pow_add, mul_comm (q ^ _) (q ^ _), mul_assoc, ← prod_ite_one_eq_pow, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ ↦ by cases s i <;> simp

variable [DecidableEq ι] [LinearOrder κ] {p : ι → κ}

/-- **Signed cancellation for an absolute word.** With letter weights `q * x` and `-x`,
all signings cancel if two attacking positions have equal absolute label. Otherwise each
position contributes a factor `q - 1` independently of the others. -/
theorem sum_superAttackInv_signs [LinearOrder α] (hE : IsAttackSet p E) (hp : Injective p)
    (w : ι → α) (q : R) (x : α → R) :
    (∑ s : ι → Bool, q ^ superAttackInv E w s *
      ∏ i, if s i then -x (w i) else q * x (w i)) =
      if ∀ e ∈ E, w e.1 ≠ w e.2 then
        (q - 1) ^ Fintype.card ι * (q ^ attackInv E w * ∏ i, x (w i))
      else 0 := by
  rw [sum_eq_sum_filter_of_involution univ (attackSignFlip p E w) (by simp)
    (fun s _ ↦ attackSignFlip_involutive p E w s)]
  · simp only [attackSignFlip_eq_self_iff, filter_const]
    split_ifs with hw
    · simp only [superAttackInv_eq_attackInv hw, ← mul_sum]
      rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if b then -x (w i) else q * x (w i))]
      have hletter (i : ι) : (∑ b : Bool, if b then -x (w i) else q * x (w i)) =
          (q - 1) * x (w i) := by
        rw [sub_mul]
        simp [sub_eq_add_neg, add_comm]
      simp only [hletter, prod_mul_distrib, prod_const, card_univ, mul_left_comm]
    · simp
  · intro s _ hs
    rw [signed_weight_eq, signed_weight_eq, card_filter_add_superAttackInv_attackSignFlip hE hp,
      prod_attackSignFlip x s hs, mul_neg, add_neg_cancel]

variable [Fintype α]

section

variable [LT α] [DecidableLT α] [DecidableEq α]

/-- The finite signed-word characteristic function of `E`, with positive letter weights
`x a` and negative letter weights `-y a` for each absolute label `a`. -/
def superAttackCharacteristic (E : Finset (ι × ι)) (q : R) (x y : α → R) : R :=
  ∑ w : ι → α, ∑ s : ι → Bool, q ^ superAttackInv E w s *
    ∏ i, if s i then -y (w i) else x (w i)

theorem superAttackCharacteristic_def (E : Finset (ι × ι)) (q : R) (x y : α → R) :
    superAttackCharacteristic E q x y =
      ∑ w : ι → α, ∑ s : ι → Bool, q ^ superAttackInv E w s *
        ∏ i, if s i then -y (w i) else x (w i) :=
  (rfl)

end

/-- The finite signed-word identity of Carlsson–Mellit, Proposition 3.5. Only nonattacking
words survive, and their inversions are the ordinary strict inversions. -/
theorem superAttackCharacteristic_mul_left [LinearOrder α] (hE : IsAttackSet p E)
    (hp : Injective p) (q : R) (x : α → R) :
    superAttackCharacteristic E q (fun a ↦ q * x a) x =
      (q - 1) ^ Fintype.card ι * ∑ w : ι → α with ∀ e ∈ E, w e.1 ≠ w e.2,
        q ^ attackInv E w * ∏ i, x (w i) := by
  simp only [superAttackCharacteristic_def, sum_superAttackInv_signs hE hp, sum_filter,
    mul_sum, mul_ite, mul_zero]

/-! ### Positive and negative alphabets -/

section

variable [LT α] [DecidableLT α] [DecidableEq α]

omit [Fintype α] in
private theorem sum_signs_eq_of_vanishing (b : Bool) (q : R) (x y : α → R)
    (h : ∀ a, (if b then x a else y a) = 0) (E : Finset (ι × ι)) (w : ι → α) :
    (∑ s : ι → Bool, q ^ superAttackInv E w s *
      ∏ i, if s i then -y (w i) else x (w i)) =
    q ^ superAttackInv E w (fun _ ↦ b) * ∏ i, if b then -y (w i) else x (w i) := by
  refine sum_eq_single_of_mem (fun _ ↦ b) (mem_univ _) fun s _ hs ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) ?_)
  have := h (w i)
  cases b <;> cases hsi : s i <;> simp_all

/-- With only positive letters one recovers the ordinary strict inversion weights. -/
theorem superAttackCharacteristic_zero_right (E : Finset (ι × ι)) (q : R) (x : α → R) :
    superAttackCharacteristic E q x 0 =
      ∑ w : ι → α, q ^ attackInv E w * ∏ i, x (w i) := by
  simp only [superAttackCharacteristic_def, sum_signs_eq_of_vanishing false q x 0 (by simp),
    superAttackInv_false, Bool.false_eq_true, ↓reduceIte]

end

/-- With only negative letters the weights use weak descents and a global sign. -/
theorem superAttackCharacteristic_zero_left [PartialOrder α] [DecidableLT α] [DecidableEq α]
    [DecidableLE α] (E : Finset (ι × ι)) (q : R) (x : α → R) :
    superAttackCharacteristic E q 0 x =
      (-1 : R) ^ Fintype.card ι * ∑ w : ι → α, q ^ #{e ∈ E | w e.2 ≤ w e.1} *
        ∏ i, x (w i) := by
  simp only [superAttackCharacteristic_def, sum_signs_eq_of_vanishing true q 0 x (by simp),
    superAttackInv_true, ↓reduceIte, prod_neg, card_univ, mul_sum, mul_left_comm]

open MvPolynomial

variable {m : ℕ}

/-- On a finite positive alphabet this is the evaluation of the unweighted
attack characteristic polynomial. -/
theorem superAttackCharacteristic_eq_eval (E : Finset (ι × ι)) (q : R) (x : Fin m → R) :
    superAttackCharacteristic E q x 0 = eval x (attackCharacteristic m E ∅ 1 q) := by
  simp [superAttackCharacteristic_zero_right, attackCharacteristic_empty_right]

/-- The finite signed-word form of Carlsson–Mellit, Proposition 3.4. Inverting the
parameter and using just the negative alphabet scales the ordinary characteristic
by the global sign and one inverse parameter per attack. -/
theorem superAttackCharacteristic_zero_left_of_mul_eq_one (hE : IsAttackSet p E)
    (hp : Injective p) {r q : R} (hr : r * q = 1) (x : Fin m → R) :
    superAttackCharacteristic E r 0 x =
      (-1 : R) ^ Fintype.card ι * (r ^ #E * eval x (attackCharacteristic m E ∅ 1 q)) := by
  rw [superAttackCharacteristic_zero_left,
    ← attackCharacteristic_empty_isSymmetric hE hp 1 q Fin.revPerm, eval_rename,
    ← superAttackCharacteristic_eq_eval, superAttackCharacteristic_zero_right, mul_sum _ _ (r ^ #E)]
  congr 1
  refine Fintype.sum_equiv ((Equiv.refl ι).arrowCongr Fin.revPerm) _ _ fun w ↦ ?_
  have hc : #{e ∈ E | w e.2 ≤ w e.1} + #{e ∈ E | w e.1 < w e.2} = #E := by
    simpa only [not_le] using card_filter_add_card_filter_not (s := E)
      (fun e ↦ w e.2 ≤ w e.1)
  simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, comp_apply,
    Fin.revPerm_apply, Fin.rev_rev, attackInv_def, Fin.rev_lt_rev]
  -- Each strict ascent supplies a cancelling pair of parameters.
  rw [← mul_assoc]
  congr 1
  rw [← hc, pow_add, mul_assoc]
  simp [← mul_pow, hr]

end

end TauCeti.MacdonaldParkingFunctions
