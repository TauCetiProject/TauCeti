/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Grade
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Ring.Parity

/-!
# The Dehn–Sommerville equations for Eulerian posets

Let `P` be a finite bounded poset graded by `ℕ`, of rank `n = grade ℕ ⊤`. It is *Eulerian* if
`μ(s, t) = (-1)^(grade t - grade s)` for all `s ≤ t`. Suppose moreover that every interval `[⊥, t]`
with `t ≠ ⊤` is isomorphic to the lattice of subsets of a finite set, as in the face poset of a
simplicial sphere with a greatest element added. Then the numbers `W i` of elements of grade `i`
satisfy linear relations, the **Dehn–Sommerville equations**. As an identity of polynomials they say
`∑_{i < n} W i * (X - 1)^i = ∑_{i < n} (-1)^(n - 1 - i) * W i * X^i`.

## Main results

* `TauCeti.sum_Ico_bot_sub_one_pow_grade`: the equations for an interval `[⊥, b]`, as an identity
  between sums over the elements `t < b`, evaluated at an element of a commutative ring.
* `TauCeti.sum_card_grade_mul_X_sub_one_pow`: the equations as an identity in `ℤ[X]`.
* `TauCeti.card_grade_eq_sum_Ico_choose_mul`: the equations as linear relations
  `W i = ∑_{i ≤ j < n} (-1)^(n - 1 - j) * (j choose i) * W j`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.16. Stanley derives the
  equations (3.72) and (3.73) from the reciprocity of the zeta polynomial. The proof here instead
  expands each `(x - 1)^(grade t)` over the interval `[⊥, t]` and exchanges the two summations.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra Polynomial

section Interval

variable {P R : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P]

omit [LocallyFiniteOrder P] in
/-- An isomorphism from `[⊥, t]` to the subsets of a finite set sends an element to a set whose
cardinality is its grade, if the lower intervals of all `s ≤ t` have the expected cardinality. -/
private theorem card_apply_eq_grade {t : P}
    (h : ∀ s ≤ t, Nonempty (Set.Icc ⊥ s ≃o Finset (Fin (grade ℕ s))))
    (e : Set.Icc ⊥ t ≃o Finset (Fin (grade ℕ t))) (s : Set.Icc ⊥ t) :
    #(e s) = grade ℕ (s : P) := by
  obtain ⟨es⟩ := h s s.property.right
  -- Both sides are determined by the number of elements of `[⊥, s]`, a power of two.
  let f : Set.Icc ⊥ (s : P) ≃ (e s).powerset :=
    { toFun u := ⟨e ⟨u, bot_le, u.property.right.trans s.property.right⟩,
        mem_powerset.2 (e.monotone u.property.right)⟩
      invFun A := ⟨e.symm A, bot_le, e.symm_apply_le.2 (mem_powerset.1 A.property)⟩
      left_inv u := by simp
      right_inv A := by simp }
  refine Nat.pow_right_injective le_rfl ?_
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, card_powerset, Fintype.card_finset,
    Fintype.card_fin] using (Nat.card_congr f).symm.trans (Nat.card_congr es.toEquiv)

/-- The binomial theorem over a lower interval all of whose lower intervals are boolean. -/
private theorem sum_Icc_bot_pow_grade_mul_pow [CommSemiring R] {t : P}
    (h : ∀ s ≤ t, Nonempty (Set.Icc ⊥ s ≃o Finset (Fin (grade ℕ s)))) (x y : R) :
    ∑ s ∈ Icc ⊥ t, x ^ grade ℕ s * y ^ (grade ℕ t - grade ℕ s) = (x + y) ^ grade ℕ t := by
  obtain ⟨e⟩ := h t le_rfl
  rw [← Fintype.card_fin (grade ℕ t), ← Fintype.sum_pow_mul_eq_add_pow, Fintype.card_fin]
  refine sum_bij' (fun s hs => e ⟨s, mem_Icc.1 hs⟩) (fun A _ => (e.symm A : P))
    (fun _ _ => mem_univ _) (fun A _ => mem_Icc.2 (e.symm A).property) (by simp) (by simp)
    fun s hs => ?_
  rw [card_apply_eq_grade h]

omit [OrderBot P] in
/-- The alternating sum of signs over `[s, b)`, when `μ(u, b)` is the sign of `[u, b]`. -/
private theorem sum_Ico_neg_one_pow_grade_sub [DecidableEq P] {s b : P} (hsb : s < b)
    (hμ : ∀ u < b, mu ℤ u b = (-1) ^ (grade ℕ b - grade ℕ u)) :
    ∑ t ∈ Ico s b, (-1 : ℤ) ^ (grade ℕ t - grade ℕ s) = (-1) ^ (grade ℕ b - 1 - grade ℕ s) := by
  have hs := grade_strictMono (𝕆 := ℕ) hsb
  have h0 : 1 + ∑ t ∈ Ico s b, (-1 : ℤ) ^ (grade ℕ b - grade ℕ t) = 0 := by
    rw [← sum_congr rfl fun t ht => hμ t (mem_Ico.1 ht).2, ← mu_self (𝕜 := ℤ) b,
      add_sum_Ico_eq_sum_Icc (f := fun t => mu ℤ t b) hsb.le, sum_Icc_mu_left, ite_eq_right hsb.ne]
  have hsign : ∀ t ∈ Ico s b, (-1 : ℤ) ^ (grade ℕ t - grade ℕ s) =
      (-1) ^ (grade ℕ b - grade ℕ s) * (-1) ^ (grade ℕ b - grade ℕ t) := fun t ht => by
    have h1 := grade_mono (𝕆 := ℕ) (mem_Ico.1 ht).1
    have h2 := grade_strictMono (𝕆 := ℕ) (mem_Ico.1 ht).2
    rw [← pow_add]
    exact neg_one_pow_congr (by grind)
  rw [sum_congr rfl hsign, ← mul_sum, eq_neg_of_add_eq_zero_right h0,
    show grade ℕ b - grade ℕ s = grade ℕ b - 1 - grade ℕ s + 1 by omega, pow_succ]
  ring

/-- **The Dehn–Sommerville equations** for an interval `[⊥, b]` of a graded poset. Suppose that
`[⊥, t]` is isomorphic to the lattice of subsets of a set with `grade t` elements for every `t < b`,
and that `μ(t, b) = (-1)^(grade b - grade t)` for every `t < b`. Then
`∑_{t < b} (x - 1)^(grade t) = ∑_{t < b} (-1)^(grade b - 1 - grade t) * x^(grade t)`. -/
theorem sum_Ico_bot_sub_one_pow_grade [DecidableEq P] [CommRing R] {b : P}
    (hμ : ∀ t < b, mu ℤ t b = (-1) ^ (grade ℕ b - grade ℕ t))
    (hbool : ∀ t < b, Nonempty (Set.Icc ⊥ t ≃o Finset (Fin (grade ℕ t)))) (x : R) :
    ∑ t ∈ Ico ⊥ b, (x - 1) ^ grade ℕ t =
      ∑ t ∈ Ico ⊥ b, (-1) ^ (grade ℕ b - 1 - grade ℕ t) * x ^ grade ℕ t := by
  calc ∑ t ∈ Ico ⊥ b, (x - 1) ^ grade ℕ t
      = ∑ t ∈ Ico ⊥ b, ∑ s ∈ Icc ⊥ t, x ^ grade ℕ s * (-1) ^ (grade ℕ t - grade ℕ s) :=
        sum_congr rfl fun t ht => by
          rw [sum_Icc_bot_pow_grade_mul_pow fun s hs => hbool s (hs.trans_lt (mem_Ico.1 ht).2),
            sub_eq_add_neg]
    _ = ∑ s ∈ Ico ⊥ b, ∑ t ∈ Ico s b, x ^ grade ℕ s * (-1) ^ (grade ℕ t - grade ℕ s) :=
        sum_comm' fun t s => by
          simp only [mem_Ico, mem_Icc, bot_le, true_and]
          exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.2.trans_lt h.1⟩, fun h => ⟨h.1.2, h.1.1⟩⟩
    _ = _ := sum_congr rfl fun s hs => by
        rw [← mul_sum, mul_comm]
        congr 1
        exact_mod_cast congrArg (Int.cast : ℤ → R)
          (sum_Ico_neg_one_pow_grade_sub (mem_Ico.1 hs).2 hμ)

end Interval

section Bounded

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [LocallyFiniteOrder P]
  [BoundedOrder P] [GradeMinOrder ℕ P]

/-- **The Dehn–Sommerville equations.** Let `P` be a finite bounded graded poset of rank `n` that is
Eulerian, that is, `μ(s, t) = (-1)^(grade t - grade s)` for all `s ≤ t`. Suppose that for every
`t ≠ ⊤` the interval `[⊥, t]` is isomorphic to the lattice of subsets of a set with `grade t`
elements. If `W i` is the number of elements of grade `i`, then
`∑_{i < n} W i * (X - 1)^i = ∑_{i < n} (-1)^(n - 1 - i) * W i * X^i`. -/
theorem sum_card_grade_mul_X_sub_one_pow
    (hP : ∀ s t : P, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s))
    (hbool : ∀ t : P, t ≠ ⊤ → Nonempty (Set.Icc ⊥ t ≃o Finset (Fin (grade ℕ t)))) :
    ∑ i ∈ range (grade ℕ (⊤ : P)), (#{t : P | grade ℕ t = i} : ℤ[X]) * (X - 1) ^ i =
      ∑ i ∈ range (grade ℕ (⊤ : P)),
        (-1) ^ (grade ℕ (⊤ : P) - 1 - i) * (#{t : P | grade ℕ t = i} : ℤ[X]) * X ^ i := by
  have key (f : ℕ → ℤ[X]) : ∑ t ∈ Ico (⊥ : P) ⊤, f (grade ℕ t) =
      ∑ i ∈ range (grade ℕ (⊤ : P)), (#{t : P | grade ℕ t = i} : ℤ[X]) * f i := by
    rw [← sum_fiberwise_of_maps_to' (g := grade ℕ) (t := range (grade ℕ (⊤ : P)))
      fun t ht => mem_range.2 (grade_strictMono (mem_Ico.1 ht).2)]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_const, nsmul_eq_mul]
    congr 3
    ext t
    simp only [mem_filter, mem_Ico, bot_le, true_and, mem_univ, and_iff_right_iff_imp]
    rintro rfl
    exact lt_top_iff_ne_top.2 fun h => (mem_range.1 hi).ne (congrArg (grade ℕ) h)
  have h := sum_Ico_bot_sub_one_pow_grade (b := (⊤ : P)) (fun t _ => hP t ⊤ le_top)
    (fun t ht => hbool t ht.ne) (X : ℤ[X])
  rw [key fun i => (X - 1) ^ i, key fun i => (-1) ^ (grade ℕ (⊤ : P) - 1 - i) * X ^ i] at h
  rw [h]
  exact sum_congr rfl fun i _ => by ring

/-- **The Dehn–Sommerville equations** as linear relations between the numbers `W i` of elements of
grade `i`, under the hypotheses of `TauCeti.sum_card_grade_mul_X_sub_one_pow`: for every `i < n`,
`W i = ∑_{i ≤ j < n} (-1)^(n - 1 - j) * (j choose i) * W j`. -/
theorem card_grade_eq_sum_Ico_choose_mul
    (hP : ∀ s t : P, s ≤ t → mu ℤ s t = (-1) ^ (grade ℕ t - grade ℕ s))
    (hbool : ∀ t : P, t ≠ ⊤ → Nonempty (Set.Icc ⊥ t ≃o Finset (Fin (grade ℕ t))))
    {i : ℕ} (hi : i < grade ℕ (⊤ : P)) :
    (#{t : P | grade ℕ t = i} : ℤ) = ∑ j ∈ Ico i (grade ℕ (⊤ : P)),
      (-1) ^ (grade ℕ (⊤ : P) - 1 - j) * (j.choose i : ℤ) * #{t : P | grade ℕ t = j} := by
  have hcoeff (j : ℕ) : ((X - 1 : ℤ[X]) ^ j).coeff i = (-1) ^ (j - i) * j.choose i := by
    rw [← coeff_X_add_C_pow, C_neg, C_1, sub_eq_add_neg]
  have hsign (m : ℕ) : (-1 : ℤ[X]) ^ m = C ((-1) ^ m) := by simp
  have h := congrArg (fun p : ℤ[X] => p.coeff i) (sum_card_grade_mul_X_sub_one_pow hP hbool)
  simp only [finsetSum_coeff, coeff_natCast_mul, hcoeff, hsign, mul_assoc, coeff_C_mul,
    coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range, hi, ite_true] at h
  -- Multiply by the sign on the right-hand side, and drop the terms with `j < i`.
  rw [← neg_one_pow_mul_neg_one_pow_mul (grade ℕ (⊤ : P) - 1 - i) (#{t : P | _} : ℤ), ← h,
    mul_sum, range_eq_Ico, ← sum_subset (Ico_subset_Ico_left i.zero_le) fun j hj hj' => ?_]
  · refine sum_congr rfl fun j hj => ?_
    have hij := mem_Ico.1 hj
    have hsub : (-1 : ℤ) ^ (grade ℕ (⊤ : P) - 1 - j) =
        (-1) ^ (grade ℕ (⊤ : P) - 1 - i) * (-1) ^ (j - i) := by
      rw [← pow_add]
      exact neg_one_pow_congr (by grind)
    rw [hsub]
    ring
  · have hji : j < i := by
      simp only [mem_Ico] at hj hj'
      omega
    simp [Nat.choose_eq_zero_of_lt hji]

end Bounded

end TauCeti
