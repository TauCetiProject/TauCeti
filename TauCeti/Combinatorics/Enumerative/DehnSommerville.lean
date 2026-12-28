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
import TauCeti.Algebra.Ring.Parity
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.EulerianPoset
import TauCeti.Order.Grade
import TauCeti.Order.Grade.Boolean

/-!
# The Dehn–Sommerville equations for Eulerian posets

Let `P` be a finite bounded poset graded by `ℕ`, of rank `n = grade ℕ ⊤`. It is *Eulerian*
(`TauCeti.IsEulerian`) if `μ(s, t) = (-1)^(grade t - grade s)` for all `s ≤ t`. Suppose moreover
that every interval `[⊥, t]` with `t ≠ ⊤` is isomorphic to the lattice of subsets of a finite set,
as in the face poset of a simplicial sphere with a greatest element added. Then the numbers `W i` of
elements of grade `i` satisfy linear relations, the **Dehn–Sommerville equations**. As an identity
of polynomials they say
`∑_{i < n} W i * (X - 1)^i = ∑_{i < n} (-1)^(n - 1 - i) * W i * X^i`. The theorems below assume the
formula for `μ(s, t)` only when `t` is the greatest element of the poset or interval in question.

## Main results

* `TauCeti.sum_Ico_sub_one_pow_grade_sub`: the equations for an interval `[a, b]`, as an identity
  between sums over the elements `a ≤ t < b`, evaluated at an element of a ring.
* `TauCeti.sum_card_grade_mul_X_sub_one_pow`: the equations as an identity in `ℤ[X]`.
* `TauCeti.card_grade_eq_sum_Ico_choose_mul`: the equations as linear relations
  `W i = ∑_{i ≤ j < n} (-1)^(n - 1 - j) * (j choose i) * W j`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.16. Stanley derives the
  equations (3.72) and (3.73) from the reciprocity of the zeta polynomial. The proof here instead
  expands each `(x - 1)^(grade t)` over the interval `[⊥, t]` and applies Möbius inversion.
-/

public section

namespace TauCeti

open Finset IncidenceAlgebra Polynomial

section Interval

variable {P R : Type*} [PartialOrder P] [LocallyFiniteOrder P] [GradeOrder ℕ P]

/-- **The Dehn–Sommerville equations** for an interval `[a, b]` of a graded poset. Suppose that
`[a, t]` is isomorphic to the lattice of subsets of a set with `grade t - grade a` elements for
every `a ≤ t < b`, and that `μ(t, b) = (-1)^(grade b - grade t)` in the ring `R`, which need not be
commutative, for every `a ≤ t < b`. Then, for every `x` in `R`,
`∑_{a ≤ t < b} (x - 1)^(grade t - grade a)` is equal to
`∑_{a ≤ t < b} (-1)^(grade b - 1 - grade t) * x^(grade t - grade a)`. -/
theorem sum_Ico_sub_one_pow_grade_sub [DecidableEq P] [Ring R] {a b : P}
    (hμ : ∀ t, a ≤ t → t < b → mu R t b = (-1) ^ (grade ℕ b - grade ℕ t))
    (hbool : ∀ t, a ≤ t → t < b →
      Nonempty (Set.Icc a t ≃o Finset (Fin (grade ℕ t - grade ℕ a)))) (x : R) :
    ∑ t ∈ Ico a b, (x - 1) ^ (grade ℕ t - grade ℕ a) =
      ∑ t ∈ Ico a b, (-1) ^ (grade ℕ b - 1 - grade ℕ t) * x ^ (grade ℕ t - grade ℕ a) := by
  by_cases hab : a ≤ b
  swap
  · simp [Ico_eq_empty fun h => hab h.le]
  -- Möbius inversion on `[a, b]` for the function `s ↦ (-1)^(grade s) * x^(grade s - grade a)`.
  have h := sum_Icc_neg_one_pow_grade_smul_sum_Icc (R := R) hab
    (fun t hat htb => htb.eq_or_lt.elim (by rintro rfl; simp) (hμ t hat))
    fun s => (-1 : R) ^ grade ℕ s * x ^ (grade ℕ s - grade ℕ a)
  simp only [smul_eq_mul] at h
  -- For `t < b` the inner sum is a binomial expansion.
  have hexp : ∀ t ∈ Ico a b, (-1 : R) ^ grade ℕ t *
      ∑ s ∈ Icc a t, (-1) ^ grade ℕ s * x ^ (grade ℕ s - grade ℕ a) =
        (x - 1) ^ (grade ℕ t - grade ℕ a) := fun t ht => by
    obtain ⟨e⟩ := hbool t (mem_Ico.1 ht).1 (mem_Ico.1 ht).2
    rw [sub_eq_add_neg, ← e.sum_Icc_pow_mul_pow_eq_add_pow (.neg_one_right x), mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [← neg_one_pow_add_eq_sub (grade_mono (mem_Icc.1 hs).2), ← mul_assoc, ← pow_add, add_comm,
      ((Commute.neg_one_right x).pow_pow _ _).eq]
  rw [← sum_Ico_add_eq_sum_Icc hab, sum_congr rfl hexp, ← sum_Ico_add_eq_sum_Icc hab, mul_add,
    ← add_assoc, add_eq_right] at h
  rw [eq_neg_of_add_eq_zero_left h, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun t ht => ?_
  have htb := grade_strictMono (𝕆 := ℕ) (mem_Ico.1 ht).2
  rw [← mul_assoc, ← pow_add, add_comm, neg_one_pow_add_eq_sub htb.le, ← neg_mul,
    show grade ℕ b - grade ℕ t = grade ℕ b - 1 - grade ℕ t + 1 by omega, pow_succ, mul_neg_one,
    neg_neg]

end Interval

section Bounded

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [LocallyFiniteOrder P]
  [BoundedOrder P] [GradeOrder ℕ P]

/-- **The Dehn–Sommerville equations.** Let `P` be a finite bounded graded poset of rank `n`, with
`μ(t, ⊤) = (-1)^(n - grade t)` for every `t ≠ ⊤`. For an Eulerian poset, with
`hP : TauCeti.IsEulerian P`, this is `fun t _ => hP.mu_eq ℤ le_top`. Suppose that for every
`t ≠ ⊤` the interval `[⊥, t]` is isomorphic to the lattice of subsets of a set with `grade t`
elements. If `W i` is the number of elements of grade `i`, then
`∑_{i < n} W i * (X - 1)^i = ∑_{i < n} (-1)^(n - 1 - i) * W i * X^i`. -/
theorem sum_card_grade_mul_X_sub_one_pow
    (hμ : ∀ t : P, t ≠ ⊤ → mu ℤ t ⊤ = (-1) ^ (grade ℕ (⊤ : P) - grade ℕ t))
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
  have h : ∑ t ∈ Ico (⊥ : P) ⊤, (X - 1 : ℤ[X]) ^ grade ℕ t =
      ∑ t ∈ Ico (⊥ : P) ⊤, (-1) ^ (grade ℕ (⊤ : P) - 1 - grade ℕ t) * X ^ grade ℕ t := by
    rcases eq_or_ne (⊥ : P) ⊤ with hbt | hbt
    · simp [hbt]
    -- The grade of `⊥` is zero, because `[⊥, ⊥]` has one element.
    obtain ⟨e⟩ := hbool ⊥ hbt
    have h0 : grade ℕ (⊥ : P) = 0 := by simpa using e.grade_eq_add_card
    have hμX (t : P) (ht : t < ⊤) :
        mu ℤ[X] t ⊤ = (-1) ^ (grade ℕ (⊤ : P) - grade ℕ t) := by
      rw [← map_mu (Int.castRingHom ℤ[X]) (map_one _), hμ t ht.ne]
      simp
    simpa [h0] using sum_Ico_sub_one_pow_grade_sub (a := (⊥ : P)) (b := ⊤)
      (fun t _ => hμX t) (fun t _ ht => h0.symm ▸ hbool t ht.ne) (X : ℤ[X])
  rw [key fun i => (X - 1) ^ i, key fun i => (-1) ^ (grade ℕ (⊤ : P) - 1 - i) * X ^ i] at h
  rw [h]
  exact sum_congr rfl fun i _ => by ring

/-- **The Dehn–Sommerville equations** as linear relations between the numbers `W i` of elements of
grade `i`, under the hypotheses of `TauCeti.sum_card_grade_mul_X_sub_one_pow`: for every `i < n`,
`W i = ∑_{i ≤ j < n} (-1)^(n - 1 - j) * (j choose i) * W j`. -/
theorem card_grade_eq_sum_Ico_choose_mul
    (hμ : ∀ t : P, t ≠ ⊤ → mu ℤ t ⊤ = (-1) ^ (grade ℕ (⊤ : P) - grade ℕ t))
    (hbool : ∀ t : P, t ≠ ⊤ → Nonempty (Set.Icc ⊥ t ≃o Finset (Fin (grade ℕ t))))
    {i : ℕ} (hi : i < grade ℕ (⊤ : P)) :
    (#{t : P | grade ℕ t = i} : ℤ) = ∑ j ∈ Ico i (grade ℕ (⊤ : P)),
      (-1) ^ (grade ℕ (⊤ : P) - 1 - j) * (j.choose i : ℤ) * #{t : P | grade ℕ t = j} := by
  have hcoeff (j : ℕ) : ((X - 1 : ℤ[X]) ^ j).coeff i = (-1) ^ (j - i) * j.choose i := by
    rw [← coeff_X_add_C_pow, C_neg, C_1, sub_eq_add_neg]
  have hsign (m : ℕ) : (-1 : ℤ[X]) ^ m = C ((-1) ^ m) := by simp
  have h := congrArg (fun p : ℤ[X] => p.coeff i) (sum_card_grade_mul_X_sub_one_pow hμ hbool)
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
