/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.EulerianPoset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Order.Grade
import TauCeti.Order.Grade.Boolean

/-!
# The Dehn–Sommerville equations for Eulerian posets

Let `P` be a finite bounded poset graded by `ρ = grade ℕ` with `ρ(⊥) = 0`, of rank `n = ρ(⊤)`,
and let `Z(s, t; x)` be the zeta polynomial of a pair of elements (`TauCeti.zetaPoly`). Sorting
the multichains from `⊥` to `⊤` by their entry before the last one gives
`Z(⊥, ⊤; x + 1) - Z(⊥, ⊤; x) = D(x)` with `D(x) = ∑_{t < ⊤} Z(⊥, t; x)`. If `P` is Eulerian, then
reciprocity `Z(⊥, ⊤; -x) = (-1)^n Z(⊥, ⊤; x)` turns this into the functional equation
`D(x - 1) = (-1)^(n + 1) D(-x)`.

If moreover every lower interval `[⊥, t]` with `t ≠ ⊤` is isomorphic to a boolean algebra, as for
the face poset of a simplicial polytope or of a triangulated sphere with a top element adjoined,
then `Z(⊥, t; x) = x^ρ(t)`, so `D(x) = ∑_{i < n} W_i x^i` where `W_i` is the number of elements of
rank `i`. The functional equation becomes the **Dehn–Sommerville equations**
`∑_{i < n} W_i (x - 1)^i = ∑_{i < n} (-1)^(n - 1 - i) W_i x^i`.
For example, for the face poset of the boundary of the octahedron with `⊥` and `⊤` adjoined
(`n = 4`, `W = (1, 6, 12, 8)`), comparing coefficients gives `W_1 - W_2 + W_3 = 2` and
`2 W_2 - 3 W_3 = 0`.

The Dehn–Sommerville equations are proved here without the zeta polynomial, which gives them for any
interval `[a, b]` of a graded poset and with coefficients in any ring: each `(x - 1)^ρ(t)` is
expanded as a sum over the boolean interval `[a, t]`, and Möbius inversion on `[a, b]` is applied.
This only uses the values `μ(t, b)` for `a ≤ t < b`.

## Main results

* `TauCeti.IsEulerian.sum_zetaPoly_comp_X_sub_one`: in an Eulerian poset, the polynomial
  `D(x) = ∑_{s ≤ t < u} Z(s, t; x)` satisfies `D(x - 1) = (-1)^(ρ(u) - ρ(s) + 1) D(-x)`; for a
  bounded poset of rank `n` and `s = ⊥`, `u = ⊤` this reads `D(x - 1) = (-1)^(n + 1) D(-x)`.
* `TauCeti.sum_Ico_sub_one_pow_grade_sub`: the Dehn–Sommerville equations for an interval `[a, b]`,
  as an identity between sums over the elements `a ≤ t < b`, evaluated at an element of a ring.
* `TauCeti.sum_card_grade_mul_X_sub_one_pow`: the Dehn–Sommerville equations
  `∑_{i < n} W_i (x - 1)^i = ∑_{i < n} (-1)^(n - 1 - i) W_i x^i` for a finite bounded poset of rank
  `n` whose proper lower intervals are boolean algebras, assuming the Eulerian condition only for
  the values `μ(t, ⊤)`. `TauCeti.IsEulerian.dehn_sommerville` is the case of an Eulerian poset.
* `TauCeti.card_grade_eq_sum_Ico_choose_mul`: the equations as linear relations
  `W_i = ∑_{i ≤ j < n} (-1)^(n - 1 - j) (j choose i) W_j`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.16,
  Proposition 3.16.2 and equations (3.72) and (3.73). Stanley derives the equations from the
  reciprocity of the zeta polynomial.
-/

public section

open Finset IncidenceAlgebra Polynomial

namespace TauCeti

section Interval

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] [GradeOrder ℕ P]

/-- In an Eulerian poset, for all `s, u` the polynomial `D(x) = ∑_{s ≤ t < u} Z(s, t; x)` satisfies
`D(x - 1) = (-1)^(ρ(u) - ρ(s) + 1) D(-x)`. For `s ≤ u`, `D(x) = Z(s, u; x + 1) - Z(s, u; x)`
(`TauCeti.zetaPoly_comp_X_add_one`). -/
theorem IsEulerian.sum_zetaPoly_comp_X_sub_one (hP : IsEulerian P) (s u : P) :
    (∑ t ∈ Ico s u, zetaPoly s t).comp (X - 1) =
      (-1) ^ (grade ℕ u - grade ℕ s + 1) * (∑ t ∈ Ico s u, zetaPoly s t).comp (-X) := by
  by_cases hsu : s ≤ u
  swap
  · simp [Ico_eq_empty fun h => hsu h.le]
  set Z := zetaPoly s u
  set D := ∑ t ∈ Ico s u, zetaPoly s t
  set ε : ℚ[X] := (-1) ^ (grade ℕ u - grade ℕ s)
  -- `Z(x + 1) = Z(x) + D(x)`.
  have hZD : Z.comp (X + 1) = Z + D := by
    rw [zetaPoly_comp_X_add_one, Icc_eq_cons_Ico hsu, sum_cons]
  -- Substitute `x - 1` and `-x` for `x`.
  have h₁ : Z = Z.comp (X - 1) + D.comp (X - 1) := by
    rw [← add_comp, ← hZD, comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X]
  have h₂ : Z.comp (-X + 1) = Z.comp (-X) + D.comp (-X) := by
    rw [← add_comp, ← hZD, comp_assoc, add_comp, X_comp, one_comp]
  -- Reciprocity at `-x` and at `-x + 1 = -(x - 1)`.
  have hrec : Z.comp (-X) = ε * Z := hP.zetaPoly_comp_neg_X s u
  have hrec' : Z.comp (-X + 1) = ε * Z.comp (X - 1) := by
    rw [show (-X + 1 : ℚ[X]) = (-X).comp (X - 1) by rw [neg_comp, X_comp, neg_sub, sub_eq_neg_add],
      ← comp_assoc, hrec, mul_comp]
    simp [ε]
  have hε : ε ^ 2 = 1 := by
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [pow_succ]
  linear_combination (-ε) * h₂ + ε * hrec' - ε * hrec - ε ^ 2 * h₁ - D.comp (X - 1) * hε

/-- **The Dehn–Sommerville equations** for an interval `[a, b]` of a graded poset. Suppose that
`[a, t]` is isomorphic to the lattice of subsets of a set with `grade t - grade a` elements for
every `a ≤ t < b`, and that `μ(t, b) = (-1)^(grade b - grade t)` in the ring `R`, which need not be
commutative, for every `a ≤ t < b`. Then, for every `x` in `R`,
`∑_{a ≤ t < b} (x - 1)^(grade t - grade a)` is equal to
`∑_{a ≤ t < b} (-1)^(grade b - 1 - grade t) * x^(grade t - grade a)`. -/
theorem sum_Ico_sub_one_pow_grade_sub {R : Type*} [Ring R] {a b : P}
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

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P] [DecidableEq P]
  [Fintype P] [GradeOrder ℕ P]

/-- **The Dehn–Sommerville equations**, assuming the Eulerian condition only for the intervals
`[t, ⊤]`. Let `P` be a finite bounded graded poset of rank `n = ρ(⊤)`, with
`μ(t, ⊤) = (-1)^(n - ρ(t))` for every `t ≠ ⊤`, in which every lower interval `[⊥, t]` with `t ≠ ⊤`
is a boolean algebra, of rank `ρ(t)`. Then the numbers `W_i` of elements of rank `i` satisfy
`∑_{i < n} W_i (x - 1)^i = ∑_{i < n} (-1)^(n - 1 - i) W_i x^i`.
`TauCeti.IsEulerian.dehn_sommerville` is the case of an Eulerian poset. -/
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

/-- **The Dehn–Sommerville equations.** Let `P` be a finite bounded Eulerian poset of rank
`n = ρ(⊤)` in which every lower interval `[⊥, t]` with `t ≠ ⊤` is a boolean algebra, of rank `ρ(t)`.
Then the numbers `W_i` of elements of rank `i` satisfy
`∑_{i < n} W_i (x - 1)^i = ∑_{i < n} (-1)^(n - 1 - i) W_i x^i`. -/
theorem IsEulerian.dehn_sommerville (hP : IsEulerian P)
    (hbool : ∀ t : P, t ≠ ⊤ → Nonempty (Set.Icc ⊥ t ≃o Finset (Fin (grade ℕ t)))) :
    ∑ i ∈ range (grade ℕ (⊤ : P)), (#{t : P | grade ℕ t = i} : ℤ[X]) * (X - 1) ^ i =
      ∑ i ∈ range (grade ℕ (⊤ : P)),
        (-1) ^ (grade ℕ (⊤ : P) - 1 - i) * (#{t : P | grade ℕ t = i} : ℤ[X]) * X ^ i :=
  sum_card_grade_mul_X_sub_one_pow (fun _ _ => hP.mu_eq ℤ le_top) hbool

/-- **The Dehn–Sommerville equations** as linear relations between the numbers `W_i` of elements of
rank `i`, under the hypotheses of `TauCeti.sum_card_grade_mul_X_sub_one_pow`: for every `i < n`,
`W_i = ∑_{i ≤ j < n} (-1)^(n - 1 - j) (j choose i) W_j`. -/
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
