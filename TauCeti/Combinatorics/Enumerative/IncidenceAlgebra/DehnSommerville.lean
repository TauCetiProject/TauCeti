/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.EulerianPoset
import Mathlib.Tactic.LinearCombination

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

## Main results

* `TauCeti.IsEulerian.sum_zetaPoly_comp_X_sub_one`: in an Eulerian poset, the polynomial
  `D(x) = ∑_{s ≤ t < u} Z(s, t; x)` satisfies `D(x - 1) = (-1)^(ρ(u) - ρ(s) + 1) D(-x)`; for a
  bounded poset of rank `n` and `s = ⊥`, `u = ⊤` this reads `D(x - 1) = (-1)^(n + 1) D(-x)`.
* `TauCeti.IsEulerian.dehn_sommerville`: the Dehn–Sommerville equations
  `∑_{i < n} W_i (x - 1)^i = ∑_{i < n} (-1)^(n - 1 - i) W_i x^i` for an Eulerian poset of rank `n`
  whose proper lower intervals are boolean algebras.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.16,
  Proposition 3.16.2 and equations (3.72) and (3.73).
-/

public section

open Finset Polynomial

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

end Interval

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [LocallyFiniteOrder P] [DecidableEq P]
  [GradeMinOrder ℕ P]

/-- If every lower interval `[⊥, t]` with `t ≠ ⊤` of a finite bounded graded poset of rank `n` is a
boolean algebra, then `∑_{t < ⊤} Z(⊥, t; x) = ∑_{i < n} W_i x^i`, where `W_i` is the number of
elements of rank `i`. -/
private theorem sum_zetaPoly_eq_sum_card_mul_X_pow [Fintype P]
    (hbool : ∀ t : P, t ≠ ⊤ → Nonempty (Set.Icc ⊥ t ≃o Finset (Fin (grade ℕ t)))) :
    ∑ t ∈ Ico ⊥ ⊤, zetaPoly (⊥ : P) t =
      ∑ i ∈ range (grade ℕ (⊤ : P)), (#{t : P | grade ℕ t = i} : ℚ[X]) * X ^ i := by
  have hIco : Ico (⊥ : P) ⊤ = ({t | grade ℕ t ∈ range (grade ℕ (⊤ : P))} : Finset P) := by
    ext t
    simp only [mem_Ico, bot_le, true_and, mem_filter_univ, mem_range]
    exact ⟨fun h => grade_strictMono h,
      fun h => lt_top_iff_ne_top.2 (by rintro rfl; exact lt_irrefl _ h)⟩
  rw [hIco, ← sum_fiberwise_eq_sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_filter_univ] at ht
  subst ht
  have hne : t ≠ ⊤ := by
    rintro rfl
    exact lt_irrefl _ (mem_range.1 hi)
  rw [(hbool t hne).some.zetaPoly_eq_X_pow_card, Fintype.card_fin]

/-- **The Dehn–Sommerville equations.** Let `P` be a finite bounded Eulerian poset of rank
`n = ρ(⊤)` in which every lower interval `[⊥, t]` with `t ≠ ⊤` is a boolean algebra, of rank `ρ(t)`.
Then the numbers `W_i` of elements of rank `i` satisfy
`∑_{i < n} W_i (x - 1)^i = ∑_{i < n} (-1)^(n - 1 - i) W_i x^i`. -/
theorem IsEulerian.dehn_sommerville [Fintype P] (hP : IsEulerian P)
    (hbool : ∀ t : P, t ≠ ⊤ → Nonempty (Set.Icc ⊥ t ≃o Finset (Fin (grade ℕ t)))) :
    ∑ i ∈ range (grade ℕ (⊤ : P)), (#{t : P | grade ℕ t = i} : ℤ[X]) * (X - 1) ^ i =
      ∑ i ∈ range (grade ℕ (⊤ : P)),
        (-1) ^ (grade ℕ (⊤ : P) - 1 - i) * (#{t : P | grade ℕ t = i} : ℤ[X]) * X ^ i := by
  -- The functional equation of `∑_{t < ⊤} Z(⊥, t; x) = ∑_{i < n} W_i x^i`, over `ℚ`.
  have h := hP.sum_zetaPoly_comp_X_sub_one ⊥ ⊤
  rw [grade_bot, Nat.bot_eq_zero, Nat.sub_zero, sum_zetaPoly_eq_sum_card_mul_X_pow hbool] at h
  simp only [Polynomial.sum_comp, mul_comp, natCast_comp, pow_comp, X_comp, mul_sum] at h
  refine map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast,
    Polynomial.map_sub, Polynomial.map_neg, map_X, Polynomial.map_one]
  rw [h]
  refine sum_congr rfl fun i hi => ?_
  -- For `i < n`, `(-1)^(n + 1) (-1)^i = (-1)^(n - 1 - i)`.
  have hsign : ((-1) ^ (grade ℕ (⊤ : P) + 1) * (-1) ^ i : ℚ[X]) =
      (-1) ^ (grade ℕ (⊤ : P) - 1 - i) := by
    have e : grade ℕ (⊤ : P) + 1 + i = (grade ℕ (⊤ : P) - 1 - i) + 2 * (i + 1) := by
      have := mem_range.1 hi
      omega
    rw [← pow_add, e, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [neg_pow (X : ℚ[X]), ← hsign]
  ring

end TauCeti
