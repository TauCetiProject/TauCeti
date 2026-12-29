/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Geometry.PolynomialPartitioning.Incidence

/-!
# Rich points of families of lines and circles

Let `Γ` be a set of `n` lines and circles of the Euclidean plane with `k ≥ 2` degrees of freedom and
multiplicity `s`. A point is `r`-rich if it lies on at least `r` members of `Γ`. This file deduces
from the incidence theorem of Pach and Sharir that, for `r ≥ 2`, a finite set of `r`-rich points has
at most a constant times `n ^ 2 / r ^ ((2 * k - 1) / (k - 1)) + n / r` elements, where the constant
depends only on `k` and `s`. For lines this is the bound `n ^ 2 / r ^ 3 + n / r` of Szemerédi and
Trotter.

## Main results

* `Finset.card_le_of_subset_richPoints_of_hasDegreesOfFreedom`: the bound for a finite set of rich
  points of a finite set of lines and circles with `k` degrees of freedom and multiplicity `s`.
* `Finset.card_le_of_subset_richPoints_of_finrank_direction_eq_one`: the Szemerédi–Trotter theorem
  for a finite set of rich points of a finite set of lines.

## Implementation notes

The bounds are stated for a finite set `P` of rich points. By
`Finset.HasDegreesOfFreedom.finite_richPoints` the set of all `r`-rich points is finite for `r ≥ 2`,
so they apply to it. For `r ≤ 1` there is no bound: a single line contains arbitrarily many points.

The bound for lines and circles holds for every `k`, but is only of interest for `k ≥ 2`. For
`k = 1` the exponent `(2 * k - 1) / (k - 1)` is a division by zero, which is `0` in Lean, so the
first term is a constant times `n ^ 2` and does not decrease with `r`.

Let `A` be the constant of the incidence theorem. The `r * #P` incidences of the rich points are at
most `A * (T + #P + n)`, where `T` is the main term. If `r ≤ 3 * A`, the first elementary bound for
incidences suffices, because a power of `r` is bounded. If `r > 3 * A`, the term `A * #P` is at most
a third of `r * #P`, so one of the terms `A * T` and `A * n` is at least another third.

## References

* Endre Szemerédi and William T. Trotter, *Extremal problems in discrete geometry*, Combinatorica 3
  (1983), 381–392, for the case of lines.
* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*, Ann. of
  Math. 181 (2015), 155–190, Theorem 1.4 in the numbering of arXiv:1011.4105, for the bound for
  lines in this form.
* János Pach and Micha Sharir, *On the number of incidences between points and curves*, Combin.
  Probab. Comput. 7 (1998), 121–127, for the incidence theorem.
-/

public section

open Module
open scoped Finset

namespace Finset

/-- Solving for `m` an inequality that bounds `m` by the main term of the incidence theorem. -/
private theorem le_rpow_mul_sq_of_le_mul_rpow_mul_rpow {k m n c : ℝ} (hk1 : k - 1 ≠ 0)
    (hk2 : 2 * k - 1 ≠ 0) (hk : 0 ≤ (2 * k - 1) / (k - 1)) (hm : 0 < m) (hn : 0 ≤ n) (hc : 0 ≤ c)
    (h : m ≤ c * (m ^ (k / (2 * k - 1)) * n ^ ((2 * k - 2) / (2 * k - 1)))) :
    m ≤ c ^ ((2 * k - 1) / (k - 1)) * n ^ 2 := by
  have hsplit : m ^ ((k - 1) / (2 * k - 1)) * m ^ (k / (2 * k - 1)) = m := by
    rw [← Real.rpow_add hm, ← add_div, show k - 1 + k = 2 * k - 1 by ring, div_self hk2,
      Real.rpow_one]
  have hroot : m ^ ((k - 1) / (2 * k - 1)) ≤ c * n ^ ((2 * k - 2) / (2 * k - 1)) := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hm (k / (2 * k - 1)))
    rw [hsplit]
    linarith
  calc m = (m ^ ((k - 1) / (2 * k - 1))) ^ ((2 * k - 1) / (k - 1)) := by
        rw [← Real.rpow_mul hm.le, div_mul_div_cancel₀ hk2, div_self hk1, Real.rpow_one]
    _ ≤ (c * n ^ ((2 * k - 2) / (2 * k - 1))) ^ ((2 * k - 1) / (k - 1)) := by gcongr
    _ = c ^ ((2 * k - 1) / (k - 1)) * n ^ 2 := by
        rw [Real.mul_rpow hc (by positivity), ← Real.rpow_mul hn, div_mul_div_cancel₀ hk2,
          show 2 * k - 2 = 2 * (k - 1) by ring, mul_div_cancel_right₀ _ hk1, Real.rpow_two]

/-- **Rich points of lines and circles**, a consequence of the incidence theorem of Pach and Sharir.
Let `Γ` be a finite set of lines and circles of the Euclidean plane with `k` degrees of freedom and
multiplicity `s`, and let `r ≥ 2`. Then every finite set `P` of points that lie on at least `r`
members of `Γ` has at most `#Γ ^ 2 / r ^ ((2 * k - 1) / (k - 1)) + #Γ / r` elements, up to constants
that depend only on `k` and `s`. The two terms are given their own constants, and no attempt is made
to optimise them.

The bound is only of interest for `k ≥ 2`. For `k = 1` the exponent is a division by zero, which is
`0` in Lean, so the first term is a constant times `#Γ ^ 2`. -/
theorem card_le_of_subset_richPoints_of_hasDegreesOfFreedom
    {Γ : Finset (Set (EuclideanSpace ℝ (Fin 2)))} {k s r : ℕ}
    (h : HasDegreesOfFreedom Γ k s) (hΓ : ∀ γ ∈ Γ, γ.IsLineOrCircle) (hr : 2 ≤ r)
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ richPoints Γ r) :
    (#P : ℝ) ≤
      max 1 (s : ℝ) * (3 * (13 * k + (2 ^ k + 81) * s)) ^ ((2 * k - 1 : ℝ) / (k - 1)) *
          ((#Γ : ℝ) ^ 2 / (r : ℝ) ^ ((2 * k - 1 : ℝ) / (k - 1))) +
        3 * (13 * k + (2 ^ k + 81) * s) * (#Γ / r) := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · rw [card_empty, Nat.cast_zero]
    positivity
  have hm : (0 : ℝ) < #P := Nat.cast_pos.2 hPne.card_pos
  have hr0 : (0 : ℝ) < r := by positivity
  set A : ℝ := 13 * k + (2 ^ k + 81) * s with hA
  set e : ℝ := (2 * k - 1) / (k - 1) with he
  have hA0 : 0 ≤ A := by positivity
  have he0 : 0 ≤ e := by
    rcases k with _ | k
    · norm_num [he]
    · refine div_nonneg ?_ ?_ <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  by_cases hrA : (r : ℝ) ^ e ≤ (3 * A) ^ e
  · -- If the power of `r` is bounded, the first elementary bound for incidences suffices.
    have hsq : (#P : ℝ) ≤ s * (#Γ : ℝ) ^ 2 := by
      exact_mod_cast (Nat.le_mul_of_pos_left _ (by omega)).trans
        (h.sub_one_mul_card_le_of_subset_richPoints hP)
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc (#P : ℝ) ≤ max 1 (s : ℝ) * (#Γ : ℝ) ^ 2 := hsq.trans (by gcongr; exact le_max_right _ _)
      _ ≤ max 1 (s : ℝ) * (#Γ : ℝ) ^ 2 * ((3 * A) ^ e / (r : ℝ) ^ e) :=
        le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).2 hrA)
      _ = _ := by ring
  · -- Otherwise the incidence theorem bounds the number of points by one of its other two terms.
    have hr3 : 3 * A < r := lt_of_not_ge fun hle => hrA (Real.rpow_le_rpow hr0.le hle he0)
    have hk1 : (k : ℝ) - 1 ≠ 0 := fun hk => hrA (by simp [he, hk])
    have hk2 : 2 * (k : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega : 2 * k ≠ 1))
    have hinc := (Nat.cast_le (α := ℝ).2 (mul_card_le_incidences_of_subset_richPoints hP)).trans
      (incidences_le_of_hasDegreesOfFreedom h hΓ P)
    rw [← hA, Nat.cast_mul] at hinc
    set T : ℝ := (#P : ℝ) ^ ((k : ℝ) / (2 * k - 1)) * (#Γ : ℝ) ^ ((2 * k - 2 : ℝ) / (2 * k - 1))
    have hrm : 3 * A * #P ≤ r * #P := by gcongr
    rcases le_total (#Γ : ℝ) T with hT | hT
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have hAT : A * #Γ ≤ A * T := by gcongr
      have hmT : (#P : ℝ) ≤ 3 * A / r * T := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
        linarith
      calc (#P : ℝ) ≤ (3 * A / r) ^ e * (#Γ : ℝ) ^ 2 :=
            le_rpow_mul_sq_of_le_mul_rpow_mul_rpow hk1 hk2 he0 hm (by positivity) (by positivity)
              hmT
        _ = 1 * (3 * A) ^ e * ((#Γ : ℝ) ^ 2 / (r : ℝ) ^ e) := by
            rw [Real.div_rpow (by positivity) hr0.le]
            ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      have hAT : A * T ≤ A * #Γ := by gcongr
      rw [← mul_div_assoc, le_div_iff₀ hr0]
      linarith

/-- **The Szemerédi–Trotter theorem for rich points.** For `r ≥ 2` and a finite set `L` of lines of
the Euclidean plane, every finite set `P` of points that lie on at least `r` of the lines has at
most `333 ^ 3 * (#L ^ 2 / r ^ 3) + 333 * (#L / r)` elements. A line is an affine subspace whose
direction has dimension one. -/
theorem card_le_of_subset_richPoints_of_finrank_direction_eq_one
    {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))} {r : ℕ}
    (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) (hr : 2 ≤ r) {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ richPoints L r) :
    (#P : ℝ) ≤ 333 ^ 3 * ((#L : ℝ) ^ 2 / r ^ 3) + 333 * (#L / r) := by
  let e : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↪ Set (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun ℓ => ℓ, SetLike.coe_injective⟩
  have key := card_le_of_subset_richPoints_of_hasDegreesOfFreedom
    ((hasDegreesOfFreedom_two_one_of_finrank_direction_eq_one L hL).map e fun _ _ _ => Iff.rfl)
    (forall_mem_map.2 fun ℓ hℓ => .line (hL ℓ hℓ)) hr
    (hP.trans_eq (richPoints_map e L r fun _ _ _ => Iff.rfl).symm)
  have he : ((2 * (2 : ℕ) - 1 : ℝ) / ((2 : ℕ) - 1)) = (3 : ℕ) := by norm_num
  rw [card_map, he, Real.rpow_natCast, Real.rpow_natCast] at key
  exact key.trans_eq (by norm_num)

end Finset
