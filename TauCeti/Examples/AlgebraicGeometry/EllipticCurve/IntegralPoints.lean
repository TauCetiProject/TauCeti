/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Integral
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
import Mathlib.Data.Nat.Sqrt

/-!
# Bounded integral points on 37.a1

For the curve `y² + y = x³ - x`, completing the square reduces the search to one
integer square test per positive abscissa. This certifies the full list for
`|x| ≤ 2000` without enumerating the ordinate intervals in the general search.
-/

namespace TauCeti.WorkedExamples

-- Two indices keep the recursion depth of the kernel computation small.
private theorem positive_candidates {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ 2000)
    (hs : (4 * (n ^ 3 - n) + 1).sqrt ^ 2 = 4 * (n ^ 3 - n) + 1) :
    n = 1 ∨ n = 2 ∨ n = 6 := by
  have check : ∀ i : Fin 50, ∀ j : Fin 40,
      let x := 40 * i.val + j.val + 1
      let d := 4 * (x ^ 3 - x) + 1
      d.sqrt ^ 2 = d → x = 1 ∨ x = 2 ∨ x = 6 := by
    decide +kernel
  have h := check ⟨(n - 1) / 40, by omega⟩ ⟨(n - 1) % 40, by omega⟩
  dsimp only at h
  rw [show 40 * ((n - 1) / 40) + (n - 1) % 40 + 1 = n by omega] at h
  exact h hs

private theorem abscissa_curve37a1 {x y : ℤ}
    (hsq : (2 * y + 1) ^ 2 = 4 * (x ^ 3 - x) + 1)
    (hb : x ≤ 2000) : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 6 := by
  by_cases hx : x ≤ 0
  · have : -1 ≤ x := by
      by_contra! h
      have h' : x ≤ -2 := by omega
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h')
        (sq_nonneg x), sq_nonneg (2 * y + 1)]
    omega
  lift x to ℕ using by omega
  have hpow : x ≤ x ^ 3 := Nat.le_self_pow (by decide) x
  have hd : 4 * (x ^ 3 - x) + 1 = (2 * y + 1).natAbs ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    push_cast [Nat.cast_sub hpow]
    simpa [sq_abs] using hsq.symm
  have := positive_candidates (n := x) (by omega) (by omega) (by rw [hd, Nat.sqrt_eq'])
  omega

/-- All integral coordinate pairs on 37.a1 with absolute abscissa at most 2000. -/
public theorem boundedIntegralSolutions_curve37a1 :
    curve37a1.boundedIntegralSolutions 2000 =
      {(-1, -1), (-1, 0), (0, -1), (0, 0), (1, -1), (1, 0),
        (2, -3), (2, 2), (6, -15), (6, 14)} := by
  ext ⟨x, y⟩
  rw [WeierstrassCurve.mem_boundedIntegralSolutions_iff,
    ← WeierstrassCurve.equation_baseChange_iff_intCast, equation_curve37a1_iff]
  norm_cast
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨he, _, hb⟩
    have hs : (2 * y + 1) ^ 2 = 4 * (x ^ 3 - x) + 1 := by rw [← he]; ring
    have roots (a : ℤ) (ha : 4 * (x ^ 3 - x) + 1 = a ^ 2) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans ha)
    rcases abscissa_curve37a1 hs hb with rfl | rfl | rfl | rfl | rfl
    all_goals
      norm_num
      first
      | solve | have := roots 1 (by norm_num); omega
      | solve | have := roots 5 (by norm_num); omega
      | solve | have := roots 29 (by norm_num); omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Exactly ten integral points on 37.a1 have absolute abscissa at most 2000. -/
public theorem card_boundedIntegralPoints_curve37a1 :
    (curve37a1.boundedIntegralPoints 2000).card = 10 := by
  rw [WeierstrassCurve.card_boundedIntegralPoints, boundedIntegralSolutions_curve37a1]
  decide

end TauCeti.WorkedExamples
