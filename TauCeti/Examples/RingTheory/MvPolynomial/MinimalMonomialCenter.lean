/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.MinimalMonomialCenter

/-!
# Minimal monomial centres in small examples

These examples, with `x = X 0` and `y = X 1`, check the minimal monomial centres of a few marked
monomials, recorded by the exponents and the mark, so that the weights are the exponents divided
by the mark.

* The monomial `xy` with mark `2` has weights `(1/2, 1/2)`. Its only minimal centre is `{x, y}`,
  and in the chart of `x` of the blowup of the origin the new exceptional hypersurface has
  exponent `0`. The controlled transform `y` there has smaller order at the origin than `xy`.
* The monomial `x³` with mark `2` has weight `3/2`. Its minimal centre is the single component
  `{x}`. Blowing it up is the identity map, but the controlled transform is `x`, of weight `1/2`.
* The monomial `xy` with mark `1` has weights `(1, 1)`. Here `{x, y}` is not minimal, since
  either component alone already reaches the mark.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing
  up the maximum strata of a local invariant*, Invent. Math. 128 (1997), Theorem 1.14(4),
  p. 220.
-/

public section

open MvPolynomial TauCeti

namespace TauCeti.Examples.MinimalMonomialCenter

/-- The exponents of the monomial `xy`. -/
noncomputable abbrev xy : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

theorem sum_xy (s : Finset (Fin 2)) : ∑ j ∈ s, xy j = s.card := by
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  fin_cases j <;> simp

/-- With weights `(1/2, 1/2)`, the only minimal monomial centre is `{x, y}`. -/
theorem isMinimalMonomialCenter_xy_two_iff (s : Finset (Fin 2)) :
    IsMinimalMonomialCenter xy 2 s ↔ s = Finset.univ := by
  refine ⟨fun hs ↦ Finset.eq_univ_of_card s (le_antisymm (Finset.card_le_univ s) ?_), ?_⟩
  · rw [← sum_xy]
    exact hs.le_sum
  · rintro rfl
    refine isMinimalMonomialCenter_iff.mpr ⟨by simp, fun i _ ↦ ?_⟩
    fin_cases i <;> simp

/-- With weights `(1/2, 1/2)`, the new exceptional hypersurface of the chart of `x` gets the
weight `0`. -/
theorem monomialControlledExponent_xy_two :
    monomialControlledExponent xy 2 Finset.univ 0 = Finsupp.single 1 1 := by
  ext i
  fin_cases i <;> simp

/-- The marked monomial `(xy, 2)` contains the origin in its cosupport. -/
theorem two_le_orderAt_xy : ((2 : ℕ) : ℕ∞) ≤ (monomial xy (1 : ℚ)).orderAt 0 :=
  (natCast_le_orderAt_monomial_iff one_ne_zero).mpr
    ⟨Finset.univ, (isMinimalMonomialCenter_xy_two_iff _).mpr rfl, fun _ _ ↦ rfl⟩

/-- Blowing up the origin, the controlled transform `y` of `(xy, 2)` in the chart of `x` has
smaller order at the origin than `xy` has at the origin. -/
theorem orderAt_monomialControlledExponent_xy_two_lt :
    (monomial (monomialControlledExponent xy 2 Finset.univ 0) (1 : ℚ)).orderAt 0 <
      (monomial xy (1 : ℚ)).orderAt
        fun i ↦ eval 0 (coordinateBlowupSubst ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) 0
          (X i)) :=
  orderAt_monomialControlledExponent_lt ((isMinimalMonomialCenter_xy_two_iff _).mpr rfl)
    (Finset.mem_univ 0) one_ne_zero rfl

/-- With weight `3/2`, the single component `{x}` is a minimal monomial centre. -/
theorem isMinimalMonomialCenter_x_cubed :
    IsMinimalMonomialCenter (Finsupp.single (0 : Fin 1) 3) 2 {0} := by
  simp [isMinimalMonomialCenter_iff]

/-- With weight `3/2`, blowing up `{x = 0}` gives the new exceptional hypersurface the
weight `1/2`. -/
theorem monomialControlledExponent_x_cubed :
    monomialControlledExponent (Finsupp.single (0 : Fin 1) 3) 2 {0} 0 = Finsupp.single 0 1 :=
  Finsupp.ext fun i ↦ by
    fin_cases i
    simp

/-- With weight `3/2`, the identity blowup of `{x = 0}` transforms `x³` into `x`. -/
theorem coordinateBlowupSubst_x_cubed :
    coordinateBlowupSubst (({0} : Finset (Fin 1)) : Set (Fin 1)) 0
        (monomial (Finsupp.single 0 3) (1 : ℚ)) =
      X 0 ^ 2 * monomial (Finsupp.single 0 1) 1 := by
  rw [coordinateBlowupSubst_monomial_eq_X_pow_mul (d := 2) (Finset.mem_singleton_self 0)
    (by simp), monomialControlledExponent_x_cubed]

/-- With weights `(1, 1)`, the pair `{x, y}` is not a minimal monomial centre. -/
theorem not_isMinimalMonomialCenter_xy_one :
    ¬ IsMinimalMonomialCenter xy 1 Finset.univ := fun hs ↦ by
  simpa [sum_xy] using hs.sum_sub_lt (Finset.mem_univ 0)

/-- With weights `(1, 1)`, the single component `{x}` is a minimal monomial centre. -/
theorem isMinimalMonomialCenter_xy_one_x : IsMinimalMonomialCenter xy 1 {0} := by
  simp [isMinimalMonomialCenter_iff]

end TauCeti.Examples.MinimalMonomialCenter
