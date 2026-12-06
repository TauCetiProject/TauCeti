/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Combinatorics.Nullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.RingTheory.MvPolynomial.VanishingOnFinset

/-!
# Kakeya sets over finite fields

Let `F` be a finite field with `q` elements and `σ` a finite type with `n` elements. A set
`K ⊆ F^σ` is a Kakeya set when it contains a full line `{y + a • x | a ∈ F}` in every direction
`x`. Dvir's theorem, with the bound of Alon and Tao, says that such a set has at least
`(q + n - 1 choose n)` points, and hence at least `qⁿ / n!`.

The proof is the polynomial method. If `K` had fewer points, a nonzero polynomial `P` of total
degree at most `q - 1` would vanish on `K`. On each line of `K` the restriction of `P` is a
polynomial in one variable of degree at most `q - 1` with `q` roots, hence zero; its coefficient
in the degree of `P` is the top homogeneous component of `P` evaluated at the direction of the
line. So the top homogeneous component vanishes on all of `F^σ`, and having degree below `q` in
every variable it is zero, a contradiction.

## Main results

* `TauCeti.choose_le_card_of_isKakeya`: a Kakeya set in `F^σ` has at least
  `(q + n - 1 choose n)` points.
* `TauCeti.pow_le_factorial_mul_card_of_isKakeya`: a Kakeya set in `F^σ` has at least
  `qⁿ / n!` points, stated as `qⁿ ≤ n! * #K`.

## References

* Z. Dvir, *On the size of Kakeya sets in finite fields*, J. Amer. Math. Soc. 22 (2009),
  1093–1097, Theorem 3 of arXiv:0803.2336v3; the argument giving the bound
  `(q + n - 1 choose n)` is credited there to N. Alon and T. Tao.
-/

public section

namespace TauCeti

open MvPolynomial Finset

variable {σ F : Type*} [Fintype σ] [Field F] [Finite F]

/-- **Dvir's theorem** (with the bound of Alon and Tao): a set `K` of points of `F^σ`, where `F`
is a finite field with `q` elements and `σ` has `n` elements, that contains a line
`{y + a • x | a ∈ F}` in every direction `x` has at least `(q + n - 1 choose n)` points. -/
theorem choose_le_card_of_isKakeya (K : Finset (σ → F))
    (hK : ∀ x : σ → F, ∃ y, ∀ a : F, y + a • x ∈ K) :
    (Nat.card F + Fintype.card σ - 1).choose (Fintype.card σ) ≤ #K := by
  classical
  have := Fintype.ofFinite F
  have hq : 0 < Nat.card F := Nat.card_pos
  by_contra! hK_lt
  obtain ⟨P, hP0, hdeg, hzero⟩ := exists_ne_zero_totalDegree_le_eval_eq_zero K (Nat.card F - 1)
    (by rwa [show Nat.card F - 1 + Fintype.card σ = Nat.card F + Fintype.card σ - 1 by omega])
  have hdeg_lt : P.totalDegree < #(univ : Finset F) := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    omega
  -- The top homogeneous component of `P` vanishes at every direction `x`: it is the leading
  -- coefficient of the restriction of `P` to a line of `K` in direction `x`, which is zero.
  refine homogeneousComponent_totalDegree_ne_zero P hP0
    (eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ univ) (fun i ↦ ?_) (fun x _ ↦ ?_))
  · exact (degreeOf_le_totalDegree _ i).trans_lt
      ((homogeneousComponent_isHomogeneous _ _).totalDegree_le.trans_lt hdeg_lt)
  · obtain ⟨y, hy⟩ := hK x
    have hline := P.aeval_C_add_C_mul_X_eq_zero_of_eval_eq_zero y x univ hdeg_lt
      fun t _ ↦ hzero _ (hy t)
    have hcoeff := P.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le (RingHom.id F) y x le_rfl
    rw [aeval_def, Polynomial.algebraMap_eq] at hline
    rwa [coe_eval₂Hom, RingHom.comp_id, hline, Polynomial.coeff_zero, eval₂_id, eq_comm] at hcoeff

/-- A Kakeya set in `F^σ`, where `F` is a finite field with `q` elements and `σ` has `n`
elements, has at least `qⁿ / n!` points. -/
theorem pow_le_factorial_mul_card_of_isKakeya (K : Finset (σ → F))
    (hK : ∀ x : σ → F, ∃ y, ∀ a : F, y + a • x ∈ K) :
    Nat.card F ^ Fintype.card σ ≤ (Fintype.card σ).factorial * #K :=
  calc Nat.card F ^ Fintype.card σ ≤ (Nat.card F).ascFactorial (Fintype.card σ) :=
        Nat.pow_succ_le_ascFactorial _ _
    _ = (Fintype.card σ).factorial *
          (Nat.card F + Fintype.card σ - 1).choose (Fintype.card σ) :=
        Nat.ascFactorial_eq_factorial_mul_choose' _ _
    _ ≤ (Fintype.card σ).factorial * #K :=
        Nat.mul_le_mul_left _ (choose_le_card_of_isKakeya K hK)

end TauCeti
