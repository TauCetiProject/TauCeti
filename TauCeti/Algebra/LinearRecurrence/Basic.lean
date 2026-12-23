/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.LinearRecurrence
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.Ring

/-!
# Basic facts about linear recurrences

Explicit formula for `LinearRecurrence.charPoly` on an order-two recurrence `⟨2, ![a, b]⟩` over a
commutative ring.

## Main results

* `LinearRecurrence.charPoly_mk_two`:
  `(⟨2, ![a, b]⟩ : LinearRecurrence R).charPoly = X ^ 2 - C b * X - C a`.
* `LinearRecurrence.isSolution_sum_mul_pow`: a finite sum of geometric sequences with
  characteristic roots as bases is a solution.
* `LinearRecurrence.finrank_solSpace` and `LinearRecurrence.finrank_solSpace_eq_natDegree_charPoly`:
  the solution-space dimension equals the recurrence order and the characteristic degree.
* `LinearRecurrence.exists_charPoly_eq_of_monic`: every monic polynomial is the characteristic
  polynomial of a linear recurrence of order its degree.
* `LinearRecurrence.map`: mapping the coefficients along a ring homomorphism also maps the
  solutions and the characteristic polynomial.
-/

public section

open Polynomial

namespace LinearRecurrence

section Map

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Map the coefficients of a linear recurrence along a ring homomorphism. -/
def map (E : LinearRecurrence R) (f : R →+* S) : LinearRecurrence S :=
  ⟨E.order, f ∘ E.coeffs⟩

/-- Mapping an explicit recurrence applies the homomorphism to its coefficient function. -/
@[simp]
theorem map_mk (f : R →+* S) (n : ℕ) (c : Fin n → R) :
    (⟨n, c⟩ : LinearRecurrence R).map f = ⟨n, f ∘ c⟩ := (rfl)

/-- Mapping the coefficients preserves the order of a recurrence. -/
@[simp]
theorem map_order (E : LinearRecurrence R) (f : R →+* S) : (E.map f).order = E.order := (rfl)

/-- The coefficients of a mapped recurrence are the images of the original coefficients. -/
@[simp]
theorem map_coeffs (E : LinearRecurrence R) (f : R →+* S) (i : Fin (E.map f).order) :
    (E.map f).coeffs i = f (E.coeffs (Fin.cast (E.map_order f) i)) := (rfl)

/-- Applying a ring homomorphism to a solution gives a solution of the mapped recurrence. -/
theorem IsSolution.map {E : LinearRecurrence R} {u : ℕ → R} (hu : E.IsSolution u)
    (f : R →+* S) : (E.map f).IsSolution (f ∘ u) := by
  rw [IsSolution, LinearRecurrence.map]
  intro n
  simpa only [Function.comp_apply, map_sum, map_mul] using congrArg f (hu n)

end Map

/-- Mapping the coefficients of a recurrence maps its characteristic polynomial. -/
@[simp]
theorem charPoly_map {R S : Type*} [CommRing R] [CommRing S] (E : LinearRecurrence R)
    (f : R →+* S) : (E.map f).charPoly = E.charPoly.map f := by
  dsimp only [charPoly, map, Function.comp_apply]
  simp only [Polynomial.map_sub, Polynomial.map_sum, map_monomial, map_one]

/-- The characteristic polynomial of the order-two linear recurrence `⟨2, ![a, b]⟩`
(`u (n + 2) = a * u n + b * u (n + 1)`) is `X ^ 2 - C b * X - C a`. -/
theorem charPoly_mk_two {R : Type*} [CommRing R] (a b : R) :
    (⟨2, ![a, b]⟩ : LinearRecurrence R).charPoly = X ^ 2 - C b * X - C a := by
  simp only [charPoly, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one, ← C_mul_X_pow_eq_monomial, pow_zero,
    pow_one, map_one, one_mul, mul_one]
  ring

/-- The dimension of the solution space is the order of the recurrence. -/
@[simp]
theorem finrank_solSpace {R : Type*} [CommSemiring R] [StrongRankCondition R]
    (E : LinearRecurrence R) : Module.finrank R E.solSpace = E.order := by
  rw [Module.finrank_eq_card_basis E.basis, Fintype.card_fin]

variable {R : Type*} [CommRing R] (E : LinearRecurrence R)

/-- Every finite linear combination of geometric sequences based at characteristic roots
solves the recurrence. -/
theorem isSolution_sum_mul_pow (s : Finset R) (hs : ∀ θ ∈ s, E.charPoly.IsRoot θ)
    (g : R → R) : E.IsSolution fun n ↦ ∑ θ ∈ s, g θ * θ ^ n := by
  have : (fun n ↦ ∑ θ ∈ s, g θ * θ ^ n) = ∑ θ ∈ s, g θ • fun n : ℕ ↦ θ ^ n := by
    ext n
    simp [Finset.sum_apply]
  rw [this, E.is_sol_iff_mem_solSpace]
  refine Submodule.sum_mem _ fun θ hθ ↦ Submodule.smul_mem _ _ ?_
  rw [← E.is_sol_iff_mem_solSpace, geom_sol_iff_root_charPoly]
  exact hs θ hθ

/-- The solution space has dimension equal to the degree of the characteristic polynomial. -/
theorem finrank_solSpace_eq_natDegree_charPoly [Nontrivial R] :
    Module.finrank R E.solSpace = E.charPoly.natDegree := by
  rw [E.finrank_solSpace, natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order]

/-- Every monic polynomial `q` is the characteristic polynomial of a linear recurrence of order
`q.natDegree`, namely `u (n + d) = -∑_{i<d} q.coeff i * u (n + i)` with `d = q.natDegree`. -/
theorem exists_charPoly_eq_of_monic {q : R[X]} (hq : q.Monic) :
    ∃ E : LinearRecurrence R, E.order = q.natDegree ∧ E.charPoly = q := by
  refine ⟨⟨q.natDegree, fun i => -q.coeff i⟩, rfl, ?_⟩
  conv_rhs => rw [hq.as_sum]
  simp only [charPoly, ← C_mul_X_pow_eq_monomial, map_one, one_mul, map_neg,
    Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * X ^ i)]

end LinearRecurrence
