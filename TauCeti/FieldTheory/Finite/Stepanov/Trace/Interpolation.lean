/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Stepanov.Trace.Derivative
import TauCeti.FieldTheory.Finite.Stepanov.Interpolation

/-!
# Stepanov interpolation on a zero set

Choose the coefficients of an auxiliary polynomial by imposing linear conditions on the
reduced Hasse derivatives. Each condition involves low-degree polynomials even when the
original trace polynomial has large degree in the size of the finite field.

## References

* S. A. Stepanov, *On the number of points of a hyperelliptic curve over a finite prime field*,
  Izv. Akad. Nauk SSSR Ser. Mat. 33 (1969), 1171–1181.
* W. M. Schmidt, *Zur Methode von Stepanov*, Acta Arith. 24 (1973), 347–367.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics 536, Springer (1976), Chapter I, pp. 3–37.
-/

public section

open Finset
open scoped Polynomial

namespace Polynomial

variable {F : Type*} [Field F] [Finite F]

/-- Replacing the Frobenius coordinate by the ordinary coordinate and the Hasse derivatives
by their reduced forms gives the same value at every root of `S`. -/
private theorem eval_hasseDeriv_sum_mul_X_pow {S : F[X]} {x : F} (hx : S.eval x = 0)
    {q J ℓ : ℕ} (hℓ : ℓ < Nat.card F) (B : Fin q × Fin J → F[X]) :
    (hasseDeriv ℓ (∑ u, B u * S ^ (u.1 : ℕ) * X ^ ((u.2 : ℕ) * Nat.card F))).eval x =
      (∑ u : Fin q × Fin J, rootHasseDeriv S u.1 ℓ (B u) * X ^ (u.2 : ℕ)).eval x := by
  let := Fintype.ofFinite F
  rw [map_sum, eval_finsetSum, eval_finsetSum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [pow_mul, hasseDeriv_mul_pow_natCard hℓ]
  simp only [eval_mul, eval_pow, eval_X, Nat.card_eq_fintype_card, FiniteField.pow_card,
    eval_rootHasseDeriv hx, mul_comm (B u)]

/-- A nonzero solution of the Stepanov interpolation conditions for the zero set of `S`.
All bounds use the degree cost of positive derivatives, so they apply to relative traces. -/
theorem exists_ne_zero_and_forall_eval_hasseDeriv_sum_mul_X_pow_eq_zero (S : F[X]) {m q D J M : ℕ}
    (hS : ∀ ℓ, 0 < ℓ → (hasseDeriv ℓ S).natDegree ≤ ℓ * m) (hM : M ≤ Nat.card F)
    (hcount : ∑ ℓ ∈ range M, (ℓ * m + D + J) < q * J * (D + 1)) :
    ∃ B : Fin q × Fin J → F[X], (∃ u, B u ≠ 0) ∧ (∀ u, (B u).natDegree ≤ D) ∧
      ∀ x, S.eval x = 0 → ∀ ℓ < M,
        (hasseDeriv ℓ (∑ u, B u * S ^ (u.1 : ℕ) * X ^ ((u.2 : ℕ) * Nat.card F))).eval x = 0 := by
  obtain ⟨B, hne, hB, hz⟩ := exists_ne_zero_and_forall_sum_apply_mul_X_pow_eq_zero
    (D := D) (J := J) (M := M) (fun ℓ ↦ ℓ * m + D)
    (fun ℓ (i : Fin q) ↦ rootHasseDeriv S i ℓ)
    (fun ℓ _ i g hg ↦ (natDegree_rootHasseDeriv_le S hS i ℓ g).trans
      (Nat.add_le_add_left hg _)) (by simpa using hcount)
  refine ⟨B, hne, hB, fun x hx ℓ hℓ ↦ ?_⟩
  rw [eval_hasseDeriv_sum_mul_X_pow hx (hℓ.trans_le hM), hz ℓ hℓ, eval_zero]

end Polynomial
