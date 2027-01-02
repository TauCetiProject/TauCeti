/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Commutator

/-!
# Bol's identity in an associative ring

If `u x = x u + c` with `c` commuting with `u` and `x`, then
`(x² u)^(n + 1) = x^(n + 2) u^(n + 1) x^n`. For `u = d/dz` and `x = c z + d` acting on functions of
`z`, this is the operator form of Bol's identity: the `(n + 1)`-st derivative intertwines the
weights `-n` and `n + 2`. The commutative form, for a derivation applied to powers of linear
elements, is `Derivation.iterate_apply_pow_mul_aeval`.

## References

* G. Bol, *Invarianten linearer Differentialgleichungen*, Abh. Math. Sem. Univ. Hamburg 16
  (1949), 1–28.
-/

public section

namespace TauCeti.Associative

/-- **Bol's identity.** If `u x = x u + c` and `c` commutes with `x` and `u`, then
`(x² u)^(n + 1) = x^(n + 2) u^(n + 1) x^n`. -/
theorem sq_mul_pow_succ_eq_of_commutator_eq {A : Type*} [Semiring A] {u x c : A}
    (h : u * x = x * u + c) (hx : Commute x c) (hu : Commute u c) (n : ℕ) :
    (x ^ 2 * u) ^ (n + 1) = x ^ (n + 2) * u ^ (n + 1) * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : u * x ^ (n + 2) = x ^ (n + 2) * u + (n + 2) • (x ^ (n + 1) * c) :=
      mul_pow_eq_pow_mul_add_nsmul_of_commutator_eq h hx (n + 2)
    have h₂ : u ^ (n + 2) * x = x * u ^ (n + 2) + (n + 2) • (u ^ (n + 1) * c) :=
      pow_mul_eq_mul_pow_add_nsmul_of_commutator_eq h hu (n + 2)
    calc
      _ = x ^ 2 * (u * x ^ (n + 2)) * u ^ (n + 1) * x ^ n := by
        rw [pow_succ', ih]
        simp only [mul_assoc]
      _ = x ^ (n + 3) * (u ^ (n + 2) * x) * x ^ n := by
        rw [h₁, h₂, (hu.pow_left (n + 1)).eq]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← pow_add,
          ← pow_succ]
        simp only [mul_assoc, ← pow_succ']
        simp only [add_comm 2, add_assoc, Nat.reduceAdd]
      _ = _ := by simp only [mul_assoc, pow_succ' x n]

end TauCeti.Associative
