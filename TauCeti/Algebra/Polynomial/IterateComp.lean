/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Tower

/-! # Iterated polynomial composition

`Polynomial.iterate_comp_right_eq_comp` expresses repeated right composition as composition
with an iterate. Right composition passes through left iteration
(`Polynomial.iterate_comp_comp`), so composing iterates adds their indices
(`Polynomial.iterate_comp_X_comp_iterate_comp_X`). Iteration preserves commutation
(`Polynomial.iterate_comp_X_comp_comm`), in particular with scalings
(`Polynomial.iterate_comp_X_comp_C_mul`).

`Polynomial.map_iterate_comp` commutes coefficient maps with iteration, and
`Polynomial.IsMonicOfDegree.iterate_comp` preserves monicity and raises the degree to the iteration
count. `Polynomial.iterate_comp_mul_X_succ` factors successive iterates,
`Polynomial.iterate_comp_X_pow` computes the iterates of a power of `X`,
`Polynomial.iterate_comp_X_add_one_pow_sub_one` those of `(X + 1) ^ q - 1`, and
`Polynomial.derivative_iterate_comp_X_of_derivative_eq_C` computes their derivative for a polynomial
with constant derivative. The iterates of evaluation at a polynomial `Q` over `R` commute with
`R`-algebra maps (`Polynomial.algHom_iterate_aeval`) and fix `0` when `Q(0) = 0`
(`Polynomial.iterate_aeval_zero`). The value of an iterate from `q` at a point is the value of the
iterate from `X` at the image of the point under `q` (`Polynomial.aeval_iterate_comp`). At a point
of an algebra over an `R`-algebra `S`, the iterates from `X` of a polynomial over `R` and of its
base change to `S` have the same value (`Polynomial.aeval_iterate_comp_map_algebraMap`). We use
Mathlib's `Polynomial.map_comp`, `Polynomial.IsMonicOfDegree.comp`, and
`Polynomial.derivative_comp`. -/

public section

namespace Polynomial

variable {R : Type*}

section Iterate

variable [CommSemiring R]

/-- Composing `k` times on the right with `p` is composing with the `k`-th iterate of `p`. -/
theorem iterate_comp_right_eq_comp (p q : R[X]) (k : ℕ) :
    (fun h : R[X] ↦ h.comp p)^[k] q = q.comp (p.comp^[k] X) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply', comp_assoc]

/-- Right composition passes through any number of left compositions by `p`. -/
theorem iterate_comp_comp (p q r : R[X]) (k : ℕ) :
    (p.comp^[k] q).comp r = p.comp^[k] (q.comp r) :=
  Function.Semiconj.iterate_right (f := fun t : R[X] ↦ t.comp r)
    (ga := p.comp) (gb := p.comp) (fun t ↦ comp_assoc p t r) k q

/-- The composite of the `k`-th and the `l`-th iterate of `p` is the `(k + l)`-th iterate. -/
theorem iterate_comp_X_comp_iterate_comp_X (p : R[X]) (k l : ℕ) :
    (p.comp^[k] X).comp (p.comp^[l] X) = p.comp^[k + l] X := by
  rw [iterate_comp_comp, X_comp, Function.iterate_add_apply]

/-- Every iterate of a polynomial commutes with any polynomial commuting with it. -/
theorem iterate_comp_X_comp_comm {p u : R[X]} (h : p.comp u = u.comp p) (k : ℕ) :
    (p.comp^[k] X).comp u = u.comp (p.comp^[k] X) := by
  have hc : Function.Commute p.comp u.comp := fun t ↦ by
    rw [← comp_assoc, h, comp_assoc]
  rw [iterate_comp_comp, X_comp, ← hc.iterate_left k X, comp_X]

/-- If `p(ε X) = ε p(X)`, then the iterates of `p` have the same property. -/
theorem iterate_comp_X_comp_C_mul {p : R[X]} {ε : R} (hp : p.comp (C ε * X) = C ε * p) (k : ℕ)
    (q : R[X]) : (p.comp^[k] X).comp (C ε * q) = C ε * (p.comp^[k] X).comp q := by
  have h : p.comp (C ε * X) = (C ε * X).comp p := by simpa using hp
  simpa [comp_assoc] using congr(($(iterate_comp_X_comp_comm h k)).comp q)

end Iterate

/-- Coefficient maps commute with repeated composition. -/
@[simp] theorem map_iterate_comp {S : Type*} [Semiring R] [Semiring S]
    (p q : R[X]) (φ : R →+* S) (n : ℕ) :
    (p.comp^[n] q).map φ = (p.map φ).comp^[n] (q.map φ) :=
  (Function.Semiconj.iterate_right (map_comp φ p) n) q

/-- A monic polynomial of degree `d` iterates to a monic polynomial of degree `d ^ n`. -/
theorem IsMonicOfDegree.iterate_comp [Semiring R] [Nontrivial R] {p : R[X]} {d : ℕ}
    (hp : p.IsMonicOfDegree d) (n : ℕ) : (p.comp^[n] X).IsMonicOfDegree (d ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, Function.iterate_zero_apply] using isMonicOfDegree_X R
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    by_cases hd : d = 0
    · have hp' : p = 1 := isMonicOfDegree_zero_iff.mp (hd ▸ hp)
      simp only [hd, hp', one_comp, zero_mul, isMonicOfDegree_zero_iff]
    · exact hp.comp (pow_ne_zero _ hd) ih

/-- For `p = g * X`, the next iterate is the composition of `g` with the preceding
iterate, times that preceding iterate. -/
theorem iterate_comp_mul_X_succ [Semiring R] (g : R[X]) (n : ℕ) :
    (g * X).comp^[n + 1] X = g.comp ((g * X).comp^[n] X) * (g * X).comp^[n] X := by
  rw [Function.iterate_succ_apply', mul_X_comp]

/-- The `n`-fold iterate of composition by `X ^ q` sends `p` to `p ^ (q ^ n)`. -/
@[simp] theorem iterate_comp_X_pow [Semiring R] (p : R[X]) (q n : ℕ) :
    (X ^ q : R[X]).comp^[n] p = p ^ (q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', X_pow_comp, ih, ← pow_mul, pow_succ]

/-- The `n`-th iterate of `(X + 1) ^ q - 1` is `(X + 1) ^ q ^ n - 1`. -/
@[simp] theorem iterate_comp_X_add_one_pow_sub_one [Ring R] (q n : ℕ) :
    ((X + 1) ^ q - 1 : R[X]).comp^[n] X = (X + 1) ^ q ^ n - 1 := by
  have h (Q : R[X]) (j : ℕ) : ((X + 1) ^ j : R[X]).comp Q = (Q + 1) ^ j := by
    induction j with
    | zero => simp
    | succ j ih => simp [pow_succ, mul_add, ih]
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, h, pow_succ, pow_mul]

variable [CommSemiring R]

/-- If `p' = C c`, the derivative of the `n`-fold iterate of `p` from `X` is `C (c ^ n)`. -/
theorem derivative_iterate_comp_X_of_derivative_eq_C {p : R[X]} {c : R}
    (h : p.derivative = C c) (n : ℕ) : derivative (p.comp^[n] X) = C (c ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', derivative_comp, h, C_comp, ih, ← C_mul, pow_succ]

section Aeval

variable {A : Type*} [Semiring A] [Algebra R A] {Q : R[X]}

/-- An `R`-algebra map commutes with the iterates of evaluation at `Q`. -/
theorem algHom_iterate_aeval {B : Type*} [Semiring B] [Algebra R B] {F : Type*} [FunLike F A B]
    [AlgHomClass F R A B] (f : F) (n : ℕ) (a : A) :
    f ((fun c ↦ aeval c Q)^[n] a) = (fun c ↦ aeval c Q)^[n] (f a) :=
  Function.Semiconj.iterate_right (fun c ↦ (aeval_algHom_apply f c Q).symm) n a

/-- The value at `a` of the iterates of `p` from `q` is that of the iterates of `p` from `X` at the
point `q(a)`. -/
theorem aeval_iterate_comp (p q : R[X]) (n : ℕ) (a : A) :
    aeval a (p.comp^[n] q) = aeval (aeval a q) (p.comp^[n] X) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', aeval_comp, ih]

/-- The iterates from `X` of `p` and of its base change to an `R`-algebra `S` have the same values
at the points of an `S`-algebra. -/
@[simp]
theorem aeval_iterate_comp_map_algebraMap {S : Type*} [CommSemiring S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] (p : R[X]) (n : ℕ) (a : A) :
    aeval a ((p.map (algebraMap R S)).comp^[n] X) = aeval a (p.comp^[n] X) := by
  rw [← aeval_map_algebraMap S a (p.comp^[n] X), map_iterate_comp, map_X]

/-- If `Q(0) = 0`, every iterate of evaluation at `Q` fixes `0`. -/
theorem iterate_aeval_zero (hQ : Q.eval 0 = 0) (n : ℕ) : (fun c : A ↦ aeval c Q)^[n] 0 = 0 :=
  Function.iterate_fixed (by rw [← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero, hQ,
    map_zero]) n

end Aeval

end Polynomial
