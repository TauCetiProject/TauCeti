/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Inverses of a root of a quadratic relation

Let `E` be a field and `A` an `E`-algebra, not necessarily commutative, for instance a matrix
algebra or the endomorphisms of a vector space. An element `x : A` with
`x ^ 2 + a • x + algebraMap E A b = 0` is a root of the quadratic `X ^ 2 + a X + b`, and it has
explicit inverses: `x` itself is inverse to `-b⁻¹ (x + a)` when `b ≠ 0`, and `1 - x` is inverse
to `(1 + a + b)⁻¹ (x + 1 + a)` when `1 + a + b ≠ 0`. Both expressions are defined for all
scalars, as inverse candidates, and are inverses only under the stated conditions.

When `x` is the Frobenius `φ` of a two-dimensional crystalline representation, these are the
inverses of `φ` and of the Euler operator `1 - φ`, and the composite
`(1 - φ)⁻¹ (1 - p⁻¹ φ⁻¹)` is the explicit linear expression in `φ` of
`TauCeti.quadraticRootOneSubInverse_mul_one_sub_inv_smul_quadraticRootInverse`.
This is the form in which the Euler factors enter the specialization relations of Coleman maps
for modular forms.

## Main definitions

* `TauCeti.quadraticRootInverse a b x`: the inverse candidate `-b⁻¹ (x + a)` for `x`.
* `TauCeti.quadraticRootOneSubInverse a b x`: the inverse candidate
  `(1 + a + b)⁻¹ (x + 1 + a)` for `1 - x`.

## Main statements

* `TauCeti.mul_quadraticRootInverse`, `TauCeti.quadraticRootInverse_mul` and
  `TauCeti.ringInverse_eq_quadraticRootInverse`: for `b ≠ 0`, the candidate is the two-sided
  inverse of `x`.
* `TauCeti.one_sub_mul_quadraticRootOneSubInverse`,
  `TauCeti.quadraticRootOneSubInverse_mul_one_sub` and
  `TauCeti.ringInverse_one_sub_eq_quadraticRootOneSubInverse`: for `1 + a + b ≠ 0`, the second
  candidate is the two-sided inverse of `1 - x`.
* `TauCeti.map_quadraticRootInverse`, `TauCeti.map_quadraticRootOneSubInverse` and their
  matrix forms `Matrix.map_quadraticRootInverse`, `Matrix.map_quadraticRootOneSubInverse`:
  the candidates commute with a field embedding applied to the scalars and the algebra.
* `TauCeti.quadraticRootOneSubInverse_mul_one_sub_inv_smul_quadraticRootInverse`: the explicit
  formula
  `Q (1 - p⁻¹ P) = (p b (1 + a + b))⁻¹ ((1 + a + p b) x + a (1 + a + p b) + b (p - 1))`.

## References

* A. Lei, D. Loeffler, S. L. Zerbes, *Coleman maps and the p-adic regulator*, Algebra & Number
  Theory 5 (2011), §5A, Lemma 5.6 and its proof.
-/

public section

namespace TauCeti

variable {E A : Type*} [Field E] [Ring A] [Algebra E A]

/-- The inverse candidate `-b⁻¹ (x + a)` for a root `x` of `X ^ 2 + a X + b`. It is the
two-sided inverse of `x` when `x ^ 2 + a • x + algebraMap E A b = 0` and `b ≠ 0`
(`TauCeti.mul_quadraticRootInverse`, `TauCeti.quadraticRootInverse_mul`), and is defined
for all scalars. -/
def quadraticRootInverse (a b : E) (x : A) : A :=
  -(b⁻¹ • (x + algebraMap E A a))

theorem quadraticRootInverse_def (a b : E) (x : A) :
    quadraticRootInverse a b x = -(b⁻¹ • (x + algebraMap E A a)) := (rfl)

/-- The inverse candidate `(1 + a + b)⁻¹ (x + 1 + a)` for `1 - x`, where `x` is a root of
`X ^ 2 + a X + b`. It is the two-sided inverse of `1 - x` when
`x ^ 2 + a • x + algebraMap E A b = 0` and `1 + a + b ≠ 0`
(`TauCeti.one_sub_mul_quadraticRootOneSubInverse`,
`TauCeti.quadraticRootOneSubInverse_mul_one_sub`), and is defined for all scalars. -/
def quadraticRootOneSubInverse (a b : E) (x : A) : A :=
  (1 + a + b)⁻¹ • (x + algebraMap E A (1 + a))

theorem quadraticRootOneSubInverse_def (a b : E) (x : A) :
    quadraticRootOneSubInverse a b x = (1 + a + b)⁻¹ • (x + algebraMap E A (1 + a)) := (rfl)

/-- The inverse candidate for `1 - x` is `TauCeti.quadraticRootInverse` applied to `1 - x` and
the coefficients of the shifted quadratic `X ^ 2 - (2 + a) X + (1 + a + b)`, of which `1 - x` is
a root when `x` is a root of `X ^ 2 + a X + b`
(`TauCeti.one_sub_sq_add_smul_add_algebraMap_eq_zero`). -/
theorem quadraticRootOneSubInverse_eq_quadraticRootInverse (a b : E) (x : A) :
    quadraticRootOneSubInverse a b x = quadraticRootInverse (-(2 + a)) (1 + a + b) (1 - x) := by
  rw [quadraticRootOneSubInverse_def, quadraticRootInverse_def, ← smul_neg]
  congr 1
  simp only [map_neg, map_add, map_one, map_ofNat]
  rw [← one_add_one_eq_two]
  abel

/-- If `x` is a root of `X ^ 2 + a X + b`, then `1 - x` is a root of
`X ^ 2 - (2 + a) X + (1 + a + b)`. -/
theorem one_sub_sq_add_smul_add_algebraMap_eq_zero {a b : E} {x : A}
    (h : x ^ 2 + a • x + algebraMap E A b = 0) :
    (1 - x) ^ 2 + (-(2 + a)) • (1 - x) + algebraMap E A (1 + a + b) = 0 := by
  rw [← h, sq, sq, Algebra.algebraMap_eq_smul_one b, Algebra.algebraMap_eq_smul_one (1 + a + b)]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_sub]
  match_scalars <;> ring

section Inverse

variable {a b : E} {x : A}

/-- The quadratic relation, solved for `x * x`. -/
private theorem mul_self_eq_of_sq_add_smul_add_algebraMap_eq_zero
    (h : x ^ 2 + a • x + algebraMap E A b = 0) : x * x = -(a • x) - b • 1 := by
  rw [← Algebra.algebraMap_eq_smul_one, ← sq, ← neg_add', eq_neg_iff_add_eq_zero, ← add_assoc]
  exact h

/-- A root `x` of `X ^ 2 + a X + b` with `b ≠ 0` has right inverse `-b⁻¹ (x + a)`. -/
theorem mul_quadraticRootInverse (h : x ^ 2 + a • x + algebraMap E A b = 0) (hb : b ≠ 0) :
    x * quadraticRootInverse a b x = 1 := by
  rw [quadraticRootInverse_def, Algebra.algebraMap_eq_smul_one]
  simp only [mul_neg, mul_smul_comm, mul_add, mul_one,
    mul_self_eq_of_sq_add_smul_add_algebraMap_eq_zero h]
  match_scalars
  · ring
  · field_simp

/-- A root `x` of `X ^ 2 + a X + b` with `b ≠ 0` has left inverse `-b⁻¹ (x + a)`. -/
theorem quadraticRootInverse_mul (h : x ^ 2 + a • x + algebraMap E A b = 0) (hb : b ≠ 0) :
    quadraticRootInverse a b x * x = 1 := by
  rw [quadraticRootInverse_def, Algebra.algebraMap_eq_smul_one]
  simp only [neg_mul, smul_mul_assoc, add_mul, one_mul,
    mul_self_eq_of_sq_add_smul_add_algebraMap_eq_zero h]
  match_scalars
  · ring
  · field_simp

/-- A root `x` of `X ^ 2 + a X + b` with `b ≠ 0` is a unit. -/
theorem isUnit_of_sq_add_smul_add_algebraMap_eq_zero (h : x ^ 2 + a • x + algebraMap E A b = 0)
    (hb : b ≠ 0) : IsUnit x :=
  ⟨⟨x, _, mul_quadraticRootInverse h hb, quadraticRootInverse_mul h hb⟩, rfl⟩

/-- The inverse of a root `x` of `X ^ 2 + a X + b` with `b ≠ 0` is `-b⁻¹ (x + a)`. -/
theorem ringInverse_eq_quadraticRootInverse (h : x ^ 2 + a • x + algebraMap E A b = 0)
    (hb : b ≠ 0) : Ring.inverse x = quadraticRootInverse a b x :=
  Ring.inverse_unit ⟨x, _, mul_quadraticRootInverse h hb, quadraticRootInverse_mul h hb⟩

/-- For a root `x` of `X ^ 2 + a X + b` with `1 + a + b ≠ 0`, the element
`(1 + a + b)⁻¹ (x + 1 + a)` is a right inverse of `1 - x`. -/
theorem one_sub_mul_quadraticRootOneSubInverse (h : x ^ 2 + a • x + algebraMap E A b = 0)
    (hs : 1 + a + b ≠ 0) : (1 - x) * quadraticRootOneSubInverse a b x = 1 := by
  rw [quadraticRootOneSubInverse_eq_quadraticRootInverse]
  exact mul_quadraticRootInverse (one_sub_sq_add_smul_add_algebraMap_eq_zero h) hs

/-- For a root `x` of `X ^ 2 + a X + b` with `1 + a + b ≠ 0`, the element
`(1 + a + b)⁻¹ (x + 1 + a)` is a left inverse of `1 - x`. -/
theorem quadraticRootOneSubInverse_mul_one_sub (h : x ^ 2 + a • x + algebraMap E A b = 0)
    (hs : 1 + a + b ≠ 0) : quadraticRootOneSubInverse a b x * (1 - x) = 1 := by
  rw [quadraticRootOneSubInverse_eq_quadraticRootInverse]
  exact quadraticRootInverse_mul (one_sub_sq_add_smul_add_algebraMap_eq_zero h) hs

/-- For a root `x` of `X ^ 2 + a X + b` with `1 + a + b ≠ 0`, the element `1 - x` is a unit. -/
theorem isUnit_one_sub_of_sq_add_smul_add_algebraMap_eq_zero
    (h : x ^ 2 + a • x + algebraMap E A b = 0) (hs : 1 + a + b ≠ 0) : IsUnit (1 - x) :=
  isUnit_of_sq_add_smul_add_algebraMap_eq_zero (one_sub_sq_add_smul_add_algebraMap_eq_zero h) hs

/-- For a root `x` of `X ^ 2 + a X + b` with `1 + a + b ≠ 0`, the inverse of `1 - x` is
`(1 + a + b)⁻¹ (x + 1 + a)`. -/
theorem ringInverse_one_sub_eq_quadraticRootOneSubInverse
    (h : x ^ 2 + a • x + algebraMap E A b = 0) (hs : 1 + a + b ≠ 0) :
    Ring.inverse (1 - x) = quadraticRootOneSubInverse a b x := by
  rw [quadraticRootOneSubInverse_eq_quadraticRootInverse]
  exact ringInverse_eq_quadraticRootInverse (one_sub_sq_add_smul_add_algebraMap_eq_zero h) hs

/-- **The Euler-operator formula.** For a root `x` of `X ^ 2 + a X + b` and nonzero `p` and `b`,
with `P` and `Q` the inverse candidates for `x` and `1 - x`,
`Q (1 - p⁻¹ P) = (p b (1 + a + b))⁻¹ ((1 + a + p b) x + a (1 + a + p b) + b (p - 1))`.
No condition on `1 + a + b` is needed: when it vanishes, both sides are zero. -/
theorem quadraticRootOneSubInverse_mul_one_sub_inv_smul_quadraticRootInverse {p : E}
    (h : x ^ 2 + a • x + algebraMap E A b = 0) (hp : p ≠ 0) (hb : b ≠ 0) :
    quadraticRootOneSubInverse a b x * (1 - p⁻¹ • quadraticRootInverse a b x) =
      (p * b * (1 + a + b))⁻¹ • ((1 + a + p * b) • x +
        algebraMap E A (a * (1 + a + p * b) + b * (p - 1))) := by
  rw [quadraticRootOneSubInverse_def, quadraticRootInverse_def,
    Algebra.algebraMap_eq_smul_one (1 + a), Algebra.algebraMap_eq_smul_one a,
    Algebra.algebraMap_eq_smul_one (a * (1 + a + p * b) + b * (p - 1))]
  simp only [mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_neg,
    smul_neg, mul_self_eq_of_sq_add_smul_add_algebraMap_eq_zero h, smul_add, smul_sub]
  match_scalars <;> field_simp <;> ring

end Inverse

section Map

variable {E' A' : Type*} [Field E'] [Ring A'] [Algebra E' A']

/-- The inverse candidate for `x` commutes with a ring map of algebras lying over a map of the
scalar fields. -/
theorem map_quadraticRootInverse (f : E →+* E') (g : A →+* A')
    (hg : ∀ c, g (algebraMap E A c) = algebraMap E' A' (f c)) (a b : E) (x : A) :
    g (quadraticRootInverse a b x) = quadraticRootInverse (f a) (f b) (g x) := by
  simp only [quadraticRootInverse_def, Algebra.smul_def, map_neg, map_mul, map_add, hg,
    map_inv₀]

/-- The inverse candidate for `1 - x` commutes with a ring map of algebras lying over a map of
the scalar fields. -/
theorem map_quadraticRootOneSubInverse (f : E →+* E') (g : A →+* A')
    (hg : ∀ c, g (algebraMap E A c) = algebraMap E' A' (f c)) (a b : E) (x : A) :
    g (quadraticRootOneSubInverse a b x) = quadraticRootOneSubInverse (f a) (f b) (g x) := by
  simp only [quadraticRootOneSubInverse_def, Algebra.smul_def, map_mul, map_add, map_one, hg,
    map_inv₀]

end Map

end TauCeti

namespace Matrix

open TauCeti

variable {n E E' : Type*} [Fintype n] [DecidableEq n] [Field E] [Field E']

/-- Applying a field map to the entries of a matrix and to the scalars commutes with the inverse
candidate of a root of a quadratic. -/
@[simp]
theorem map_quadraticRootInverse (M : Matrix n n E) (a b : E) (f : E →+* E') :
    (quadraticRootInverse a b M).map f = quadraticRootInverse (f a) (f b) (M.map f) :=
  TauCeti.map_quadraticRootInverse f f.mapMatrix
    (fun c ↦ by simp [algebraMap_eq_diagonal, diagonal_map]) a b M

/-- Applying a field map to the entries of a matrix and to the scalars commutes with the inverse
candidate for `1 - M` of a root `M` of a quadratic. -/
@[simp]
theorem map_quadraticRootOneSubInverse (M : Matrix n n E) (a b : E) (f : E →+* E') :
    (quadraticRootOneSubInverse a b M).map f =
      quadraticRootOneSubInverse (f a) (f b) (M.map f) :=
  TauCeti.map_quadraticRootOneSubInverse f f.mapMatrix
    (fun c ↦ by simp [algebraMap_eq_diagonal, diagonal_map]) a b M

end Matrix
