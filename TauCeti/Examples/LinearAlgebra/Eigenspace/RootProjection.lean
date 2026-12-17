/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.LinearAlgebra.Eigenspace.RootProjection
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Examples of the projection of an isolated root

Let `f` be the endomorphism of `K⁴` whose matrix has diagonal entries `a, b, b, c` and one further
entry `n`, in the second row and the third column. For `n = 0` it is diagonal; for `n ≠ 0` the block
of `b` is not diagonalizable. A polynomial `q` in `f` acts in coordinates through the values `q(a)`,
`q(b)` and `q(c)`, and the entry `n` contributes the derivative of `q` at `b`.

The characteristic polynomial of `f` is `(X - a) q` with `q = (X - b)² (X - c)`. Suppose that `a` is
different from `b` and `c`; the case `b = c` is allowed.

* The projection `q(a)⁻¹ q(f)` is the projection onto the first coordinate, for every `n`.
* With a single factor `X - b`, the polynomial `r = (X - b) (X - c)` still takes the value `0` at
  `b` and `c`, but its derivative at `b` is `b - c`. So if `n ≠ 0` and `b ≠ c`, then `r(a)⁻¹ r(f)`
  does not kill the third basis vector, and it is not a projection onto the `a`-eigenspace.
* The first coordinate `l` satisfies `l ∘ f = a • l`, so every line on which `l` is nonzero projects
  isomorphically onto the `a`-eigenspace.

If `a` is also a root of `q`, then `q(a)` is not a unit and the formula gives `0`.
-/

public section

open Module Module.End Polynomial

namespace TauCeti.Examples.IsolatedRootProjection

variable {K : Type*} [Field K] {a b c n : K}

/-- The endomorphism of `K⁴` whose matrix has diagonal entries `a, b, b, c` and the entry `n` in the
second row and the third column. -/
def blockEnd (a b c n : K) : End K (Fin 4 → K) :=
  Matrix.mulVecLin !![a, 0, 0, 0; 0, b, n, 0; 0, 0, b, 0; 0, 0, 0, c]

/-- `blockEnd a b c n` in coordinates. -/
theorem blockEnd_apply (x : Fin 4 → K) :
    blockEnd a b c n x = ![a * x 0, b * x 1 + n * x 2, b * x 2, c * x 3] := by
  ext i
  fin_cases i <;> simp [blockEnd, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The characteristic polynomial of `blockEnd a b c n` is `(X - a) (X - b)² (X - c)`. -/
theorem charpoly_blockEnd :
    (blockEnd a b c n).charpoly = (X - C a) * ((X - C b) ^ 2 * (X - C c)) := by
  rw [blockEnd, Matrix.charpoly_mulVecLin, Matrix.charpoly_of_isUpperTriangular]
  · simp [Fin.prod_univ_four, pow_two, mul_assoc]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

/-- A polynomial in `blockEnd a b c n`, in coordinates. The entry `n` contributes the derivative of
`q` at `b`. -/
theorem aeval_blockEnd (q : K[X]) (x : Fin 4 → K) :
    aeval (blockEnd a b c n) q x =
      ![q.eval a * x 0, q.eval b * x 1 + n * (derivative q).eval b * x 2, q.eval b * x 2,
        q.eval c * x 3] := by
  induction q using Polynomial.induction_on generalizing x with
  | C r => ext i; fin_cases i <;> simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq]
    ext i
    fin_cases i <;> simp <;> ring
  | monomial m r h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp, h, blockEnd_apply]
    ext i
    fin_cases i <;> simp [derivative_mul] <;> ring

/-- The projection of the root `a` in coordinates, for a polynomial `q` with `q(a) ≠ 0`. -/
theorem isolatedRootProjection_blockEnd {q : K[X]} (hq : q.eval a ≠ 0) (x : Fin 4 → K) :
    (blockEnd a b c n).isolatedRootProjection a q x =
      ![x 0, (q.eval b * x 1 + n * (derivative q).eval b * x 2) / q.eval a,
        q.eval b * x 2 / q.eval a, q.eval c * x 3 / q.eval a] := by
  rw [isolatedRootProjection_def, LinearMap.smul_apply, aeval_blockEnd]
  ext i
  fin_cases i <;> simp [hq, inv_mul_eq_div]

/-- The projection of the isolated root `a` is the first coordinate, for every `n` and also when
`b = c`: the polynomial `(X - b)² (X - c)` vanishes at `b` and `c`, and its derivative vanishes at
`b`. -/
example (hb : a ≠ b) (hc : a ≠ c) (x : Fin 4 → K) :
    (blockEnd a b c n).isolatedRootProjection a ((X - C b) ^ 2 * (X - C c)) x =
      ![x 0, 0, 0, 0] := by
  rw [isolatedRootProjection_blockEnd (by simp [sub_eq_zero, hb, hc])]
  simp [derivative_mul, derivative_pow]

/-- With only one factor `X - b`, the formula has a second term, because the derivative of
`(X - b) (X - c)` at `b` is `b - c`. The term is nonzero at the third basis vector when `n ≠ 0` and
`b ≠ c`. -/
example (hb : a ≠ b) (hc : a ≠ c) (x : Fin 4 → K) :
    (blockEnd a b c n).isolatedRootProjection a ((X - C b) * (X - C c)) x =
      ![x 0, n * (b - c) * x 2 / ((a - b) * (a - c)), 0, 0] := by
  rw [isolatedRootProjection_blockEnd (by simp [sub_eq_zero, hb, hc])]
  simp [derivative_mul]

/-- A line on which the first coordinate is nonzero projects isomorphically onto the
`a`-eigenspace. -/
example (hb : a ≠ b) (hc : a ≠ c) {v : Fin 4 → K} (hv : v 0 ≠ 0) :
    Set.BijOn ((blockEnd a b c n).isolatedRootProjection a ((X - C b) ^ 2 * (X - C c)))
      (K ∙ v) ((blockEnd a b c n).eigenspace a) := by
  refine bijOn_isolatedRootProjection (l := LinearMap.proj 0) charpoly_blockEnd
    (by simp [sub_ne_zero.2 hb, sub_ne_zero.2 hc])
    (LinearMap.ext fun x ↦ by simp [blockEnd_apply]) ?_ ?_
  · rw [Ne, Submodule.span_singleton_eq_bot]
    rintro rfl
    simp at hv
  · rintro x hx y hy hxy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp_all

/-- If `a` is also a root of `q`, the formula gives `0`, here for `f = a` and `q = X - a`, although
the `a`-eigenspace is the whole space. -/
example : (algebraMap K (End K K) a).isolatedRootProjection a (X - C a) = 0 := by
  simp [isolatedRootProjection_def]

end TauCeti.Examples.IsolatedRootProjection
