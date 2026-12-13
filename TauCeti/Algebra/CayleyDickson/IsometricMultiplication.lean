/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CayleyDickson.Quaternion

/-!
# Isometric left multiplication in the Cayley–Dickson double of the quaternions

The double of the quaternions (the compact octonions) has two remarkable properties:

1. **Adjoint identity**: the trace pairing `trace (x * star y)` satisfies
   `trace (a * x * star y) = trace (x * star (star a * y))`,
   i.e. left multiplication by `a` has adjoint equal to left multiplication by `star a`.

2. **Conformal property**: `trace (a * x * star (a * y)) = normSq a * trace (x * star y)`,
   i.e. left multiplication by `a` scales all inner products by `normSq a`.

Together, these mean that the operator norm of left multiplication equals the vector norm:
`σ(L(a)) = √(normSq a)`, giving O(1) spectral normalization for composition-algebra
neural networks. By the Hurwitz theorem, this characterizes ℝ, ℂ, ℍ, and 𝕆.

The conformal property is proved by polarizing the composition law `normSq (a * x) = normSq a *
normSq x`: applying `normSq_add_eq_add_trace_mul_star` to both `(a * x, a * y)` and `(x, y)`, then
using `mul_add` and `normSq_mul` to relate the two, one obtains the isometry identity from the
multiplicativity of the norm by a linear combination.

## References

* Kuznetsov, *35 Controlled Experiments on Exotic Algebra Neural Networks* (2026)
* J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), §2.2
-/

open scoped Quaternion

public section

namespace TauCeti.CayleyDickson

variable {R : Type*} [CommRing R] (x y z a : CayleyDickson ℍ[R])

/-- **Adjoint of left multiplication**: the trace inner product `trace (x * star y)` satisfies
`trace (a * x * star y) = trace (x * star (star a * y))`.

Since `star (star a * y) = star y * a`, this says `⟨a x, y⟩ = ⟨x, ā y⟩` for the trace pairing,
i.e. the adjoint of left multiplication by `a` is left multiplication by `star a`.

The proof rewrites `star (star a * y)` to `star y * a` and then uses trace cyclicity. -/
theorem trace_lmul_adjoint :
    trace (a * x * star y) = trace (x * star (star a * y)) := by
  rw [star_mul, star_star, ← trace_mul_assoc x (star y) a]
  exact (trace_mul_cycle x (star y) a).symm

/-- **Isometric left multiplication**: the trace inner product satisfies
`trace (a * x * star (a * y)) = normSq a * trace (x * star y)`.

Left multiplication by `a` scales all inner products by `normSq a`, so `L(a)` is conformal
with conformal factor `normSq a`. This is the polarized form of `normSq_mul`.

The proof polarizes the composition law: applying the trace-norm formula
`N(u + v) = N u + N v + T(u * star v)` to `u = a * x, v = a * y`, using left
distributivity `a * x + a * y = a * (x + y)` and `normSq_mul` three times,
then comparing with the same formula at `u = x, v = y`. -/
theorem trace_lmul_isometry :
    trace (a * x * star (a * y)) = normSq a * trace (x * star y) := by
  -- Polarization of the norm at (a * x, a * y)
  have pol_ax := normSq_add_eq_add_trace_mul_star (a * x) (a * y)
  -- Left distributivity and normSq_mul
  rw [show a * x + a * y = a * (x + y) from (mul_add a x y).symm,
      normSq_mul, normSq_mul a x, normSq_mul a y] at pol_ax
  -- Polarization of the norm at (x, y); substitute into pol_ax
  rw [normSq_add_eq_add_trace_mul_star x y] at pol_ax
  -- Expand normSq a * (normSq x + normSq y + trace(x * star y))
  rw [mul_add, mul_add] at pol_ax
  -- pol_ax : (A + B) + normSq a * trace(x * star y) = (A + B) + trace(a*x * star(a*y))
  exact (add_left_cancel pol_ax).symm

/-- Self-pairing case: recovers the composition law via the trace. -/
theorem trace_lmul_self_pairing :
    trace (a * x * star (a * x)) = normSq a * trace (x * star x) :=
  trace_lmul_isometry x x a

/-- For a **unit** octonion (`normSq a = 1`), left multiplication is an exact isometry
of the trace inner product: `trace (a * x * star (a * y)) = trace (x * star y)`. -/
theorem trace_lmul_isometry_unit (ha : normSq a = 1) :
    trace (a * x * star (a * y)) = trace (x * star y) := by
  rw [trace_lmul_isometry, ha, one_mul]

end TauCeti.CayleyDickson
