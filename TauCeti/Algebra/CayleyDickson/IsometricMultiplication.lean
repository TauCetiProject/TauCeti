/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CayleyDickson.Quaternion

/-!
# Conformal left multiplication in the Cayley–Dickson double of the quaternions

The double of the quaternions (the compact octonions) has two remarkable algebraic properties
for the trace bilinear form `trace (x * star y)`:

## Main results

* `TauCeti.CayleyDickson.trace_lmul_adjoint`: the adjoint identity
  `trace (a * x * star y) = trace (x * star (star a * y))`,
  i.e. the adjoint of `L(a)` is `L(star a)`.
* `TauCeti.CayleyDickson.trace_lmul_conformal`: the conformal property
  `trace (a * x * star (a * y)) = normSq a * trace (x * star y)`,
  i.e. `L(a)` scales all inner products by `normSq a`. This is the polarized form of
  the composition law `normSq (a * x) = normSq a * normSq x`.
* `TauCeti.CayleyDickson.trace_lmul_conformal_unit`: for unit octonions, `L(a)` is an
  exact isometry of the trace pairing.

These hold over any `[CommRing R]` (not just `ℝ`). Over `ℝ`, the trace pairing relates to the
Hilbert-space inner product via `real_inner_eq_trace_mul_star` from
`TauCeti.Analysis.CayleyDickson.Quaternion`, and `trace_lmul_conformal` specializes to
`inner_mul_mul_left` from the same file.

## References

* J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), 145–205, §2.2
  (composition law and norm multiplicativity).
* T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*,
  §1.8 (norm form and trace pairing).
-/

open scoped Quaternion

public section

namespace TauCeti.CayleyDickson

variable {R : Type*} [CommRing R] (x y a : CayleyDickson ℍ[R])

/-- **Adjoint of left multiplication**: the trace inner product `trace (x * star y)` satisfies
`trace (a * x * star y) = trace (x * star (star a * y))`.

Since `star (star a * y) = star y * a`, this says `⟨a x, y⟩ = ⟨x, ā y⟩` for the trace pairing,
i.e. the adjoint of left multiplication by `a` is left multiplication by `star a`.

The proof rewrites `star (star a * y)` to `star y * a` and then uses trace cyclicity. -/
theorem trace_lmul_adjoint :
    trace (a * x * star y) = trace (x * star (star a * y)) := by
  rw [star_mul, star_star, ← trace_mul_assoc x (star y) a]
  exact (trace_mul_cycle x (star y) a).symm

/-- **Conformal left multiplication**: the trace inner product satisfies
`trace (a * x * star (a * y)) = normSq a * trace (x * star y)`.

Left multiplication by `a` scales all inner products by `normSq a`. This is the
polarized form of the composition law `normSq_mul`.

The proof polarizes the composition law: applying the trace-norm formula
`N(u + v) = N u + N v + T(u * star v)` to `u = a * x, v = a * y`, using left
distributivity `a * x + a * y = a * (x + y)` and `normSq_mul` three times,
then comparing with the same formula at `u = x, v = y`. -/
theorem trace_lmul_conformal :
    trace (a * x * star (a * y)) = normSq a * trace (x * star y) := by
  have pol_ax := normSq_add_eq_add_trace_mul_star (a * x) (a * y)
  rw [show a * x + a * y = a * (x + y) from (mul_add a x y).symm,
      normSq_mul, normSq_mul a x, normSq_mul a y] at pol_ax
  rw [normSq_add_eq_add_trace_mul_star x y] at pol_ax
  rw [mul_add, mul_add] at pol_ax
  exact (add_left_cancel pol_ax).symm

/-- Self-pairing case of `trace_lmul_conformal`:
`trace (a * x * star (a * x)) = normSq a * trace (x * star x)`. -/
theorem trace_lmul_conformal_self :
    trace (a * x * star (a * x)) = normSq a * trace (x * star x) :=
  trace_lmul_conformal x x a

/-- For a **unit** octonion (`normSq a = 1`), left multiplication is an exact isometry
of the trace inner product: `trace (a * x * star (a * y)) = trace (x * star y)`. -/
theorem trace_lmul_conformal_unit (ha : normSq a = 1) :
    trace (a * x * star (a * y)) = trace (x * star y) := by
  rw [trace_lmul_conformal, ha, one_mul]

end TauCeti.CayleyDickson
