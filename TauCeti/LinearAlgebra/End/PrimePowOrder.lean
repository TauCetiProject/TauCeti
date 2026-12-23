/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RingTheory.Polynomial.Cyclotomic.NextCoeff

/-!
# Traces of rational endomorphisms of prime-power order

Let `f` be an endomorphism of a finite-dimensional rational vector space `V` with
`f ^ p ^ k = 1` for a prime `p`. Its characteristic polynomial is a product of the cyclotomic
polynomials `Φ_{p ^ i}`, whose traces are `1` for `i = 0`, `-1` for `i = 1` and `0` for `i ≥ 2`.
Hence `tr f = dim V - p * y` for a natural number `y` with `y * (p - 1) ≤ dim V`
(`Module.End.exists_trace_eq_finrank_sub_prime_mul`): the trace takes at most
`dim V / (p - 1) + 1` values. When `f ≠ 1`, moreover `y ≠ 0`.

## References

* J.-P. Serre, *Bounds for the orders of the finite subgroups of G(k)*, arXiv:1011.0346, §2.
-/

public section

open Module Polynomial

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- **The trace of a rational endomorphism of prime-power order.** If `f ^ p ^ k = 1`, then
`tr f = dim V - p * y` for some natural number `y` with `y * (p - 1) ≤ dim V`, and `y = 0` exactly
when `f = 1`. -/
theorem exists_trace_eq_finrank_sub_prime_mul {p : ℕ} (hp : p.Prime) {k : ℕ} {f : End ℚ V}
    (hf : f ^ p ^ k = 1) :
    ∃ y : ℕ, y * (p - 1) ≤ finrank ℚ V ∧ LinearMap.trace ℚ V f = finrank ℚ V - p * y ∧
      (y = 0 ↔ f = 1) := by
  have hfC : f.baseChange ℂ ^ p ^ k = 1 := by
    rw [← LinearMap.baseChange_pow, hf, LinearMap.baseChange_one]
  have hroot (z : ℂ) (hz : aeval z f.charpoly = 0) : z ^ p ^ k = 1 :=
    pow_eq_one_of_isRoot_charpoly hfC <| by
      rwa [LinearMap.charpoly_baseChange, IsRoot, eval_map_algebraMap]
  obtain ⟨y, hy, hy'⟩ :=
    f.charpoly_monic.exists_nextCoeff_add_natDegree_eq_prime_mul_of_forall_pow_eq_one hp hroot
  rw [f.charpoly_natDegree] at hy hy'
  have htr : LinearMap.trace ℚ V f = finrank ℚ V - p * y := by
    rw [LinearMap.trace_eq_neg_charpoly_nextCoeff]
    linear_combination -hy'
  refine ⟨y, hy, htr, fun h ↦ ?_, fun h ↦ ?_⟩
  · -- the trace is the dimension, a condition which can be tested over `ℂ`
    rw [← LinearMap.baseChange_inj ℚ V ℂ, LinearMap.baseChange_one]
    refine eq_one_of_trace_eq_finrank (pow_ne_zero k hp.ne_zero) hfC ?_
    rw [LinearMap.trace_baseChange, htr, h, finrank_baseChange]
    simp
  · rw [h, LinearMap.trace_one] at htr
    have : (p * y : ℚ) = 0 := by linear_combination htr
    simpa [hp.ne_zero] using this

end Module.End
