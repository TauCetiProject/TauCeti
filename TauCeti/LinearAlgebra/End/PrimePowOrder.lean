/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow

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

/-- The degree and the coefficient below the leading one of `Φ_{p ^ i}`. -/
private theorem exists_nextCoeff_cyclotomic_add_natDegree {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∃ y : ℕ, y * (p - 1) ≤ (cyclotomic (p ^ i) ℚ).natDegree ∧
      (cyclotomic (p ^ i) ℚ).nextCoeff + (cyclotomic (p ^ i) ℚ).natDegree = p * y := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : ((p - 1 : ℕ) : ℚ) = p - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rcases i with _ | _ | j
  · refine ⟨0, by simp, ?_⟩
    rw [pow_zero, cyclotomic_one, ← C_1, nextCoeff_X_sub_C, natDegree_X_sub_C]
    simp
  · refine ⟨1, by simp [natDegree_cyclotomic, Nat.totient_prime hp], ?_⟩
    rw [nextCoeff_cyclotomic_prime_pow, natDegree_cyclotomic, zero_add, pow_one,
      Nat.totient_prime hp, hp1]
    simp
  · have hdeg : (cyclotomic (p ^ (j + 1 + 1)) ℚ).natDegree = p * (p ^ j * (p - 1)) := by
      rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp]
      ring
    refine ⟨p ^ j * (p - 1), ?_, ?_⟩
    · rw [hdeg, mul_comm p]
      exact Nat.mul_le_mul_left _ (Nat.sub_le p 1)
    · rw [nextCoeff_cyclotomic_prime_pow, hdeg]
      simp

/-- A monic rational polynomial all of whose complex roots have order dividing `p ^ k` is a product
of polynomials `Φ_{p ^ i}`, which determines the coefficient below the leading one up to one
bounded parameter. -/
private theorem exists_nextCoeff_add_natDegree {p : ℕ} (hp : p.Prime) (k : ℕ) (f : ℚ[X])
    (hf : f.Monic) (hroot : ∀ z : ℂ, aeval z f = 0 → z ^ p ^ k = 1) :
    ∃ y : ℕ, y * (p - 1) ≤ f.natDegree ∧ f.nextCoeff + f.natDegree = p * y := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  subst hn
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · exact ⟨0, by simp, by simp [nextCoeff, h0]⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f (natDegree_pos_iff_degree_pos.1 hpos).ne'
  -- the minimal polynomial of the root `z` is the cyclotomic polynomial of its order
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one (hroot z hz))
  have hzi : IsPrimitiveRoot z (p ^ i) := hi ▸ IsPrimitiveRoot.orderOf z
  have hdvd : cyclotomic (p ^ i) ℚ ∣ f := by
    rw [cyclotomic_eq_minpoly_rat hzi (pow_pos hp.pos i)]
    exact minpoly.dvd ℚ z hz
  obtain ⟨g, rfl⟩ := hdvd
  have hc := cyclotomic.monic (p ^ i) ℚ
  have hg : g.Monic := hc.of_mul_monic_left hf
  have hcpos : 0 < (cyclotomic (p ^ i) ℚ).natDegree := by
    rw [natDegree_cyclotomic]
    exact Nat.totient_pos.2 (pow_pos hp.pos i)
  obtain ⟨a, ha, ha'⟩ := exists_nextCoeff_cyclotomic_add_natDegree hp i
  obtain ⟨b, hb, hb'⟩ := ih g.natDegree (by rw [hc.natDegree_mul hg]; omega) g hg
    (fun w hw ↦ hroot w (by simp [hw])) rfl
  refine ⟨a + b, ?_, ?_⟩
  · rw [hc.natDegree_mul hg, add_mul]
    exact add_le_add ha hb
  · rw [hc.nextCoeff_mul hg, hc.natDegree_mul hg]
    push_cast
    linear_combination ha' + hb'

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
  obtain ⟨y, hy, hy'⟩ := exists_nextCoeff_add_natDegree hp k f.charpoly f.charpoly_monic
    fun z hz ↦ pow_eq_one_of_isRoot_charpoly hfC <| by
      rwa [LinearMap.charpoly_baseChange, IsRoot, eval_map_algebraMap]
  rw [f.charpoly_natDegree] at hy hy'
  have htr : LinearMap.trace ℚ V f = finrank ℚ V - p * y := by
    let b := finBasis ℚ V
    rw [LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace_eq_neg_charpoly_nextCoeff,
      LinearMap.charpoly_toMatrix]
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
