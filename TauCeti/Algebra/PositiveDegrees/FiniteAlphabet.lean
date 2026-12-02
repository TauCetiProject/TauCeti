/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Algebra.PositiveDegrees.Map

/-!
# Positive degree maps from a finite alphabet

Assign a nonzero allowed exponent to each coordinate of the nonnegative orthant.
The resulting additive map is a positive degree map with identity cutoff modulus:
each assigned exponent contributes at least one to the target degree per occurrence.

Adapted from the degree comparison in `Mei/Algebra/PositiveDegrees/FiniteAlphabet.lean`
in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`bf3986029ff4d3eb4025d4067489511b0724374e` (Apache 2.0).
-/

public section

namespace TauCeti.PositiveDegreeMap

variable {E M : Type*} [Fintype E] [AddCommGroup M] {d : PositiveDegrees M}
  (m : E → M) (hm : ∀ a, m a ∈ d.monoid) (hne : ∀ a, m a ≠ 0)

/-- Extend nonzero allowed exponents to a positive degree map on the finite orthant. -/
noncomputable def ofOrthant : PositiveDegreeMap (PositiveDegrees.orthant E) d :=
  ofBound (Fintype.linearCombination ℤ m).toAddMonoidHom
    (fun x hx => by
      change Fintype.linearCombination ℤ m x ∈ d.monoid
      rw [Fintype.linearCombination_apply]
      refine AddSubmonoid.sum_mem _ fun a _ => ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((PositiveDegrees.mem_orthant_monoid.mp hx) a)
      rw [hn, natCast_zsmul]
      exact d.monoid.nsmul_mem (hm a) n)
    1 (fun x hx => by
      change (PositiveDegrees.orthant E).degree x ≤ 1 * d.degree (Fintype.linearCombination ℤ m x)
      rw [one_mul, PositiveDegrees.orthant_degree, Fintype.linearCombination_apply, map_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [map_zsmul, zsmul_eq_mul]
      have hpos := d.degree_pos (hm a) (hne a)
      exact le_mul_of_one_le_right ((PositiveDegrees.mem_orthant_monoid.mp hx) a) (by omega))

/-- The extension is the linear combination of the exponents with the given multiplicities. -/
@[simp]
theorem ofOrthant_apply (x : E → ℤ) :
    ofOrthant m hm hne x = ∑ a, x a • m a := by
  rw [ofOrthant, ofBound_apply]
  exact Fintype.linearCombination_apply ℤ m x

/-- The orthant extension preserves the cutoff order. -/
@[simp]
theorem ofOrthant_modulus (k : ℕ) :
    (ofOrthant m hm hne).modulus k = k := by
  rw [ofOrthant, ofBound_modulus, one_mul]

end TauCeti.PositiveDegreeMap
