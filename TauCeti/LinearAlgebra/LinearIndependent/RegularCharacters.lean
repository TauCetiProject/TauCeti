/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.GroupWithZero.Regular
import Mathlib.Tactic.Ring

/-!
# Independence of characters separated by regular differences

Dedekind's independence argument works over a commutative ring with zero divisors provided
each pair of characters has a value at which their difference is regular. This formulation
applies to variable substitutions on polynomial rings over arbitrary coefficient rings.

The argument adapts Mathlib's `linearIndependent_monoidHom`: its cancellation of a nonzero
difference in a domain is replaced by cancellation of a regular difference.
-/

public section

namespace TauCeti

/-- Multiplicative characters are linearly independent when every pair can be separated by
a regular difference of values. The coefficient ring may have zero divisors. -/
theorem linearIndependent_monoidHom_of_isRegular {ι G R : Type*} [MulOneClass G] [CommRing R]
    (f : ι → G →* R) (hf : ∀ i j, i ≠ j → ∃ x, IsRegular (f i x - f j x)) :
    LinearIndependent R (fun i ↦ (f i : G → R)) := by
  classical
  apply linearIndependent_iff'.2
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro c hc
    have hz (x : G) : ∑ i ∈ insert a s, c i * f i x = 0 := by
      simpa using congrFun hc x
    have hd (i : ι) (hi : i ∈ s) (x : G) : c i * (f i x - f a x) = 0 := by
      apply ih (fun j ↦ c j * (f j x - f a x)) ?_ i hi
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc
        ∑ j ∈ s, c j * (f j x - f a x) * f j y =
            ∑ j ∈ insert a s, c j * (f j x - f a x) * f j y := by
          simp [Finset.sum_insert ha]
        _ = (∑ j ∈ insert a s, c j * f j (x * y)) -
            f a x * ∑ j ∈ insert a s, c j * f j y := by
          simp only [map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [hz, hz]; ring
    have hs (i : ι) (hi : i ∈ s) : c i = 0 := by
      obtain ⟨x, hx⟩ := hf i a (fun h ↦ ha (h ▸ hi))
      exact hx.right.mul_right_eq_zero_iff.mp (hd i hi x)
    have hca : c a = 0 := by
      have hsum : ∑ i ∈ s, c i = 0 := Finset.sum_eq_zero hs
      simpa [Finset.sum_insert ha, hsum] using hz 1
    exact (Finset.forall_mem_insert ..).2 ⟨hca, hs⟩

end TauCeti
