/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.Algebra.Ring.Int.Units
import TauCeti.RingTheory.Norm.Congruence

/-!
# Norms of congruence units

`NumberField.norm_eq_one_of_congruent_one` shows that a global unit congruent to `1` modulo
an integer not dividing `2` has integral norm `1`. It uses
`Algebra.norm_sub_norm_mem_of_sub_mem_map`, the determinant congruence for algebra norms.
-/

public section

open scoped NumberField

namespace NumberField

/-- An integral unit congruent to `1` modulo `N` has integral norm `1` if `N` does not divide `2`
(in particular, if `4 ≤ N`). No assumption of total positivity is needed. See BHW, §9.1,
pp. 1780–1782. -/
theorem norm_eq_one_of_congruent_one {K : Type*} [Field K] (η : (𝓞 K)ˣ) {N : ℤ}
    (hN : ¬ N ∣ (2 : ℤ)) (hη : (η : 𝓞 K) - 1 ∈ Ideal.span {(N : 𝓞 K)}) :
    Algebra.norm ℤ (η : 𝓞 K) = 1 := by
  have hmem : (η : 𝓞 K) - 1 ∈ (Ideal.span {N}).map (algebraMap ℤ (𝓞 K)) := by
    simpa only [Ideal.map_span, Set.image_singleton, algebraMap_int_eq, Int.coe_castRingHom]
      using hη
  have hnorm : N ∣ Algebra.norm ℤ (η : 𝓞 K) - 1 :=
    Ideal.mem_span_singleton.mp (by simpa only [map_one] using
      Algebra.norm_sub_norm_mem_of_sub_mem_map hmem)
  rcases Int.isUnit_eq_one_or (η.isUnit.map (Algebra.norm ℤ)) with h | h
  · exact h
  · have hd : N ∣ (2 : ℤ) := by simpa only [h, Int.reduceSub, dvd_neg] using hnorm
    exact (hN hd).elim

end NumberField
