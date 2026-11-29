/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Separating finite prime support from a rational level

A finite set of primes whose norm product is coprime to an integer misses all the primes
containing that integer. This lets one add auxiliary primes to a level without overlapping its
original prime support.
-/

public section

open IsDedekindDomain NumberField

namespace Finset

/-- If the product of the prime norms is coprime to `M`, none of the primes lie over `M`,
in the sense of containing its image in the ring of integers. -/
theorem disjoint_setOf_natCast_mem_of_coprime_prod_absNorm {K : Type*} [Field K] [NumberField K]
    (Q : Finset (HeightOneSpectrum (𝓞 K))) {M : ℕ}
    (hM : (∏ w ∈ Q, w.asIdeal.absNorm).Coprime M) :
    Disjoint (Q : Set (HeightOneSpectrum (𝓞 K))) {w | (M : 𝓞 K) ∈ w.asIdeal} := by
  refine Set.disjoint_left.mpr fun w hw ↦ ?_
  have h := Nat.coprime_prod_left_iff.mp hM w hw
  exact Ideal.natCast_notMem_of_coprime_absNorm w.isPrime.ne_top h.symm

end Finset
