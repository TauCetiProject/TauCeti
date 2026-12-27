/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Data.ZMod.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Reduction to prime fields

Degree-one primes of a number field give maps from its ring of integers to prime fields.
There are infinitely many such primes (`TauCeti.infinite_setOf_prime_absNorm`).
Their norms take infinitely many distinct values, so such maps can be chosen in arbitrarily
large characteristic. This allows a finite collection of integral elements to be reduced
simultaneously to the same prime field.
-/

public section

open IsDedekindDomain
open scoped NumberField

/-- For every number field `K`, infinitely many rational primes `p` admit a reduction map
from the ring of integers of `K` to `ℤ/pℤ`. -/
theorem TauCeti.infinite_setOf_nonempty_ringHom_zmod (K : Type*) [Field K] [NumberField K] :
    {p : ℕ | p.Prime ∧ Nonempty (𝓞 K →+* ZMod p)}.Infinite := by
  intro h
  apply TauCeti.infinite_setOf_prime_absNorm (K := K)
  refine Set.Finite.of_finite_fibers (fun v ↦ Ideal.absNorm v.asIdeal) (h.subset ?_) ?_
  · rintro p ⟨v, hp, rfl⟩
    have : Fact (Ideal.absNorm v.asIdeal).Prime := ⟨hp⟩
    obtain ⟨e⟩ := Ideal.nonempty_ringEquiv_zmod_of_absNorm_eq (v := v.asIdeal) rfl
    exact ⟨hp, ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk _)⟩⟩
  · intro p _
    exact ((Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) p).preimage
      HeightOneSpectrum.asIdeal_injective.injOn).inter_of_right _
