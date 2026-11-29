/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.GroupTheory.Torsion

import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.RingTheory.Ideal.NatInt

/-!
# Primary decomposition of torsion abelian groups

A torsion abelian group is the internal direct sum of its primary components indexed by the
natural primes. Each torsion element has a unique expression as a finite sum of elements of
its prime-primary components.

## Main results

* `IsAddTorsion.primaryComponent_isInternal`: a torsion abelian group is the internal direct sum
  of its primary components indexed by the natural primes.

## References

* L. Fuchs, *Abelian Groups* (2015), Chapter 4, Theorem 3.1, pp. 140–141.
-/

public section

namespace TauCeti

open IsDedekindDomain

/-- A torsion abelian group is the internal direct sum of its prime-primary components. -/
theorem _root_.IsAddTorsion.primaryComponent_isInternal {A : Type*} [AddCommGroup A]
    [DecidableEq Nat.Primes] (hA : IsAddTorsion A) :
    DirectSum.IsInternal
      (fun p : Nat.Primes ↦ (AddCommGroup.primaryComponent A p).toIntSubmodule) := by
  classical
  let v (p : Nat.Primes) : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)}, Ideal.isPrime_span_singleton_of_prime
      (Nat.prime_iff_prime_int.mp p.property),
      Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast p.property.ne_zero)⟩
  have hinj : Function.Injective v := by
    intro p q hpq
    apply Subtype.ext
    simpa using Int.associated_iff_natAbs.mp
      (Ideal.span_singleton_eq_span_singleton.mp (congrArg HeightOneSpectrum.asIdeal hpq))
  have hsurj : Function.Surjective v := by
    intro P
    obtain ⟨p, hp, hP⟩ := (Ideal.isPrime_int_iff.mp P.isPrime).resolve_left P.ne_bot
    exact ⟨⟨p, hp⟩, HeightOneSpectrum.ext hP.symm⟩
  have hgen (p : Nat.Primes) : Ideal.span {(p : ℤ)} = (v p).asIdeal := rfl
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · simp only [primaryComponent_toIntSubmodule_eq, hgen]
    exact (Ideal.iSupIndep_primaryComponent ℤ A).comp hinj
  · simp only [primaryComponent_toIntSubmodule_eq, hgen]
    exact (hsurj.iSup_comp (fun P ↦ P.asIdeal.primaryComponent A)).trans
      (Ideal.iSup_primaryComponent_eq_top (isAddTorsion_iff_isTorsion_int.mp hA))


end TauCeti
