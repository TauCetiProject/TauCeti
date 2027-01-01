/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
import TauCeti.Algebra.Bialgebra.Connected

/-!
# Finite connected reduced affine groups are trivial

Let `H` be a finite commutative Hopf algebra over a field whose prime spectrum is connected. Then
every element of its augmentation ideal is nilpotent
(`TauCeti.Bialgebra.isNilpotent_of_counit_eq_zero`). So if `H` is also reduced, then its
augmentation ideal is zero, and the affine group it represents is trivial. The argument does not
need finiteness over a field, and is stated for Hopf algebras which are integral over a ring of
Krull dimension at most zero.

Similarly, the prime spectrum of a finite reduced algebra over a field is discrete, so the identity
component of a finite reduced affine group is trivial.

Neither smoothness nor an algebraically closed or perfect base field is needed. Reducedness is
essential: the Frobenius kernel `αₚ` is finite and connected but not trivial.

## Main results

* `TauCeti.HopfIdeal.augmentation_eq_bot_of_isIntegral`: a connected reduced affine group which is
  integral over a zero-dimensional ring, for instance finite over a field, is trivial.
* `TauCeti.HopfAlgebra.identityComponentHopfIdeal_eq_augmentation_of_isReduced`: the identity
  component of a finite reduced affine group is trivial.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.d and 2.a.
-/

public section

namespace TauCeti

universe u v

/-- **A finite connected reduced affine group is trivial**: a reduced commutative Hopf algebra with
preconnected prime spectrum which is integral over a ring of Krull dimension at most zero, for
instance finite over a field, has zero augmentation ideal. -/
theorem HopfIdeal.augmentation_eq_bot_of_isIntegral {k : Type u} {H : Type v} [CommRing k]
    [Ring.KrullDimLE 0 k] [CommRing H] [HopfAlgebra k H] [Algebra.IsIntegral k H] [IsReduced H]
    [PreconnectedSpace (PrimeSpectrum H)] : augmentation k H = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ mem_bot.mpr
    (Bialgebra.isNilpotent_of_counit_eq_zero ((mem_augmentation k H).mp hx)).eq_zero

/-- The identity component of a finite reduced affine group over a field is trivial. -/
theorem HopfAlgebra.identityComponentHopfIdeal_eq_augmentation_of_isReduced {k : Type u} [Field k]
    {H : Type v} [CommRing H] [HopfAlgebra k H] [Module.Finite k H] [IsReduced H] :
    HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) = HopfIdeal.augmentation k H := by
  have : IsArtinianRing H := IsArtinianRing.of_finite k H
  have h : (identityComponentHopfIdeal (k := k) (H := H)).toIdeal =
      (HopfIdeal.augmentation k H).toIdeal := by
    rw [identityComponentHopfIdeal_toIdeal, HopfIdeal.augmentation_toIdeal]
    exact (PrimeSpectrum.connectedComponentIdeal_eq_asIdeal _).trans (AlgHom.kernelPoint_asIdeal _)
  exact le_antisymm (HopfIdeal.toIdeal_le_toIdeal.mp h.le) (HopfIdeal.toIdeal_le_toIdeal.mp h.ge)

end TauCeti
