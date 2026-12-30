/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
import TauCeti.RingTheory.KrullDimension.Zero

/-!
# Finite connected affine groups are infinitesimal

Let `H` be a finite commutative Hopf algebra over a field whose prime spectrum is connected. Then
every element of its augmentation ideal is nilpotent. In particular, if `H` is also reduced, then
its augmentation ideal is zero, so the affine group it represents is trivial.

A finite algebra over a field has Krull dimension zero, so its non-units are nilpotent when its
prime spectrum is connected (`RingHom.ker_le_nilradical_of_krullDimLE_zero`). The elements of the
augmentation ideal are non-units.

It follows that the identity component of a finite reduced affine group is trivial.

Neither smoothness nor an algebraically closed or perfect base field is needed. Reducedness is
essential for triviality: the Frobenius kernel `αₚ` is finite and connected but not trivial.

## Main results

* `TauCeti.Bialgebra.isNilpotent_of_counit_eq_zero`: the augmentation ideal of a connected
  bialgebra which is integral over a zero-dimensional ring consists of nilpotent elements.
* `TauCeti.HopfIdeal.augmentation_eq_bot_of_moduleFinite`: a finite connected reduced affine group
  is trivial.
* `TauCeti.HopfAlgebra.identityComponentHopfIdeal_eq_augmentation_of_isReduced`: the identity
  component of a finite reduced affine group is trivial.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.d and 2.a.
-/

public section

universe u v

/-- **A finite connected affine monoid is infinitesimal**: in a commutative bialgebra with connected
prime spectrum which is integral over a ring of Krull dimension at most zero, for instance finite
over a field, every element of the augmentation ideal is nilpotent. -/
theorem TauCeti.Bialgebra.isNilpotent_of_counit_eq_zero {k : Type u} {H : Type v} [CommRing k]
    [Ring.KrullDimLE 0 k] [CommRing H] [Bialgebra k H] [Algebra.IsIntegral k H]
    [ConnectedSpace (PrimeSpectrum H)] {x : H} (hx : Coalgebra.counit (R := k) x = 0) :
    IsNilpotent x := by
  have : Ring.KrullDimLE 0 H :=
    .mk₀ fun I _ ↦ Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := k) I inferInstance
  have : Nontrivial H := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have : Nontrivial k := Module.nontrivial k H
  exact (Bialgebra.counitAlgHom k H).toRingHom.ker_le_nilradical_of_krullDimLE_zero hx

namespace TauCeti

namespace HopfIdeal

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **A finite connected reduced affine group is trivial**: a finite-dimensional reduced
commutative Hopf algebra over a field with connected prime spectrum has zero augmentation
ideal. -/
theorem augmentation_eq_bot_of_moduleFinite [Module.Finite k H] [IsReduced H]
    [ConnectedSpace (PrimeSpectrum H)] : augmentation k H = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ mem_bot.mpr
    (Bialgebra.isNilpotent_of_counit_eq_zero ((mem_augmentation k H).mp hx)).eq_zero

end HopfIdeal

/-- The identity component of a finite reduced affine group over a field is trivial. -/
theorem HopfAlgebra.identityComponentHopfIdeal_eq_augmentation_of_isReduced {k : Type u} [Field k]
    {H : Type v} [CommRing H] [HopfAlgebra k H] [Module.Finite k H] [IsReduced H] :
    HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) = HopfIdeal.augmentation k H := by
  let I := HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)
  have := HopfAlgebra.connectedSpace_quotient_identityComponentHopfIdeal (k := k) (H := H)
  -- A finite reduced algebra is semisimple, so its quotient is semisimple and hence reduced.
  have : IsArtinianRing H := IsArtinianRing.of_finite k H
  have : IsSemisimpleRing H := IsArtinianRing.isSemisimpleRing_of_isReduced H
  have : IsSemisimpleRing (H ⧸ I.toIdeal) :=
    (Ideal.Quotient.mk I.toIdeal).isSemisimpleRing_of_surjective Ideal.Quotient.mk_surjective
  exact (HopfIdeal.augmentation_quotient_eq_bot_iff I).mp
    HopfIdeal.augmentation_eq_bot_of_moduleFinite

end TauCeti
