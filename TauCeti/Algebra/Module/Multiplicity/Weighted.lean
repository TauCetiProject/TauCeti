/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Length
public import TauCeti.Algebra.Module.Injective.Envelope.Multiplicity
import TauCeti.Algebra.Module.LinearMap.FiniteLength
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Weighted Cartan reciprocity and recovery of multiplicities

Reading the length of `Hom_A(P, I)` in two ways gives the weighted Cartan identity.
The weight belongs to the simple covered by the source on the projective side
and to the simple embedded in the target on the injective side.

For an Artin algebra these weights are positive finite integers. Dividing the
Hom length by the weight recovers a Jordan–Hölder multiplicity, even when the
coefficient ring is not a field. In the field case the weights are dimensions
of endomorphism division algebras, as in P. Webb, *A Course in Finite Group
Representation Theory*, §7.4.
-/

public section

namespace TauCeti

universe v

variable (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
  {S P : Type*} [AddCommGroup S] [Module R S] [Module A S] [IsScalarTower R A S]
  [IsSimpleModule A S] [AddCommGroup P] [Module A P] {f : P →ₗ[A] S}
  {I : Type v} [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I]

/-- **Weighted Cartan reciprocity.** The multiplicities of `S` in the envelope of `T`
and of `T` in the cover of `S` agree after weighting each by its own endomorphism length.
Only the two modules being counted need finite length over the algebra. -/
theorem IsProjectiveCover.jordanHolderMultiplicity_mul_length_end_eq
    [Small.{v} A] [IsNoetherian A P] [IsArtinian A P] [IsNoetherian A I] [IsArtinian A I]
    {T : Type*} [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    [IsSimpleModule A T] {e : T →ₗ[A] I} (hf : IsProjectiveCover f) (he : IsInjectiveEnvelope e) :
    jordanHolderMultiplicity A I S * Module.length R (Module.End A S) =
      jordanHolderMultiplicity A P T * Module.length R (Module.End A T) := by
  rw [← hf.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end I,
    he.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end P]

section Recovery

variable {R} [IsArtinianRing R] [Module.Finite R A]

/-- The endomorphism length of a nonzero finite module over an Artin algebra is a positive integer.
In particular, taking the natural part here cannot hide an infinite length. -/
theorem length_end_toNat_pos (R A S : Type*) [CommRing R] [IsArtinianRing R]
    [Ring A] [Algebra R A] [Module.Finite R A] [AddCommGroup S] [Module R S] [Module A S]
    [IsScalarTower R A S] [Module.Finite A S] [Nontrivial S] :
    0 < (Module.length R (Module.End A S)).toNat := by
  exact ENat.toNat_pos Module.length_pos.ne' (Module.length_ne_top_iff.mpr
    (isFiniteLength_linearMap S S (isFiniteLength_of_finite_trans R A S)))

variable (R)

/-- Recover the multiplicity from the Hom length out of a projective cover. -/
theorem IsProjectiveCover.jordanHolderMultiplicity_eq_length_linearMap_div
    (hf : IsProjectiveCover f) (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [IsNoetherian A M] [IsArtinian A M] :
    jordanHolderMultiplicity A M S =
      (Module.length R (P →ₗ[A] M)).toNat / (Module.length R (Module.End A S)).toNat := by
  have := IsSimpleModule.nontrivial A S
  rw [hf.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end M, ENat.toNat_mul,
    ENat.toNat_natCast, Nat.mul_div_cancel _ (length_end_toNat_pos R A S)]

/-- Recover the multiplicity from the Hom length into an injective envelope.
The algebra action on the source suffices. -/
theorem IsInjectiveEnvelope.jordanHolderMultiplicity_eq_length_linearMap_div
    [Small.{v} A] {e : S →ₗ[A] I} (he : IsInjectiveEnvelope e)
    (M : Type*) [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M] :
    jordanHolderMultiplicity A M S =
      (Module.length R (M →ₗ[A] I)).toNat / (Module.length R (Module.End A S)).toNat := by
  have := IsSimpleModule.nontrivial A S
  rw [he.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end M, ENat.toNat_mul,
    ENat.toNat_natCast, Nat.mul_div_cancel _ (length_end_toNat_pos R A S)]

end Recovery

end TauCeti
