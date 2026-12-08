/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PuncturedSpectrum
public import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Semilocal
import TauCeti.RingTheory.Jacobson.Integral

/-!
# Base change of semilocal punctured spectra

Over a semilocal ring, the complement of the closed points pulls back along a finite
algebra to the complement of its closed points. This identifies the open subschemes
used in descent along finite covers. The equality of opens follows from a more general
radical criterion and holds along any integral algebra over a semilocal ring.

## References

* K. Česnavičius, *Purity for the Brauer group*, §1.5 and Corollary 2.4.
-/

public section

open AlgebraicGeometry

namespace TauCeti

universe u

/-- For a local ring, the complement of the Jacobson zero locus is the complement of
the unique closed point. -/
@[simp]
theorem jacobsonOpen_eq_puncturedSpectrum (R : Type u) [CommRing R] [IsLocalRing R] :
    jacobsonOpen R = IsLocalRing.puncturedSpectrum R := by
  apply SetLike.ext'
  calc
    _ = (PrimeSpectrum.zeroLocus (Ring.jacobson R : Set R))ᶜ := coe_jacobsonOpen R
    _ = {_root_.IsLocalRing.closedPoint R}ᶜ := by
      rw [_root_.IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact congrArg Set.compl
        (PrimeSpectrum.zeroLocus_eq_singleton (_root_.IsLocalRing.maximalIdeal R))
    _ = _ := (IsLocalRing.coe_puncturedSpectrum R).symm

/-- If the extension of the source Jacobson radical has radical equal to the target
Jacobson radical, the target puncture is the inverse image of the source puncture. -/
theorem _root_.RingHom.preimage_jacobsonOpen_of_radical_map_eq {R S : Type u}
    [CommRing R] [CommRing S] (f : R →+* S)
    (h : ((Ring.jacobson R).map f).radical = Ring.jacobson S) :
    Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ jacobsonOpen R = jacobsonOpen S := by
  have hmem (x : PrimeSpectrum S) :
      PrimeSpectrum.comap f x ∈ jacobsonOpen R ↔ x ∈ jacobsonOpen S := by
    simp only [PrimeSpectrum.mem_jacobsonOpen_iff, PrimeSpectrum.comap_asIdeal]
    rw [← Ideal.map_le_iff_le_comap, ← x.isPrime.radical_le_iff, h]
  exact SetLike.ext fun x ↦ (Scheme.Hom.mem_preimage (f := Spec.map (CommRingCat.ofHom f))).trans
    ((Spec.map_apply (CommRingCat.ofHom f) x).symm ▸ hmem x)

/-- The puncture of a semilocal ring pulls back along an integral algebra to the
complement of the algebra's Jacobson zero locus. -/
@[simp]
theorem preimage_jacobsonOpen_of_isIntegral (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [IsSemilocalRing R] [Algebra.IsIntegral R S] :
    Spec.map (CommRingCat.ofHom (algebraMap R S)) ⁻¹ᵁ jacobsonOpen R = jacobsonOpen S :=
  (algebraMap R S).preimage_jacobsonOpen_of_radical_map_eq
    (radical_map_jacobson_of_isIntegral R S)

end TauCeti
