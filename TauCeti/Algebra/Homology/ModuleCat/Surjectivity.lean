/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.FlatQuotient
import TauCeti.RingTheory.LocalProperties.Fiber.Surjectivity

/-!
# The homology base change locus for complexes of modules

If the next term is finite projective and the current term is finite, surjectivity of the
homology comparison at a residue field is an open condition. Around a prime where it holds,
the canonical comparison is bijective after every base change through a principal open.
This applies to the bounded finite projective complexes used for cohomology and base change.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.12.11.
-/

public section

open CategoryTheory

namespace HomologicalComplex

universe u

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)
  {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
  [Module.Finite R (K.X j)] [Module.Finite R (K.X k)] [Module.Projective R (K.X k)]

/-- The locus where the comparison for residue-field base change is surjective is open. -/
theorem isOpen_setOf_surjective_homologyBaseChange :
    IsOpen {p : PrimeSpectrum R |
      Function.Surjective (K.homologyBaseChange hi hk p.asIdeal.ResidueField)} := by
  simp only [K.homologyBaseChange_surjective_iff hi hk]
  exact LinearMap.isOpen_setOf_surjective_homologyBaseChange K.hom_d_comp_hom_d

/-- If the comparison is surjective at a prime, some principal open containing that prime
has bijective homology comparison for every base change factoring through it. -/
theorem exists_notMem_bijective_homologyBaseChange (p : PrimeSpectrum R)
    (hp : Function.Surjective (K.homologyBaseChange hi hk p.asIdeal.ResidueField)) :
    ∃ a : R, a ∉ p.asIdeal ∧ ∀ (S : Type u) [CommRing S] [Algebra R S],
      IsUnit (algebraMap R S a) → Function.Bijective (K.homologyBaseChange hi hk S) := by
  obtain ⟨a, ha, h⟩ := LinearMap.exists_notMem_bijective_homologyBaseChange
    K.hom_d_comp_hom_d p ((K.homologyBaseChange_surjective_iff hi hk _).1 hp)
  exact ⟨a, ha, fun S _ _ hs ↦ (K.homologyBaseChange_bijective_iff hi hk S).2 (h S hs)⟩

end HomologicalComplex
