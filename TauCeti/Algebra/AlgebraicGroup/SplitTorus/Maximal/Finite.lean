/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.Finite

/-!
# Finite homomorphisms on a split maximal torus

Let a homomorphism `G' → G` of affine groups of finite type over a nonzero ring restrict to a
homomorphism `T' → T` of split maximal tori, with the map `u : X(T) → X(T')` of characters. If
`G' → G` is finite, then so is `T' → T`, and its kernel is the diagonalizable group with the finite
character group `X(T') / u(X(T))`.

## Main results

* `TauCeti.SplitMaximalTorus.finiteIndex_range_of_finite`: the image of `u` has finite index.
-/

public section

universe u

namespace TauCeti.SplitMaximalTorus

/-- Let a finite homomorphism `G' → G` restrict to a homomorphism `T' → T` of split maximal tori
with character map `u`. Then the image of `u` has finite index. -/
theorem finiteIndex_range_of_finite {R : Type u} [CommRing R] [Nontrivial R]
    {H H' : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.FiniteType R H'] {r r' : ℕ}
    {T : SplitMaximalTorus R H r} {T' : SplitMaximalTorus R H' r'} {φ : H ⟶ H'}
    {u : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] (ULift.{u} (Fin r') →₀ ℤ)}
    (hφ : T'.coordinateMap.hom.comp φ.hom =
      (MonoidAlgebra.mapDomainBialgHom R u.toAddMonoidHom.toMultiplicative).comp
        T.coordinateMap.hom)
    (hfin : φ.hom.toAlgHom.Finite) : u.range.toAddSubgroup.FiniteIndex := by
  have h := (AlgHom.Finite.of_surjective T'.coordinateMap.hom.toAlgHom T'.surjective).comp hfin
  rw [← BialgHom.comp_toAlgHom, hφ, BialgHom.comp_toAlgHom] at h
  have h1 := AlgHom.Finite.of_comp_finite h
  rw [AlgHom.Finite, AlgHom.toRingHom_eq_coe, MonoidAlgebra.mapDomainBialgHom_toRingHom,
    MonoidAlgebra.mapDomainRingHom_finite_iff_finite_quotient,
    ← Subgroup.finiteIndex_iff_finite_quotient, MonoidHom.coe_toMultiplicative_range,
    AddSubgroup.finiteIndex_toSubgroup_iff] at h1
  rwa [LinearMap.range_toAddSubgroup]

end TauCeti.SplitMaximalTorus
