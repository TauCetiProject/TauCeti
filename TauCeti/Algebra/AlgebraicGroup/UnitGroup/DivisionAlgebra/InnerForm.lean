/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.DivisionAlgebra.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.InnerForm
import TauCeti.Algebra.Quaternion.Basic
import TauCeti.Algebra.Quaternion.CentralSimple

/-!
# Unit groups of quaternion division algebras are inner forms that are not quasi-split

Let `D` be a quaternion division algebra over a field `k`. Its unit group is an inner form of `GL₂`,
by `TauCeti.UnitGroup.exists_isGalois_iso_generalLinear_two_quaternion`. In characteristic zero it
is not quasi-split, by `TauCeti.UnitGroup.not_isBorel_quaternion`. This is the standard example of
an inner form of a split group that is not quasi-split.

## Main declarations

* `TauCeti.UnitGroup.exists_isGalois_iso_generalLinear_two_and_not_isBorel_quaternion`: the unit
  group of a quaternion division algebra is an inner form of `GL₂` that is not quasi-split.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §§2.3–2.4.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §1.
-/

public section

noncomputable section

open CategoryTheory
open TauCeti.CommHopfAlgCat TauCeti.GaloisPoints
open scoped Quaternion

namespace TauCeti.UnitGroup

universe u

variable {k : Type u} [Field k]

/-- **The unit group of a quaternion division algebra is an inner form of `GL₂` that is not
quasi-split**, over a field of characteristic zero. There are a finite Galois extension `L` of `k`
and an isomorphism `ψ` over `L` from `GL₂` to the unit group such that for every `σ ∈ Gal(L/k)`
there is `g ∈ GL₂(L)` with `σ(ψ) = ψ ∘ Ad(g)`, but the unit group has no Borel subgroup over `k`. -/
theorem exists_isGalois_iso_generalLinear_two_and_not_isBorel_quaternion [CharZero k] {a b c : k}
    [IsDomain ℍ[k,a,b,c]] :
    (∃ L : IntermediateField k (SeparableClosure k), FiniteDimensional k L ∧ IsGalois k L ∧
      ∃ ψ : baseChange (K := L) (coordinateHopfAlgebra k ℍ[k,a,b,c]) ≅
          baseChange (K := L) (GeneralLinear.coordinateHopfAlgebra k 2),
        ∀ σ : L ≃ₐ[k] L, ∃ g : GaloisPoints k (GeneralLinear.coordinateHopfAlgebra k 2) L,
          ψ.hom.hom.scalarConj σ = (ψ.hom ≫ (conjIso g).hom).hom) ∧
    ∀ I : HopfIdeal k (coordinateHopfAlgebra k ℍ[k,a,b,c]),
      ¬ I.IsBorel k (coordinateHopfAlgebra k ℍ[k,a,b,c]) := by
  have : Algebra.IsCentral k ℍ[k,a,b,c] :=
    TauCeti.QuaternionAlgebra.isCentral_of_j_sq_ne_zero_or_discr_ne_zero
      (.inl (TauCeti.QuaternionAlgebra.j_sq_ne_zero_of_isDomain a b c))
  have : IsSimpleRing ℍ[k,a,b,c] :=
    let := divisionRingOfFiniteDimensional k ℍ[k,a,b,c]
    inferInstance
  exact ⟨exists_isGalois_iso_generalLinear_two_quaternion, not_isBorel_quaternion⟩

end TauCeti.UnitGroup
