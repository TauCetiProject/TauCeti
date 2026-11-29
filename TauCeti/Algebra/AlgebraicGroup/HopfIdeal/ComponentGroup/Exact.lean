/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Exact
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.ComponentGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import TauCeti.Algebra.Exact.Basic
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Exactness of closed-subgroup component-group maps

Over an algebraically closed field `k`, let `f : H ⟶ K` be a morphism of finite-type commutative
Hopf algebras and let `I`, `J` be Hopf ideals with `I.map (toBialgHom f) ≤ J`, so that `f`
restricts to a closed-subgroup homomorphism `quotientMap I J f h : V(J) → V(I)`. Whenever the
underlying ring homomorphism of `quotientMap I J f h` is faithfully flat:

* `TauCeti.HopfIdeal.mulExact_componentGroupMap_of_faithfullyFlat`: the sequence
  `π₀(ker f ∩ V(J)) → π₀(V(J)) → π₀(V(I))` is exact at `π₀(V(J))`, where `ker f ∩ V(J)` is cut
  out by `CommHopfAlgCat.kernelHopfIdeal f.hom ⊔ J`.
* `TauCeti.HopfIdeal.mulExact_componentGroupMap_of_faithfullyFlat_of_le`: when `ker(f) ⊆ V(J)`
  (`J ≤ CommHopfAlgCat.kernelHopfIdeal f.hom`), this specializes to
  `π₀(ker f) → π₀(V(J)) → π₀(V(I))`.
* `TauCeti.HopfIdeal.injective_componentGroupMap_iff_of_faithfullyFlat` and
  `TauCeti.HopfIdeal.injective_componentGroupMap_iff_of_faithfullyFlat_of_le`:
  `π₀(V(J)) → π₀(V(I))` is injective if and only if every rational point of `ker f ∩ V(J)`
  (respectively `ker f`) lies in `V(J)°(k)`.

No smoothness or characteristic hypothesis is required.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§6.7 and 16.3.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

open FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H K : FiniteTypeCommHopfAlgCat.{u, u} k}

private theorem mulExact_componentGroupMap_of_kernelIso (I : HopfIdeal k H) (J : HopfIdeal k K)
    (f : H ⟶ K) (h : I.map (toBialgHom f) ≤ J)
    (hf : (toBialgHom (quotientMap I J f h)).toAlgHom.toRingHom.FaithfullyFlat)
    {L : HopfIdeal k K} (hle : J ≤ L)
    (iso : CommHopfAlgCat.quotient K.obj L ≅
      CommHopfAlgCat.quotient (CommHopfAlgCat.quotient K.obj J)
        (CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.quotientMap I J f.hom h)))
    (hcomp : CommHopfAlgCat.quotientMapOfLe K.obj hle ≫ iso.hom =
      CommHopfAlgCat.mkQuotient (CommHopfAlgCat.quotient K.obj J)
        (CommHopfAlgCat.kernelHopfIdeal (CommHopfAlgCat.quotientMap I J f.hom h))) :
    Function.MulExact (mapComponentGroup (quotientMapOfLe K hle))
      (componentGroupMap I J f h) := by
  revert iso hcomp
  rw [← hom_quotientMap I J f h]
  intro iso hcomp
  have hex : Function.MulExact
      (mapComponentGroup (mkQuotient (quotient K J)
        (CommHopfAlgCat.kernelHopfIdeal (quotientMap I J f h).hom)))
      (componentGroupMap I J f h) := by
    rw [componentGroupMap_eq_mapComponentGroup]
    exact mulExact_mapComponentGroup_kernel (quotientMap I J f h) hf
  let _ := instGroupConnectedComponents
    (quotient (quotient K J) (CommHopfAlgCat.kernelHopfIdeal (quotientMap I J f h).hom))
  exact mulExact_mapComponentGroup_of_comp_iso_hom _ _
    (ObjectProperty.isoMk _ iso) (ObjectProperty.hom_ext _ hcomp)
    (componentGroupMap I J f h) hex

/-- Whenever `quotientMap I J f h` is faithfully flat, the sequence
`π₀(ker f ∩ V(J)) → π₀(V(J)) → π₀(V(I))` is exact at `π₀(V(J))`, where `ker f ∩ V(J)` is cut
out by `CommHopfAlgCat.kernelHopfIdeal f.hom ⊔ J`. -/
theorem mulExact_componentGroupMap_of_faithfullyFlat (I : HopfIdeal k H) (J : HopfIdeal k K)
    (f : H ⟶ K) (h : I.map (toBialgHom f) ≤ J)
    (hf : (toBialgHom (quotientMap I J f h)).toAlgHom.toRingHom.FaithfullyFlat) :
    Function.MulExact
      (mapComponentGroup (quotientMapOfLe K
        (le_sup_right : J ≤ CommHopfAlgCat.kernelHopfIdeal f.hom ⊔ J)))
      (componentGroupMap I J f h) :=
  mulExact_componentGroupMap_of_kernelIso I J f h hf le_sup_right
    (CommHopfAlgCat.kernelQuotientMapIso I J f.hom h)
    (CommHopfAlgCat.quotientMapOfLe_comp_kernelQuotientMapIso_hom I J f.hom h)

/-- Whenever `quotientMap I J f h` is faithfully flat and `ker(f) ⊆ V(J)`
(`J ≤ CommHopfAlgCat.kernelHopfIdeal f.hom`), the sequence `π₀(ker f) → π₀(V(J)) → π₀(V(I))` is
exact at `π₀(V(J))`. -/
theorem mulExact_componentGroupMap_of_faithfullyFlat_of_le (I : HopfIdeal k H)
    (J : HopfIdeal k K) (f : H ⟶ K) (h : I.map (toBialgHom f) ≤ J)
    (hf : (toBialgHom (quotientMap I J f h)).toAlgHom.toRingHom.FaithfullyFlat)
    (hle : J ≤ CommHopfAlgCat.kernelHopfIdeal f.hom) :
    Function.MulExact
      (mapComponentGroup (quotientMapOfLe K hle))
      (componentGroupMap I J f h) :=
  mulExact_componentGroupMap_of_kernelIso I J f h hf hle
    (CommHopfAlgCat.kernelQuotientMapIsoOfLe I J f.hom h hle)
    (CommHopfAlgCat.quotientMapOfLe_comp_kernelQuotientMapIsoOfLe_hom I J f.hom h hle)

/-- Whenever `quotientMap I J f h` is faithfully flat, `π₀(V(J)) → π₀(V(I))` is injective if and
only if every rational point of `ker f ∩ V(J)` lies in `V(J)°(k)`. -/
theorem injective_componentGroupMap_iff_of_faithfullyFlat (I : HopfIdeal k H) (J : HopfIdeal k K)
    (f : H ⟶ K) (h : I.map (toBialgHom f) ≤ J)
    (hf : (toBialgHom (quotientMap I J f h)).toAlgHom.toRingHom.FaithfullyFlat) :
    Function.Injective (componentGroupMap I J f h) ↔
      CommHopfAlgCat.quotientPointsSubgroup K.obj (CommHopfAlgCat.kernelHopfIdeal f.hom ⊔ J)
          (CommAlgCat.of k k) ≤
        CommHopfAlgCat.quotientPointsSubgroup K.obj J.identityComponent (CommAlgCat.of k k) := by
  have hex := mulExact_componentGroupMap_of_faithfullyFlat I J f h hf
  rw [← MonoidHom.ker_eq_bot_iff, hex.monoidHom_ker_eq,
    ← MonoidHom.range_comp_of_surjective _ _
      (CommHopfAlgCat.kernelHopfIdeal f.hom ⊔ J).rationalComponentMap_surjective,
    MonoidHom.range_eq_bot_iff, MonoidHom.ext_iff]
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply, IsConcreteLE.le_iff]
  exact (forall_congr' fun g ↦ by
    rw [mapComponentGroup_quotientMapOfLe_rationalComponentMap,
      J.rationalComponentMap_eq_one_iff]).trans Subtype.forall

/-- Whenever `quotientMap I J f h` is faithfully flat and `ker(f) ⊆ V(J)`, `π₀(V(J)) → π₀(V(I))`
is injective if and only if every rational point of `ker f` lies in `V(J)°(k)`. -/
theorem injective_componentGroupMap_iff_of_faithfullyFlat_of_le (I : HopfIdeal k H)
    (J : HopfIdeal k K) (f : H ⟶ K) (h : I.map (toBialgHom f) ≤ J)
    (hf : (toBialgHom (quotientMap I J f h)).toAlgHom.toRingHom.FaithfullyFlat)
    (hle : J ≤ CommHopfAlgCat.kernelHopfIdeal f.hom) :
    Function.Injective (componentGroupMap I J f h) ↔
      CommHopfAlgCat.quotientPointsSubgroup K.obj (CommHopfAlgCat.kernelHopfIdeal f.hom)
          (CommAlgCat.of k k) ≤
        CommHopfAlgCat.quotientPointsSubgroup K.obj J.identityComponent (CommAlgCat.of k k) := by
  rw [injective_componentGroupMap_iff_of_faithfullyFlat I J f h hf, sup_eq_left.mpr hle]

end TauCeti.HopfIdeal
