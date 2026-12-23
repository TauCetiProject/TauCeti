/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Functoriality
import TauCeti.Algebra.AlgebraicGroup.Derived.Smooth
import TauCeti.Algebra.AlgebraicGroup.GeometricallyReduced.FaithfullyFlat
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints

/-!
# Derived subgroups under dominant homomorphisms

A schematically dominant homomorphism of affine group schemes over a field restricts to a
schematically dominant homomorphism of their derived subgroups. In coordinates, an injective
Hopf algebra morphism `f : H ⟶ K` induces an injective morphism `derivedMap f` between the
quotient coordinate algebras. Equivalently, the inverse image of the derived defining ideal
of `K` is the derived defining ideal of `H`.

The ideal equality uses the universal property of the derived subgroup and injectivity of the
tensor square of `f`. It requires neither finite type nor smoothness, and preserves the full
scheme structure. For finite-type groups over any field, the induced morphism is surjective
on points valued in any algebraically closed extension field. Over an algebraically closed
base field, it is also faithfully flat when the target group is reduced. These results let
derived-subgroup constructions pass through quotient homomorphisms.

The construction uses the existing restriction map in
`TauCeti.Algebra.AlgebraicGroup.Derived.Functoriality` and the smoothness theorem in
`TauCeti.Algebra.AlgebraicGroup.Derived.Smooth`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §6d.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory TauCeti TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace BialgHom

universe u v w

section Field

variable {k : Type u} [Field k]
variable {H K : Type*} [CommRing H] [CommRing K] [HopfAlgebra k H] [HopfAlgebra k K]

/-- A schematically dominant homomorphism carries its source derived subgroup densely onto
its target derived subgroup. In coordinates, the inverse image of the derived defining
ideal along an injective Hopf algebra morphism is the derived defining ideal. -/
@[simp]
theorem comap_derivedDefiningIdeal_of_injective (f : H →ₐc[k] K)
    (hf : Function.Injective f) :
    (derivedDefiningIdeal (R := k) K).comap f = derivedDefiningIdeal (R := k) H := by
  apply le_antisymm
  · rw [le_derivedDefiningIdeal_iff, HopfIdeal.comap_toIdeal]
    intro x hx
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact f.commutatorAlgHom_eq_zero_of_map_mem_derivedDefiningIdeal hf hx
  · exact f.derivedDefiningIdeal_le_comap

end Field

end BialgHom

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{v} k}

/-- An injective coordinate morphism induces an injective morphism of derived coordinate
algebras. Thus a schematically dominant group homomorphism remains schematically dominant
on derived subgroups. -/
theorem derivedMap_injective (f : H ⟶ K) (hf : Function.Injective f.hom) :
    Function.Injective (derivedMap f).hom := by
  have h : derivedMap f = quotientMap _ _ f (derivedDefiningIdeal_map_le f.hom) :=
    mkQuotient_hom_ext (by rw [mkQuotient_comp_derivedMap, mkQuotient_comp_quotientMap])
  rw [h]
  exact quotientMap_injective_of_comap_le _ _ f _
    (by rw [← HopfIdeal.comap_toIdeal, f.hom.comap_derivedDefiningIdeal_of_injective hf])

/-- A schematically dominant homomorphism to a group equal to its derived subgroup stays
schematically dominant after restriction to the derived subgroup of the source. -/
theorem comp_mkQuotient_derivedDefiningIdeal_injective
    (hH : derivedDefiningIdeal (R := k) H = ⊥) (f : H ⟶ K) (hf : Function.Injective f.hom) :
    Function.Injective (f ≫ mkQuotient K (derivedDefiningIdeal (R := k) K)).hom := by
  rw [← mkQuotient_comp_derivedMap, _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  refine (derivedMap_injective f hf).comp ((injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_)
  rwa [mkQuotient_eq_zero_iff, hH, HopfIdeal.mem_bot] at hx

/-- A schematically dominant homomorphism between finite-type affine groups over a field is
surjective on the points of their derived subgroups valued in any algebraically closed
extension field. -/
theorem mapPointsFunctor_derivedMap_app_surjective
    [Algebra.FiniteType k H] [Algebra.FiniteType k K] (f : H ⟶ K)
    (hf : Function.Injective f.hom)
    (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L] :
    Function.Surjective ((CommHopfAlgCat.Hom.mapPointsFunctor (derivedMap f)).app (CommAlgCat.of
      k L)) :=
  mapPointsFunctor_app_surjective_of_injective L (derivedMap f) (derivedMap_injective f hf)

/-- **The image of the derived subgroup of a closed subgroup is the derived subgroup of the
image.** Let `f` be the coordinate morphism of a homomorphism `Spec K → Spec H` and let `J` cut
out a closed subgroup `S` of `Spec K`, so that the scheme-theoretic image `f(S)` is cut out by
`J.comap f`. The left side cuts out the scheme-theoretic image of the derived subgroup `D(S)`, and
the right side cuts out `D(f(S))` inside `Spec H`. No injectivity of `f` is needed. -/
theorem comap_comap_mkQuotient_derivedDefiningIdeal (f : H ⟶ K) (J : HopfIdeal k K) :
    ((derivedDefiningIdeal (R := k) (quotient K J)).comap (mkQuotient K J).hom).comap f.hom =
      (derivedDefiningIdeal (R := k) (quotient H (J.comap f.hom))).comap
        (mkQuotient H (J.comap f.hom)).hom := by
  let I := J.comap f.hom
  have hIJ : I.map f.hom ≤ J := HopfIdeal.map_le_iff.mpr fun _ hx ↦ HopfIdeal.mem_comap.mp hx
  -- The restriction `S → f(S)` is schematically dominant.
  let fJ := quotientMap I J f hIJ
  have hfJ : Function.Injective fJ.hom :=
    quotientMap_injective_of_comap_le I J f hIJ (HopfIdeal.comap_toIdeal J f.hom).ge
  ext x
  rw [HopfIdeal.mem_comap, HopfIdeal.mem_comap, HopfIdeal.mem_comap,
    ← fJ.hom.comap_derivedDefiningIdeal_of_injective hfJ, HopfIdeal.mem_comap]
  have key := congrArg (fun φ ↦ φ.hom x) (mkQuotient_comp_quotientMap I J f hIJ)
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at key
  rw [key]

section AlgClosed

variable {H K : _root_.CommHopfAlgCat.{u} k}
variable [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k K] [IsReduced H]

/-- Over an algebraically closed field, a schematically dominant homomorphism between
finite-type affine groups with reduced target restricts to a faithfully flat homomorphism
of derived subgroups. The source group need not be reduced. -/
theorem faithfullyFlat_derivedMap (f : H ⟶ K) (hf : Function.Injective f.hom) :
    (derivedMap f).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  let _ := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_quotient_derivedDefiningIdeal H)
  exact (faithfullyFlat_iff_injective_of_isGeometricallyReduced (derivedMap f)).mpr
    (derivedMap_injective f hf)

end AlgClosed

end TauCeti.CommHopfAlgCat
