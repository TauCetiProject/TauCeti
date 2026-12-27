/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Abelian
public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Invariants
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Functor
-- `toComodule` is not exposed. Its body is needed to read an invariant vector of a representation
-- as a vector of the comodule of the representation (`invariantsEquivFixed` below).
import all TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Equivalence

/-!
# The functor of invariants of point representations

Let `H` be a commutative Hopf algebra over a commutative ring `R`, and let `G` be the affine group
it represents. A natural point representation `V` of `G` has invariants `V^G`, the vectors fixed
by every point of `G` with values in every commutative `R`-algebra. An equivariant linear map
sends invariants to invariants, so `V ↦ V^G` is a functor from point representations to
`R`-modules.

Under the dictionary between representations and comodules, this functor is the functor of
invariants of comodules: the two are naturally isomorphic, by a comparison that does not change
the underlying vector. It follows that the functor of invariants is additive and, when `H` is
flat over `R`, left exact.

## Main declarations

* `TauCeti.PointRepresentationCat.invariantsFunctor`: the invariants `V ↦ V^G` as a functor.
* `TauCeti.PointRepresentationCat.invariantsFunctorIso`: its comparison with the invariants of
  comodules, which is the identity on underlying vectors
  (`TauCeti.PointRepresentationCat.coe_invariantsFunctorIso_hom_app_apply` and
  `TauCeti.PointRepresentationCat.coe_invariantsFunctorIso_inv_app_apply`).
* The functor of invariants is additive, and preserves finite limits over a flat coordinate
  algebra.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §2.10.
-/

public section

open CategoryTheory Limits

namespace TauCeti.PointRepresentationCat

universe u v w

variable (R : Type u) [CommRing R] (H : Type v) [CommRing H] [HopfAlgebra R H]

/-- The invariants `V ↦ V^G` of the natural point representations of the affine group `G`
represented by `H`, as a functor to `R`-modules. An equivariant map acts by restriction. -/
-- Exposed so that its value on a representation unfolds to the module of invariants in the
-- statements of downstream files.
@[expose, simps obj]
noncomputable def invariantsFunctor : PointRepresentationCat.{u, v, w} R H ⥤ ModuleCat.{w} R where
  obj V := ModuleCat.of R V.representation.invariants
  map f := ModuleCat.ofHom (f.toLinearMap.restrict fun _ hv ↦
    HopfAlgebra.PointRepresentation.apply_mem_invariants f.toLinearMap f.intertwines hv)
  map_id V := ModuleCat.hom_ext (LinearMap.ext fun v ↦ Subtype.ext
    (LinearMap.congr_fun (toLinearMap_id R H V) v))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun v ↦ Subtype.ext
    (LinearMap.congr_fun (toLinearMap_comp R H f g) v))

/-- On invariant vectors, the functor of invariants acts by the original equivariant map. -/
@[simp]
theorem coe_invariantsFunctor_map_hom_apply {V W : PointRepresentationCat.{u, v, w} R H}
    (f : V ⟶ W) (v : (invariantsFunctor R H).obj V) :
    Subtype.val (((invariantsFunctor R H).map f).hom v) = f v.val :=
  -- `(invariantsFunctor R H).map f` is `ModuleCat.ofHom` of the restriction of `f.toLinearMap` by
  -- definition, and a restriction acts as the original map (`LinearMap.coe_restrict_apply`).
  (rfl)

/-- The invariants of a point representation, as the invariants of its comodule: the two are the
same submodule of the underlying module. -/
-- Private: the target reads the comodule of `V` as a comodule structure on `V`, which elaborates
-- only where `toComodule` unfolds. The public form of the equality is
-- `HopfAlgebra.PointRepresentation.invariants_eq_toSubmodule_fixedSubcomodule`.
private noncomputable def invariantsEquivFixed (V : PointRepresentationCat.{u, v, w} R H) :
    V.representation.invariants ≃ₗ[R]
      Comodule.fixedSubcomodule R H ((toComodule R H).obj V) :=
  LinearEquiv.ofEq _ _
    (HopfAlgebra.PointRepresentation.invariants_eq_toSubmodule_fixedSubcomodule V.representation)

/-- The invariants of a point representation are the invariants of its comodule, naturally in
the representation. The comparison is the identity on underlying vectors. -/
noncomputable def invariantsFunctorIso :
    invariantsFunctor.{u, v, w} R H ≅ toComodule R H ⋙ ComoduleCat.fixedFunctor R H :=
  NatIso.ofComponents (fun V ↦ (invariantsEquivFixed R H V).toModuleIso) fun {V W} f ↦ by
    ext v
    apply Subtype.ext
    -- Both sides are `f v`. The two computation lemmas meet because `invariantsEquivFixed` does
    -- not change the underlying vector (`LinearEquiv.coe_ofEq_apply`) and `(toComodule R H).map f`
    -- has the underlying function of `f`, which holds where `toComodule` unfolds.
    exact (coe_invariantsFunctor_map_hom_apply R H f v).trans
      (ComoduleCat.coe_fixedFunctor_map_hom_apply R H ((toComodule R H).map f)
        (invariantsEquivFixed R H V v)).symm

/-- The comparison of invariants does not change the underlying vector. -/
-- Stated with `HEq`, as `toComodule_map_toLinearMap` is: `toComodule` is not exposed, so the
-- module of the comodule of `V` does not reduce to `V` in a statement.
theorem coe_invariantsFunctorIso_hom_app_apply (V : PointRepresentationCat.{u, v, w} R H)
    (v : V.representation.invariants) :
    HEq (Subtype.val (((invariantsFunctorIso R H).hom.app V).hom v)) v.val :=
  (HEq.rfl)

/-- The inverse comparison of invariants does not change the underlying vector. -/
-- Stated with `HEq`, for the same reason as `coe_invariantsFunctorIso_hom_app_apply`.
theorem coe_invariantsFunctorIso_inv_app_apply (V : PointRepresentationCat.{u, v, w} R H)
    (v : (toComodule R H ⋙ ComoduleCat.fixedFunctor R H).obj V) :
    HEq (Subtype.val (((invariantsFunctorIso R H).inv.app V).hom v)) v.val :=
  (HEq.rfl)

/-- The functor of invariants is additive. -/
instance : (invariantsFunctor.{u, v, w} R H).Additive :=
  Functor.additive_of_iso (invariantsFunctorIso R H).symm

/-- Over a flat coordinate algebra, invariants preserve finite limits: the functor of invariants
is left exact. -/
instance [Module.Flat R H] : PreservesFiniteLimits (invariantsFunctor.{u, v, w} R H) :=
  preservesFiniteLimits_of_natIso (invariantsFunctorIso R H).symm

end TauCeti.PointRepresentationCat
