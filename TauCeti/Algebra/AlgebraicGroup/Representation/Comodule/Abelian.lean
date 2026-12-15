/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Preadditive.Transfer
public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Equivalence
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
import all TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Equivalence
import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# The abelian category of point representations

Let `H` be a commutative Hopf algebra over a commutative ring `R`, representing an affine group
`G`. The equivariant linear maps between two natural point representations of `G` form an
additive group under pointwise addition, which makes `TauCeti.PointRepresentationCat R H` a
preadditive category and the comodule functor `TauCeti.PointRepresentationCat.toComodule`
additive. When `H` is flat over `R`, in particular over a field, the category is abelian, and
exactness is read off from the underlying linear maps: a sequence of representations is exact
exactly when it is exact as a sequence of `R`-modules.

Both structures are transported along the equivalence with comodules, so that the dictionary
between representations and comodules is an exact equivalence of abelian categories. This is
what lets homological constructions on comodules, such as rational cohomology and its connecting
maps, be stated for representations of the group.

## Main declarations

* `TauCeti.PointRepresentationCat.preadditive`, with `toLinearMap_add`, `toLinearMap_zero`,
  `toLinearMap_neg` and `toLinearMap_sub`: the additive structure on equivariant maps.
* `TauCeti.PointRepresentationCat.abelian`: point representations of a flat affine group form an
  abelian category.
* `CategoryTheory.ShortComplex.pointRepresentationCat_exact_iff_function_exact`,
  `CategoryTheory.ShortComplex.ShortExact.pointRepresentationCat_injective_f`,
  `CategoryTheory.ShortComplex.ShortExact.pointRepresentationCat_surjective_g` and
  `TauCeti.PointRepresentationCat.shortComplex_shortExact`: exactness in terms of the underlying
  linear maps.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §§2.8–2.9.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 4(a).
-/

public section

open CategoryTheory Limits

namespace TauCeti.PointRepresentationCat

universe u v w

variable (R : Type u) [CommRing R]
variable (H : Type v) [CommRing H] [HopfAlgebra R H]

/-- The underlying module of a point representation over a ring is an additive group. -/
instance (V : PointRepresentationCat.{u, v, w} R H) : AddCommGroup V :=
  Module.addCommMonoidToAddCommGroup R

/-- Point representations form a preadditive category: equivariant linear maps are added as
linear maps. The structure is transported along the comodule functor. -/
noncomputable instance preadditive : Preadditive (PointRepresentationCat.{u, v, w} R H) :=
  Preadditive.ofFullyFaithful (toComoduleFullyFaithful R H)

/-- The comodule functor is additive. -/
instance : (toComodule R H : PointRepresentationCat.{u, v, w} R H ⥤ _).Additive :=
  (toComoduleFullyFaithful R H).additive_ofFullyFaithful

variable {R H}

/-- The sum of two morphisms of point representations is the sum of the underlying linear
maps. -/
@[simp]
theorem toLinearMap_add {V W : PointRepresentationCat.{u, v, w} R H} (f g : V ⟶ W) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap :=
  congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_add (f := f) (g := g))

/-- The zero morphism of point representations is the zero linear map. -/
@[simp]
theorem toLinearMap_zero (V W : PointRepresentationCat.{u, v, w} R H) :
    (0 : V ⟶ W).toLinearMap = 0 :=
  congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_zero V W)

/-- The negative of a morphism of point representations is the negative of the underlying linear
map. -/
@[simp]
theorem toLinearMap_neg {V W : PointRepresentationCat.{u, v, w} R H} (f : V ⟶ W) :
    (-f).toLinearMap = -f.toLinearMap :=
  congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_neg (f := f))

/-- The difference of two morphisms of point representations is the difference of the underlying
linear maps. -/
@[simp]
theorem toLinearMap_sub {V W : PointRepresentationCat.{u, v, w} R H} (f g : V ⟶ W) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap :=
  congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_sub (f := f) (g := g))

variable (R H)

/-- Point representations have finite products, as comodules do. -/
instance : HasFiniteProducts (PointRepresentationCat.{u, v, w} R H) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (toComodule R H)⟩

/-- Point representations of an affine group with flat coordinate algebra form an abelian
category, equivalent to the abelian category of comodules. -/
noncomputable instance abelian [Module.Flat R H] :
    Abelian (PointRepresentationCat.{u, v, w} R H) :=
  abelianOfEquivalence (toComodule R H)

end TauCeti.PointRepresentationCat

namespace CategoryTheory.ShortComplex

open TauCeti

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
variable {S : ShortComplex (PointRepresentationCat.{u, v, w} R H)}

variable (S) in
/-- A short complex of point representations of a flat affine group is exact exactly when its
underlying linear maps are exact. -/
theorem pointRepresentationCat_exact_iff_function_exact :
    S.Exact ↔ Function.Exact S.f S.g :=
  (S.exact_map_iff_of_faithful (PointRepresentationCat.toComodule R H)).symm.trans
    (S.map (PointRepresentationCat.toComodule R H)).comoduleCat_exact_iff_function_exact

/-- The first map of a short exact sequence of point representations is injective. -/
theorem ShortExact.pointRepresentationCat_injective_f (hS : S.ShortExact) :
    Function.Injective S.f :=
  (hS.map_of_exact (PointRepresentationCat.toComodule R H)).comoduleCat_injective_f

/-- The second map of a short exact sequence of point representations is surjective. -/
theorem ShortExact.pointRepresentationCat_surjective_g (hS : S.ShortExact) :
    Function.Surjective S.g :=
  (hS.map_of_exact (PointRepresentationCat.toComodule R H)).comoduleCat_surjective_g

end CategoryTheory.ShortComplex

namespace TauCeti.PointRepresentationCat

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]

/-- A short complex of point representations of a flat affine group is short exact when its
underlying linear maps are exact, the first injective and the second surjective. -/
theorem shortComplex_shortExact (S : ShortComplex (PointRepresentationCat.{u, v, w} R H))
    (exac : Function.Exact S.f S.g) (inj : Function.Injective S.f)
    (surj : Function.Surjective S.g) : S.ShortExact :=
  (ShortExact.shortExact_map_iff (toComodule R H)).1
    (ComoduleCat.shortComplex_shortExact (S.map (toComodule R H)) exac inj surj)

end TauCeti.PointRepresentationCat
