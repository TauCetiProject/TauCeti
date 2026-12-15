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
-- `toComodule` is not exposed. Its body is needed to read a morphism of the comodules of two
-- representations as a map of their underlying modules (`toLinearMap_toComodule_map` and
-- `coe_toComodule_map` below).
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

* `TauCeti.PointRepresentationCat.preadditive`: the additive structure on equivariant maps. Sums,
  negatives, differences, integer multiples and finite sums of morphisms are computed on the
  underlying linear maps (`toLinearMap_add`, `toLinearMap_zero`, `toLinearMap_neg`,
  `toLinearMap_sub`, `toLinearMap_nsmul`, `toLinearMap_zsmul`, `toLinearMap_sum`) and pointwise
  (`add_apply`, `zero_apply`, `neg_apply`, `sub_apply`, `nsmul_apply`, `zsmul_apply`,
  `sum_apply`).
* `TauCeti.PointRepresentationCat.surjective_of_epi` and
  `TauCeti.PointRepresentationCat.injective_of_mono`: epimorphisms are surjective, and over a flat
  coordinate algebra monomorphisms are injective.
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

/-- Point representations form a preadditive category: equivariant linear maps are added as
linear maps. The structure is transported along the comodule functor. -/
noncomputable instance preadditive : Preadditive (PointRepresentationCat.{u, v, w} R H) :=
  Preadditive.ofFullyFaithful (toComoduleFullyFaithful R H)

/-- The comodule functor is additive. -/
instance : (toComodule R H : PointRepresentationCat.{u, v, w} R H ⥤ _).Additive :=
  (toComoduleFullyFaithful R H).additive_ofFullyFaithful

variable {R H}

/-- The comodule functor does not change the underlying linear map of a morphism. -/
-- Private: the two sides have the same type only where `toComodule` unfolds, which is what the
-- `import all` of the equivalence file provides. The public form is the heterogeneous
-- `toComodule_map_toLinearMap`.
private theorem toLinearMap_toComodule_map {V W : PointRepresentationCat.{u, v, w} R H}
    (f : V ⟶ W) : ((toComodule R H).map f).toLinearMap = f.toLinearMap :=
  rfl

/-- The comodule functor does not change the underlying function of a morphism. -/
-- Private, for the same reason as `toLinearMap_toComodule_map`.
private theorem coe_toComodule_map {V W : PointRepresentationCat.{u, v, w} R H} (f : V ⟶ W) :
    ⇑((toComodule R H).map f) = ⇑f :=
  rfl

/-- The sum of two morphisms of point representations is the sum of the underlying linear
maps. -/
@[simp]
theorem toLinearMap_add {V W : PointRepresentationCat.{u, v, w} R H} (f g : V ⟶ W) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap :=
  (toLinearMap_toComodule_map (f + g)).symm.trans <|
    (congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_add (f := f) (g := g))).trans <|
      (ComoduleCat.toLinearMap_add R H _ _).trans <|
        congrArg₂ (· + ·) (toLinearMap_toComodule_map f) (toLinearMap_toComodule_map g)

/-- The zero morphism of point representations is the zero linear map. -/
@[simp]
theorem toLinearMap_zero (V W : PointRepresentationCat.{u, v, w} R H) :
    (0 : V ⟶ W).toLinearMap = 0 :=
  (toLinearMap_toComodule_map (0 : V ⟶ W)).symm.trans <|
    (congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_zero V W)).trans
      (ComoduleCat.toLinearMap_zero R H _ _)

/-- The negative of a morphism of point representations is the negative of the underlying linear
map. -/
@[simp]
theorem toLinearMap_neg {V W : PointRepresentationCat.{u, v, w} R H} (f : V ⟶ W) :
    (-f).toLinearMap = -f.toLinearMap :=
  (toLinearMap_toComodule_map (-f)).symm.trans <|
    (congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_neg (f := f))).trans <|
      (ComoduleCat.toLinearMap_neg R H _).trans <| congrArg (-·) (toLinearMap_toComodule_map f)

/-- The difference of two morphisms of point representations is the difference of the underlying
linear maps. -/
@[simp]
theorem toLinearMap_sub {V W : PointRepresentationCat.{u, v, w} R H} (f g : V ⟶ W) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap :=
  (toLinearMap_toComodule_map (f - g)).symm.trans <|
    (congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_sub (f := f) (g := g))).trans <|
      (ComoduleCat.toLinearMap_sub R H _ _).trans <|
        congrArg₂ (· - ·) (toLinearMap_toComodule_map f) (toLinearMap_toComodule_map g)

/-- A natural-number multiple of a morphism of point representations is the multiple of the
underlying linear map. -/
@[simp]
theorem toLinearMap_nsmul {V W : PointRepresentationCat.{u, v, w} R H} (n : ℕ) (f : V ⟶ W) :
    (n • f).toLinearMap = n • f.toLinearMap :=
  (toLinearMap_toComodule_map (n • f)).symm.trans <|
    (congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_nsmul (f := f) (n := n))).trans <|
      (ComoduleCat.toLinearMap_nsmul R H n _).trans <|
        congrArg (n • ·) (toLinearMap_toComodule_map f)

/-- An integer multiple of a morphism of point representations is the multiple of the underlying
linear map. -/
@[simp]
theorem toLinearMap_zsmul {V W : PointRepresentationCat.{u, v, w} R H} (z : ℤ) (f : V ⟶ W) :
    (z • f).toLinearMap = z • f.toLinearMap :=
  (toLinearMap_toComodule_map (z • f)).symm.trans <|
    (congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_zsmul (f := f) (r := z))).trans <|
      (ComoduleCat.toLinearMap_zsmul R H z _).trans <|
        congrArg (z • ·) (toLinearMap_toComodule_map f)

/-- A finite sum of morphisms of point representations is the sum of the underlying linear
maps. -/
@[simp]
theorem toLinearMap_sum {ι : Type*} {V W : PointRepresentationCat.{u, v, w} R H} (s : Finset ι)
    (f : ι → (V ⟶ W)) : (∑ i ∈ s, f i).toLinearMap = ∑ i ∈ s, (f i).toLinearMap :=
  (toLinearMap_toComodule_map (∑ i ∈ s, f i)).symm.trans <|
    (congrArg Comodule.Hom.toLinearMap ((toComodule R H).map_sum f s)).trans <|
      (ComoduleCat.toLinearMap_sum R H s _).trans <|
        Finset.sum_congr rfl fun i _ ↦ toLinearMap_toComodule_map (f i)

/-- The zero morphism of point representations is the zero function. -/
@[simp]
theorem zero_apply {V W : PointRepresentationCat.{u, v, w} R H} (v : V) : (0 : V ⟶ W) v = 0 :=
  (LinearMap.congr_fun (toLinearMap_zero V W) v).trans (LinearMap.zero_apply v)

/-- Morphisms of point representations are added pointwise. -/
@[simp]
theorem add_apply {V W : PointRepresentationCat.{u, v, w} R H} (f g : V ⟶ W) (v : V) :
    (f + g) v = f v + g v :=
  (LinearMap.congr_fun (toLinearMap_add f g) v).trans (LinearMap.add_apply _ _ v)

/-- Morphisms of point representations are negated pointwise. -/
@[simp]
theorem neg_apply {V W : PointRepresentationCat.{u, v, w} R H} (f : V ⟶ W) (v : V) :
    (-f) v = -f v :=
  (LinearMap.congr_fun (toLinearMap_neg f) v).trans (LinearMap.neg_apply _ v)

/-- Morphisms of point representations are subtracted pointwise. -/
@[simp]
theorem sub_apply {V W : PointRepresentationCat.{u, v, w} R H} (f g : V ⟶ W) (v : V) :
    (f - g) v = f v - g v :=
  (LinearMap.congr_fun (toLinearMap_sub f g) v).trans (LinearMap.sub_apply _ _ v)

/-- Natural-number multiples of morphisms of point representations are taken pointwise. -/
@[simp]
theorem nsmul_apply {V W : PointRepresentationCat.{u, v, w} R H} (n : ℕ) (f : V ⟶ W) (v : V) :
    (n • f) v = n • f v :=
  (LinearMap.congr_fun (toLinearMap_nsmul n f) v).trans (LinearMap.smul_apply n _ v)

/-- Integer multiples of morphisms of point representations are taken pointwise. -/
@[simp]
theorem zsmul_apply {V W : PointRepresentationCat.{u, v, w} R H} (z : ℤ) (f : V ⟶ W) (v : V) :
    (z • f) v = z • f v :=
  (LinearMap.congr_fun (toLinearMap_zsmul z f) v).trans (LinearMap.smul_apply z _ v)

/-- Finite sums of morphisms of point representations are taken pointwise. -/
@[simp]
theorem sum_apply {ι : Type*} {V W : PointRepresentationCat.{u, v, w} R H} (s : Finset ι)
    (f : ι → (V ⟶ W)) (v : V) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v :=
  (LinearMap.congr_fun (toLinearMap_sum s f) v).trans (LinearMap.sum_apply s _ v)

/-- An epimorphism of point representations is surjective. -/
theorem surjective_of_epi {V W : PointRepresentationCat.{u, v, w} R H} (f : V ⟶ W) [Epi f] :
    Function.Surjective f :=
  -- The comodule functor is an equivalence and forgetting the coaction preserves finite colimits,
  -- so the underlying linear map of `(toComodule R H).map f` is an epimorphism of modules. Its
  -- underlying function is that of `f` (`coe_toComodule_map`).
  (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((forget₂ (ComoduleCat.{u, v, w} R H) (ModuleCat.{w} R)).map
      ((toComodule R H).map f)))

/-- A monomorphism of point representations of a flat affine group is injective. -/
theorem injective_of_mono [Module.Flat R H] {V W : PointRepresentationCat.{u, v, w} R H}
    (f : V ⟶ W) [Mono f] : Function.Injective f :=
  -- As in `surjective_of_epi`: over a flat coordinate algebra forgetting the coaction preserves
  -- finite limits, and `(toComodule R H).map f` has the underlying function of `f`
  -- (`coe_toComodule_map`).
  (ModuleCat.mono_iff_injective _).1
    (inferInstance : Mono ((forget₂ (ComoduleCat.{u, v, w} R H) (ModuleCat.{w} R)).map
      ((toComodule R H).map f)))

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

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]
variable {S : ShortComplex (PointRepresentationCat.{u, v, w} R H)}

variable (S) in
/-- A short complex of point representations of a flat affine group is exact exactly when its
underlying linear maps are exact. -/
theorem pointRepresentationCat_exact_iff_function_exact [Module.Flat R H] :
    S.Exact ↔ Function.Exact S.f S.g :=
  -- The maps of `S.map (toComodule R H)` have the underlying functions of `S.f` and `S.g`
  -- (`PointRepresentationCat.coe_toComodule_map`), so the comodule criterion is the stated one.
  (S.exact_map_iff_of_faithful (PointRepresentationCat.toComodule R H)).symm.trans
    (S.map (PointRepresentationCat.toComodule R H)).comoduleCat_exact_iff_function_exact

/-- The first map of a short exact sequence of point representations of a flat affine group is
injective. -/
theorem ShortExact.pointRepresentationCat_injective_f [Module.Flat R H] (hS : S.ShortExact) :
    Function.Injective S.f :=
  have := hS.mono_f
  PointRepresentationCat.injective_of_mono S.f

/-- The second map of a short exact sequence of point representations is surjective. -/
theorem ShortExact.pointRepresentationCat_surjective_g (hS : S.ShortExact) :
    Function.Surjective S.g :=
  have := hS.epi_g
  PointRepresentationCat.surjective_of_epi S.g

end CategoryTheory.ShortComplex

namespace TauCeti.PointRepresentationCat

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]

/-- A short complex of point representations of a flat affine group is short exact when its
underlying linear maps are exact, the first injective and the second surjective. -/
theorem shortComplex_shortExact (S : ShortComplex (PointRepresentationCat.{u, v, w} R H))
    (exac : Function.Exact S.f S.g) (inj : Function.Injective S.f)
    (surj : Function.Surjective S.g) : S.ShortExact :=
  -- The maps of `S.map (toComodule R H)` have the underlying functions of `S.f` and `S.g`
  -- (`coe_toComodule_map`), so the hypotheses are those of the comodule criterion.
  (ShortExact.shortExact_map_iff (toComodule R H)).1
    (ComoduleCat.shortComplex_shortExact (S.map (toComodule R H)) exac inj surj)

end TauCeti.PointRepresentationCat
