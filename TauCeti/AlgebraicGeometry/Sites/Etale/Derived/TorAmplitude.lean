/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Tensor
public import TauCeti.AlgebraicGeometry.Sites.Etale.ExtensionByZero
public import TauCeti.CategoryTheory.Sites.Point.TorAmplitude
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf

/-!
# Tor amplitude of complexes of étale sheaves

Let `X` be a scheme and `Λ` a commutative ring. An object `K` of the derived category `D(X, Λ)` of
étale sheaves of `Λ`-modules has Tor amplitude in `[a, b]` when `K ⊗ᴸ F` has cohomology sheaves in
degrees `[a, b]` for every étale sheaf of `Λ`-modules `F` (`DerivedCategory.torAmplitude`), and
finite Tor amplitude when it has Tor amplitude in some interval
(`DerivedCategory.finiteTorAmplitude`). The interval does not depend on the point of `X`.

This file proves the *geometric stalk criterion*: `K` has Tor amplitude in `[a, b]` if and only if
its stalks at the geometric points of `X`, which are objects of `D(Λ)`, do. It is enough to test at
a family of geometric points whose images cover `X`. As the stalk of `f^* K` at `s` is the stalk of
`K` at `s ≫ f`, inverse images along arbitrary morphisms of schemes preserve Tor amplitude, and Tor
amplitude in a given interval can be tested after pulling back along a jointly surjective family of
morphisms. Extension by zero along an étale monomorphism also preserves Tor amplitude.

## Main results

* `AlgebraicGeometry.Scheme.torAmplitude_iff_forall_etaleStalk` and
  `AlgebraicGeometry.Scheme.torAmplitude_iff_forall_etaleStalk_of_iUnion_range_eq_univ`: the
  geometric stalk criterion.
* `AlgebraicGeometry.Scheme.torAmplitude_smallEtalePullback` and
  `AlgebraicGeometry.Scheme.finiteTorAmplitude_smallEtalePullback`: inverse images.
* `AlgebraicGeometry.Scheme.torAmplitude_iff_forall_smallEtalePullback` and
  `AlgebraicGeometry.Scheme.finiteTorAmplitude_iff_forall_smallEtalePullback`: descent of Tor
  amplitude along jointly surjective families of morphisms, finite families in the second case.
* `AlgebraicGeometry.Scheme.torAmplitude_smallEtaleExtensionByZero`: extension by zero.
* `AlgebraicGeometry.Scheme.torAmplitude_constantSheaf_iff`: constant sheaves.
* `AlgebraicGeometry.Scheme.finiteTorAmplitude_eq_bounded`: if every `Λ`-module is flat, for
  instance over a field, the objects of finite Tor amplitude are the bounded ones.

## References

* The Stacks Project, Cohomology on Sites, Tag 08FZ and Tag 0DJJ.
-/

public section

noncomputable section

universe w₁ w₂ w₃ u

open CategoryTheory Limits DerivedCategory TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {Λ : Type u} [CommRing Λ]
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))} {a b : ℤ}

section Stalk

variable [HasDerivedCategory.{w₃} (ModuleCat.{u} Λ)]

omit [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

/-- **The geometric stalk criterion.** An object of `D(X, Λ)` has Tor amplitude in `[a, b]` if and
only if its stalks at all geometric points of `X` have Tor amplitude in `[a, b]`. -/
theorem torAmplitude_iff_forall_etaleStalk :
    torAmplitude _ a b K ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      torAmplitude (ModuleCat.{u} Λ) a b ((etaleStalk Λ s).mapDerivedCategory.obj K) := by
  refine ⟨fun h _ _ _ s ↦
    (pointSmallEtale s).torAmplitude_mapDerivedCategory_sheafFiber_obj h, fun h ↦ ?_⟩
  refine (isConservativeFamilyOfPoints_pointSmallEtale' X).torAmplitude_iff.2 ?_
  rintro _ ⟨_⟩
  exact h _ _

/-- **The geometric stalk criterion for a covering family.** An object of `D(X, Λ)` has Tor
amplitude in `[a, b]` if and only if its stalks at a family of geometric points whose images cover
`X` have Tor amplitude in `[a, b]`. -/
theorem torAmplitude_iff_forall_etaleStalk_of_iUnion_range_eq_univ {ι : Type*} {Ω : ι → Type u}
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)] (s : ∀ i, Spec (.of (Ω i)) ⟶ X)
    (hs : ⋃ i, Set.range (s i) = .univ) :
    torAmplitude _ a b K ↔ ∀ i,
      torAmplitude (ModuleCat.{u} Λ) a b ((etaleStalk Λ (s i)).mapDerivedCategory.obj K) := by
  refine ⟨fun h i ↦ torAmplitude_iff_forall_etaleStalk.1 h _ _, fun h ↦ ?_⟩
  refine (isConservative_pointSmallEtale s hs).torAmplitude_iff.2 ?_
  rintro _ ⟨i⟩
  exact h i

/-- Geometric stalks of finite Tor amplitude complexes have finite Tor amplitude. -/
theorem finiteTorAmplitude_etaleStalk (hK : finiteTorAmplitude _ K) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    finiteTorAmplitude (ModuleCat.{u} Λ) ((etaleStalk Λ s).mapDerivedCategory.obj K) :=
  let ⟨a, b, h⟩ := finiteTorAmplitude_iff.1 hK
  finiteTorAmplitude_iff.2 ⟨a, b, torAmplitude_iff_forall_etaleStalk.1 h _ s⟩

end Stalk

/-- On derived categories, the stalk of `f^* K` at a geometric point `s` is the stalk of `K` at
`s ≫ f`. -/
def Hom.derivedPullbackCompEtaleStalkIso (f : Y ⟶ X) (Λ : Type u) [CommRing Λ]
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
    [HasDerivedCategory.{w₃} (ModuleCat.{u} Λ)] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Y) :
    (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory ⋙
        (etaleStalk Λ s).mapDerivedCategory ≅
      (etaleStalk Λ (s ≫ f)).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (f.smallEtalePullbackCompEtaleStalkIso Λ s)

/-- **Inverse images preserve Tor amplitude**, along arbitrary morphisms of schemes. -/
theorem torAmplitude_smallEtalePullback (f : Y ⟶ X) (hK : torAmplitude _ a b K) :
    torAmplitude _ a b ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj K) := by
  let : HasDerivedCategory (ModuleCat.{u} Λ) := .standard _
  exact torAmplitude_iff_forall_etaleStalk.2 fun _ _ _ s ↦
    (torAmplitude _ a b).prop_of_iso ((f.derivedPullbackCompEtaleStalkIso Λ s).app K).symm
      (torAmplitude_iff_forall_etaleStalk.1 hK _ _)

/-- **Inverse images preserve finite Tor amplitude**, along arbitrary morphisms of schemes. -/
theorem finiteTorAmplitude_smallEtalePullback (f : Y ⟶ X) (hK : finiteTorAmplitude _ K) :
    finiteTorAmplitude _ ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj K) :=
  let ⟨a, b, h⟩ := finiteTorAmplitude_iff.1 hK
  finiteTorAmplitude_iff.2 ⟨a, b, torAmplitude_smallEtalePullback f h⟩

section Cover

omit [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

variable {ι : Type*} {U : ι → Scheme.{u}}
  [∀ i, HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology (U i)) (ModuleCat.{u} Λ))]
  (f : ∀ i, U i ⟶ X)

/-- **Tor amplitude in a given interval is local** for jointly surjective families of morphisms of
schemes. -/
theorem torAmplitude_iff_forall_smallEtalePullback (hf : ⋃ i, Set.range (f i) = .univ) :
    torAmplitude _ a b K ↔ ∀ i, torAmplitude _ a b
      (((f i).smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj K) := by
  refine ⟨fun h i ↦ torAmplitude_smallEtalePullback (f i) h, fun h ↦ ?_⟩
  let : HasDerivedCategory (ModuleCat.{u} Λ) := .standard _
  let s (y : Σ i, U i) : Spec (.of (GeometricPoint.ofPoint y.2).Ω) ⟶ X :=
    (GeometricPoint.ofPoint y.2).hom ≫ f y.1
  have hs : ⋃ y, Set.range (s y) = .univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 (hf ▸ Set.mem_univ x)
    exact Set.mem_iUnion.2 ⟨⟨i, y⟩, default, by
      rw [Hom.comp_apply, GeometricPoint.ofPoint_hom_apply]⟩
  refine (torAmplitude_iff_forall_etaleStalk_of_iUnion_range_eq_univ s hs).2 fun ⟨i, y⟩ ↦ ?_
  exact (torAmplitude _ a b).prop_of_iso
    (((f i).derivedPullbackCompEtaleStalkIso Λ (GeometricPoint.ofPoint y).hom).app K)
    (torAmplitude_iff_forall_etaleStalk.1 (h i) _ _)

/-- **Finite Tor amplitude is local for finite families.** An object of `D(X, Λ)` has finite Tor
amplitude if and only if its inverse images along a finite jointly surjective family of morphisms
do. -/
theorem finiteTorAmplitude_iff_forall_smallEtalePullback [Finite ι]
    (hf : ⋃ i, Set.range (f i) = .univ) :
    finiteTorAmplitude _ K ↔ ∀ i, finiteTorAmplitude _
      (((f i).smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj K) := by
  refine ⟨fun h i ↦ finiteTorAmplitude_smallEtalePullback (f i) h, fun h ↦ ?_⟩
  choose a b h using fun i ↦ finiteTorAmplitude_iff.1 (h i)
  obtain ⟨a', ha⟩ := Set.Finite.bddBelow (Set.finite_range a)
  obtain ⟨b', hb⟩ := Set.Finite.bddAbove (Set.finite_range b)
  exact finiteTorAmplitude_iff.2 ⟨a', b',
    (torAmplitude_iff_forall_smallEtalePullback f hf).2 fun i ↦
      torAmplitude_mono (ha ⟨i, rfl⟩) (hb ⟨i, rfl⟩) _ (h i)⟩

end Cover

/-- **Extension by zero preserves Tor amplitude**, along an étale monomorphism `j : Y ⟶ X`, for
instance an open immersion. -/
theorem torAmplitude_smallEtaleExtensionByZero (j : Y ⟶ X) [Etale j] [Mono j]
    {L : DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))}
    (hL : torAmplitude _ a b L) :
    torAmplitude _ a b
      ((j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategory.obj L) := by
  let : HasDerivedCategory (ModuleCat.{u} Λ) := .standard _
  refine torAmplitude_iff_forall_etaleStalk.2 fun Ω _ _ t ↦ ?_
  let e := (Functor.mapDerivedCategoryCompIso (j.smallEtaleExtensionByZero (ModuleCat.{u} Λ))
    (etaleStalk Λ t)).app L
  by_cases ht : ∃ s : Spec (.of Ω) ⟶ Y, s ≫ j = t
  · obtain ⟨s, rfl⟩ := ht
    exact (torAmplitude _ a b).prop_of_iso (e ≪≫ (NatIso.mapDerivedCategory
      (j.smallEtaleExtensionByZeroCompSheafFiberIso (ModuleCat.{u} Λ) s)).app L).symm
        (torAmplitude_iff_forall_etaleStalk.1 hL _ s)
  · exact torAmplitude_of_isZero (((Functor.isZero_mapDerivedCategory_obj_iff _ L).2 fun n ↦
      j.isZero_sheafFiber_smallEtaleExtensionByZero_obj _ (not_exists.1 ht) _).of_iso e) a b

/-- **Extension by zero preserves finite Tor amplitude**, along an étale monomorphism. -/
theorem finiteTorAmplitude_smallEtaleExtensionByZero (j : Y ⟶ X) [Etale j] [Mono j]
    {L : DerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))}
    (hL : finiteTorAmplitude _ L) :
    finiteTorAmplitude _
      ((j.smallEtaleExtensionByZero (ModuleCat.{u} Λ)).mapDerivedCategory.obj L) :=
  let ⟨a, b, h⟩ := finiteTorAmplitude_iff.1 hL
  finiteTorAmplitude_iff.2 ⟨a, b, torAmplitude_smallEtaleExtensionByZero j h⟩

omit [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]

section Constant

variable [HasDerivedCategory.{w₃} (ModuleCat.{u} Λ)]

/-- The stalk at a geometric point of the constant sheaf `M` placed in degree `n` is the module `M`
placed in degree `n`. -/
def derivedEtaleStalkConstantSheafIso {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (M : ModuleCat.{u} Λ) (n : ℤ) :
    (etaleStalk Λ s).mapDerivedCategory.obj ((singleFunctor _ n).obj
        ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M)) ≅
      (singleFunctor _ n).obj M :=
  ((etaleStalk Λ s).mapDerivedCategorySingleFunctor n).app _ ≪≫
    (singleFunctor _ n).mapIso ((pointSmallEtale s).sheafFiberConstantSheafIso M)

/-- On a nonempty scheme, the constant sheaf on a `Λ`-module `M` has the same Tor amplitude as
`M`. -/
theorem torAmplitude_constantSheaf_iff [Nonempty X] (M : ModuleCat.{u} Λ) (n : ℤ) :
    torAmplitude _ a b ((singleFunctor _ n).obj
        ((constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj M)) ↔
      torAmplitude (ModuleCat.{u} Λ) a b ((singleFunctor _ n).obj M) := by
  refine torAmplitude_iff_forall_etaleStalk.trans ⟨fun h ↦ ?_, fun h _ _ _ s ↦ ?_⟩
  · exact (torAmplitude _ a b).prop_of_iso (derivedEtaleStalkConstantSheafIso
      (GeometricPoint.ofPoint (Classical.arbitrary X)).hom M n) (h _ _)
  · exact (torAmplitude _ a b).prop_of_iso (derivedEtaleStalkConstantSheafIso s M n).symm h

end Constant

section Flat

variable [∀ M : ModuleCat.{u} Λ, Module.Flat Λ M]

omit [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))] in
/-- If every `Λ`-module is flat, for instance if `Λ` is a field, then every étale sheaf of
`Λ`-modules is flat. -/
lemma preservesFiniteLimits_tensorLeft_of_forall_flat
    (F : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) :
    PreservesFiniteLimits (MonoidalCategory.tensorLeft F) :=
  (preservesFiniteLimits_tensorLeft_iff_forall_flat_etaleStalk F).2 fun _ _ _ _ ↦ inferInstance

variable (X Λ) in
/-- If every `Λ`-module is flat, for instance if `Λ` is a field, then the objects of `D(X, Λ)` of
finite Tor amplitude are the bounded ones. -/
theorem finiteTorAmplitude_eq_bounded :
    finiteTorAmplitude (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) = TStructure.t.bounded :=
  have := preservesFiniteLimits_tensorLeft_of_forall_flat (X := X) (Λ := Λ)
  finiteTorAmplitude_eq_bounded_of_forall_flat

end Flat

end AlgebraicGeometry.Scheme
