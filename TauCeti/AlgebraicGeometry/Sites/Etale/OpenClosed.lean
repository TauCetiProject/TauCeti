/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.Sites.Etale.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Sites.Etale.ExtensionByZero
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.BaseChange
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Conservative
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Sheaves
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Thickening
import TauCeti.CategoryTheory.Adjunction.IsZero

/-!
# The open-closed exact sequence on the small étale site

Let `j : U ⟶ X` be an open immersion and `i : Z ⟶ X` a closed immersion onto the complement of `U`.
For an étale sheaf `F` on `X`, the counit of `j_! ⊣ j^*` and the unit of `i^* ⊣ i_*` form a short
exact sequence

  `0 ⟶ j_! j^* F ⟶ F ⟶ i_* i^* F ⟶ 0`,

natural in `F`. Exactness is checked after applying `j^*` and `i^*`, which jointly reflect
isomorphisms: there the sequence becomes `j^* F ≅ j^* F ⟶ 0` and `0 ⟶ i^* F ≅ i^* F`, because
`j^* i_* = 0` and `i^* j_! = 0`.

Likewise, `F` is supported on `Z` if and only if `j^* F = 0`. For this, `j` can be any étale
morphism onto the complement of `Z`, and the category of coefficients need not be abelian.

For the exact sequence, the coefficients are a concrete Grothendieck abelian category `A` whose
forgetful functor preserves limits and filtered colimits, reflects isomorphisms and sends étale
sheaves to étale sheaves, for instance modules over a ring in `Type u`. There is no finiteness
condition on the schemes. The short complex itself, the vanishing of `j^* F` for `F` supported on
`Z`, and the cases where `Z` or `U` is empty only need coefficients in a category with zero
morphisms in which the functors involved exist.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.openClosedShortComplex`,
  `AlgebraicGeometry.Scheme.Hom.openClosedShortComplexFunctor`: the short complex
  `j_! j^* F ⟶ F ⟶ i_* i^* F`, and the functor which it defines.
* `AlgebraicGeometry.Scheme.Hom.shortExact_openClosedShortComplex`: it is short exact.
* `CategoryTheory.Sheaf.IsSupportedOn.isZero_smallEtalePullback`,
  `CategoryTheory.Sheaf.isSupportedOn_iff_isZero_smallEtalePullback`: `j^* F = 0` if `F` is
  supported on `Z`, and conversely if `Z` is the complement of `U`.
* `AlgebraicGeometry.Scheme.Hom.not_isSupportedOn_constantSheaf`: a nonzero constant sheaf is not
  supported on `Z` if `U` is nonempty.
* `AlgebraicGeometry.Scheme.Hom.shortExact_map_smallEtalePushforward_of_isClosedImmersion`: direct
  image along a closed immersion is exact.
* `AlgebraicGeometry.Scheme.Hom.preservesFiniteColimits_smallEtalePushforward_of_isClosedImmersion`:
  the same result, as an instance.

## References

* The Stacks Project, Section 59.70, Extension by zero (tag 03S2), Lemma 59.70.8 (tag 095L).
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Hom

section ShortComplex

variable {U X Z : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X) [Etale j]
  (hij : Disjoint (Set.range i) (Set.range j)) {A : Type*} [Category* A] [HasZeroMorphisms A]
  [(i.smallEtalePushforward A).IsRightAdjoint]

include hij in
/-- If the images of `i` and of the étale morphism `j` are disjoint, then `j^* F = 0` for every
sheaf `F` supported on `Z`. -/
theorem _root_.CategoryTheory.Sheaf.IsSupportedOn.isZero_smallEtalePullback
    {F : Sheaf (smallEtaleTopology X) A} (hF : F.IsSupportedOn i) :
    IsZero ((j.smallEtalePullback A).obj F) :=
  have : IsIso ((i.smallEtaleAdjunction A).unit.app F) :=
    (Sheaf.isSupportedOn_iff i F).1 hF
  (j.isZero_smallEtalePullback_smallEtalePushforward_obj i hij _).of_iso
    ((j.smallEtalePullback A).mapIso (asIso ((i.smallEtaleAdjunction A).unit.app F)))

include hij in
/-- If `U` is nonempty and the images of `i` and of the étale morphism `j : U ⟶ X` are disjoint,
then the constant sheaf on a nonzero object `M` is not supported on `Z`. -/
theorem not_isSupportedOn_constantSheaf [Nonempty U]
    [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
    [HasWeakSheafify (smallEtaleTopology X) A] [HasWeakSheafify (smallEtaleTopology U) A]
    {M : A} (hM : ¬ IsZero M) :
    ¬ ((constantSheaf (smallEtaleTopology X) A).obj M).IsSupportedOn i := fun h ↦
  let s := TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.ofPoint (Classical.arbitrary U)
  hM (((pointSmallEtale s.hom).sheafFiber.map_isZero
    ((h.isZero_smallEtalePullback j i hij).of_iso
      (j.smallEtalePullbackConstantSheafIso A M).symm)).of_iso
        ((pointSmallEtale s.hom).sheafFiberConstantSheafIso M).symm)

variable [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
  (smallEtaleTopology X)).IsRightAdjoint]

include hij in
/-- The composite `j_! j^* F ⟶ F ⟶ i_* i^* F` of the counit and the unit is zero if the images of
`i` and `j` are disjoint. -/
@[reassoc]
theorem smallEtaleExtensionByZeroAdjunction_counit_app_comp_smallEtaleAdjunction_unit_app
    (F : Sheaf (smallEtaleTopology X) A) :
    (j.smallEtaleExtensionByZeroAdjunction A).counit.app F ≫
      (i.smallEtaleAdjunction A).unit.app F = 0 :=
  (j.smallEtaleExtensionByZeroAdjunction A).eq_zero_of_isZero_right_obj
    (j.isZero_smallEtalePullback_smallEtalePushforward_obj i hij _) _

/-- **The open-closed short complex** `j_! j^* F ⟶ F ⟶ i_* i^* F` of an étale sheaf `F` on `X`, for
morphisms `j` and `i` with disjoint images and `j` étale. The maps are the counit of `j_! ⊣ j^*` and
the unit of `i^* ⊣ i_*`. -/
@[expose, simps]
noncomputable def openClosedShortComplex (F : Sheaf (smallEtaleTopology X) A) :
    ShortComplex (Sheaf (smallEtaleTopology X) A) where
  X₁ := (j.smallEtaleExtensionByZero A).obj ((j.smallEtalePullback A).obj F)
  X₂ := F
  X₃ := (i.smallEtalePushforward A).obj ((i.smallEtalePullback A).obj F)
  f := (j.smallEtaleExtensionByZeroAdjunction A).counit.app F
  g := (i.smallEtaleAdjunction A).unit.app F
  zero :=
    j.smallEtaleExtensionByZeroAdjunction_counit_app_comp_smallEtaleAdjunction_unit_app i hij F

/-- The open-closed short complex `j_! j^* F ⟶ F ⟶ i_* i^* F`, as a functor of `F`. -/
@[expose, simps]
noncomputable def openClosedShortComplexFunctor :
    Sheaf (smallEtaleTopology X) A ⥤ ShortComplex (Sheaf (smallEtaleTopology X) A) where
  obj := j.openClosedShortComplex i hij
  map φ :=
    { τ₁ := (j.smallEtaleExtensionByZero A).map ((j.smallEtalePullback A).map φ)
      τ₂ := φ
      τ₃ := (i.smallEtalePushforward A).map ((i.smallEtalePullback A).map φ)
      comm₁₂ := (j.smallEtaleExtensionByZeroAdjunction A).counit.naturality φ
      comm₂₃ := (i.smallEtaleAdjunction A).unit.naturality φ }

end ShortComplex

section Empty

variable {U X Z : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X)
  (hij : IsCompl (Set.range i) (Set.range j)) {A : Type*} [Category* A] [HasZeroMorphisms A]
  [(i.smallEtalePushforward A).IsRightAdjoint]

/-- If `Z` is empty, the map `j_! j^* F ⟶ F` of the open-closed sequence is an isomorphism: the open
immersion `j` is surjective, hence an isomorphism. -/
theorem isIso_openClosedShortComplex_f_of_isEmpty [IsOpenImmersion j]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
      (smallEtaleTopology X)).IsRightAdjoint] [IsEmpty Z] (F : Sheaf (smallEtaleTopology X) A) :
    IsIso (j.openClosedShortComplex i hij.disjoint F).f := by
  have : Surjective j :=
    ⟨Set.range_eq_univ.1 (by simpa [Set.range_eq_empty] using hij.sup_eq_top)⟩
  have : IsIso j := (isIso_iff_isOpenImmersion_and_surjective j).2 ⟨inferInstance, this⟩
  exact inferInstanceAs (IsIso ((j.smallEtaleExtensionByZeroAdjunction A).counit.app F))

/-- If `U` is empty, the map `F ⟶ i_* i^* F` of the open-closed sequence is an isomorphism: the
closed immersion `i` is surjective, hence a thickening. -/
theorem isIso_openClosedShortComplex_g_of_isEmpty [Etale j] [IsClosedImmersion i]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
      (smallEtaleTopology X)).IsRightAdjoint] [IsEmpty U] (F : Sheaf (smallEtaleTopology X) A) :
    IsIso (j.openClosedShortComplex i hij.disjoint F).g := by
  have : Surjective i :=
    ⟨Set.range_eq_univ.1 (by simpa [Set.range_eq_empty] using hij.sup_eq_top)⟩
  have : TauCeti.AlgebraicGeometry.IsThickening i := { }
  exact inferInstanceAs (IsIso ((i.smallEtaleAdjunction A).unit.app F))

end Empty

section Support

variable {U X Z : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X) [Etale j] [IsClosedImmersion i]
  (hij : IsCompl (Set.range i) (Set.range j))
  {A : Type*} [Category* A] [HasZeroMorphisms A] [(i.smallEtalePushforward A).IsRightAdjoint]
  [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
  {FA : A → A → Type*} {CD : A → Type u}
  [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [(smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget A)]

include hij FA CD in
/-- **Supports are detected on the open complement**: `F` is supported on `Z` if and only if
`j^* F = 0`. -/
theorem _root_.CategoryTheory.Sheaf.isSupportedOn_iff_isZero_smallEtalePullback
    (F : Sheaf (smallEtaleTopology X) A) :
    F.IsSupportedOn i ↔ IsZero ((j.smallEtalePullback A).obj F) := by
  refine ⟨fun h ↦ h.isZero_smallEtalePullback j i hij.disjoint, fun h ↦ ?_⟩
  rw [Sheaf.isSupportedOn_iff, j.isIso_iff_isIso_smallEtalePullback_map i hij.symm.sup_eq_top]
  exact ⟨h.isIso (j.isZero_smallEtalePullback_smallEtalePushforward_obj i hij.disjoint _) _,
    inferInstance⟩

end Support

section Exact

variable {U X Z : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j] [IsClosedImmersion i]
  (hij : IsCompl (Set.range i) (Set.range j))
  {A : Type*} [Category.{u} A] [Abelian A] [IsGrothendieckAbelian.{u} A]
  {FA : A → A → Type*} {CD : A → Type u}
  [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [∀ S : Scheme.{u}, (smallEtaleTopology S).HasSheafCompose (CategoryTheory.forget A)]

/-- **The open-closed exact sequence.** For an open immersion `j : U ⟶ X` and a closed immersion
`i : Z ⟶ X` with complementary images, the sequence
`0 ⟶ j_! j^* F ⟶ F ⟶ i_* i^* F ⟶ 0` is exact for every étale sheaf `F` on `X`. -/
theorem shortExact_openClosedShortComplex (F : Sheaf (smallEtaleTopology X) A) :
    (j.openClosedShortComplex i hij.disjoint F).ShortExact := by
  rw [j.shortExact_iff_shortExact_map_smallEtalePullback i hij.symm.sup_eq_top]
  constructor
  · have : IsIso ((j.openClosedShortComplex i hij.disjoint F).map (j.smallEtalePullback A)).f :=
      inferInstanceAs (IsIso ((j.smallEtalePullback A).map
        ((j.smallEtaleExtensionByZeroAdjunction A).counit.app F)))
    exact (ShortComplex.Splitting.ofIsIsoOfIsZero _ this
      (j.isZero_smallEtalePullback_smallEtalePushforward_obj i hij.disjoint _)).shortExact
  · have : IsIso ((j.openClosedShortComplex i hij.disjoint F).map (i.smallEtalePullback A)).g :=
      inferInstanceAs (IsIso ((i.smallEtalePullback A).map
        ((i.smallEtaleAdjunction A).unit.app F)))
    exact (ShortComplex.Splitting.ofIsZeroOfIsIso _
      (j.isZero_smallEtalePullback_smallEtaleExtensionByZero_obj i hij.disjoint _) this).shortExact

end Exact

section DirectImage

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  {A : Type*} [Category.{u} A] [Abelian A] [IsGrothendieckAbelian.{u} A]
  {FA : A → A → Type*} {CD : A → Type u}
  [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [∀ S : Scheme.{u}, (smallEtaleTopology S).HasSheafCompose (CategoryTheory.forget A)]

include FA CD

/-- **Direct image along a closed immersion is exact**: `i_*` sends short exact sequences of étale
sheaves on `Z` to short exact sequences on `X`. -/
theorem shortExact_map_smallEtalePushforward_of_isClosedImmersion
    {T : ShortComplex (Sheaf (smallEtaleTopology Z) A)} (hT : T.ShortExact) :
    (T.map (i.smallEtalePushforward A)).ShortExact := by
  let V : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hV : IsCompl (Set.range i) (Set.range V.ι) := by
    rw [Scheme.Opens.range_ι]
    exact isCompl_compl
  have h (F : Sheaf (smallEtaleTopology Z) A) :
      IsZero ((V.ι.smallEtalePullback A).obj ((i.smallEtalePushforward A).obj F)) :=
    V.ι.isZero_smallEtalePullback_smallEtalePushforward_obj i hV.disjoint F
  rw [V.ι.shortExact_iff_shortExact_map_smallEtalePullback i hV.symm.sup_eq_top]
  constructor
  · have : IsIso ((T.map (i.smallEtalePushforward A)).map (V.ι.smallEtalePullback A)).f :=
      (h T.X₁).isIso (h T.X₂) _
    exact (ShortComplex.Splitting.ofIsIsoOfIsZero _ this (h T.X₃)).shortExact
  · exact ShortComplex.shortExact_of_iso
      (T.mapNatIso (asIso (i.smallEtaleAdjunction A).counit)).symm hT

/-- Direct image along a closed immersion preserves finite colimits of étale sheaves. As a right
adjoint it also preserves finite limits, so it is an exact functor. -/
instance preservesFiniteColimits_smallEtalePushforward_of_isClosedImmersion :
    PreservesFiniteColimits (i.smallEtalePushforward A) :=
  have h : PreservesFiniteLimits (i.smallEtalePushforward A) ∧
      PreservesFiniteColimits (i.smallEtalePushforward A) :=
    ((i.smallEtalePushforward A).exact_tfae.out 1 4).1 fun _ hT ↦
      i.shortExact_map_smallEtalePushforward_of_isClosedImmersion hT
  h.2

end DirectImage

end AlgebraicGeometry.Scheme.Hom
