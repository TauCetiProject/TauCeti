/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.Sites.Etale.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Sites.Etale.ExtensionByZero
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.BaseChange
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Conservative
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

The same argument shows that `F` is supported on `Z` if and only if `j^* F = 0`.

The coefficients are a concrete Grothendieck abelian category `A` whose forgetful functor preserves
limits and filtered colimits, reflects isomorphisms and sends étale sheaves to étale sheaves, for
instance modules over a ring in `Type u`. There is no finiteness condition on the schemes.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isZero_smallEtalePullback_smallEtalePushforward_obj`,
  `AlgebraicGeometry.Scheme.Hom.isZero_smallEtalePullback_smallEtaleExtensionByZero`:
  `j^* i_* = 0` and `i^* j_! = 0` if the images of `i` and `j` are disjoint.
* `AlgebraicGeometry.Scheme.openClosedShortComplex`,
  `AlgebraicGeometry.Scheme.openClosedShortComplexFunctor`: the short complex
  `j_! j^* F ⟶ F ⟶ i_* i^* F`, and the functor which it defines.
* `AlgebraicGeometry.Scheme.shortExact_openClosedShortComplex`: it is short exact.
* `CategoryTheory.Sheaf.isSupportedOn_iff_isZero_smallEtalePullback`: `F` is supported on `Z` if
  and only if `j^* F = 0`.
* `AlgebraicGeometry.Scheme.Hom.shortExact_map_smallEtalePushforward_of_isClosedImmersion`: direct
  image along a closed immersion is exact.

## References

* The Stacks Project, Section 59.70, Extension by zero (tag 03S2).
-/

public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

section Empty

variable {A : Type*} [Category* A] [HasZeroMorphisms A]

/-- A sheaf on the small étale site of the empty scheme is zero. -/
theorem isZero_sheaf_smallEtaleTopology_of_isEmpty {S : Scheme.{u}} [IsEmpty S]
    (F : Sheaf (smallEtaleTopology S) A) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  ext V : 3
  exact (Sheaf.isTerminalOfBotCover F V.unop
    (smallEtaleTopology_eq_top_of_isEmpty S ▸ trivial)).hom_ext _ _

end Empty

namespace Hom

variable {U X Z : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X) [Etale j]

section Vanishing

variable {A : Type*} [Category* A] [HasZeroMorphisms A]

/-- If the images of `i` and of the étale morphism `j` are disjoint, then `j^* i_* = 0`. -/
theorem isZero_smallEtalePullback_smallEtalePushforward_obj
    (hij : Disjoint (Set.range i) (Set.range j)) (F : Sheaf (smallEtaleTopology Z) A) :
    IsZero ((j.smallEtalePullback A).obj ((i.smallEtalePushforward A).obj F)) := by
  let P : Scheme.{u} := pullback j i
  have : IsEmpty P := ⟨fun (x : P) ↦ Set.disjoint_left.mp hij
    ⟨(pullback.snd j i : P ⟶ Z) x, rfl⟩ ⟨(pullback.fst j i : P ⟶ U) x, by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]⟩⟩
  have : ((pullback.fst j i).smallEtalePushforward A).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have h : IsZero (((pullback.snd j i).smallEtalePullback A).obj F) :=
    isZero_sheaf_smallEtaleTopology_of_isEmpty (S := P) _
  exact (((pullback.fst j i).smallEtalePushforward A).map_isZero h).of_iso
    ((smallEtalePushforwardCompPullbackIsoOfIsPullback (IsPullback.of_hasPullback j i) A).app F)

/-- If the images of `i` and of the étale morphism `j` are disjoint, then `i^* j_! = 0`, for
coefficients in any category with zero morphisms. -/
theorem isZero_smallEtalePullback_smallEtaleExtensionByZero
    [(i.smallEtalePushforward A).IsRightAdjoint]
    [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
      (smallEtaleTopology X)).IsRightAdjoint]
    (hij : Disjoint (Set.range i) (Set.range j)) (F : Sheaf (smallEtaleTopology U) A) :
    IsZero ((i.smallEtalePullback A).obj ((j.smallEtaleExtensionByZero A).obj F)) :=
  (j.smallEtaleExtensionByZeroAdjunction A).isZero_comp_left_obj (i.smallEtaleAdjunction A)
    (j.isZero_smallEtalePullback_smallEtalePushforward_obj i hij) F

end Vanishing

/-- For an étale monomorphism `j`, the restriction to `U` of the counit `j_! j^* F ⟶ F` is an
isomorphism. -/
instance isIso_smallEtalePullback_map_smallEtaleExtensionByZeroAdjunction_counit_app [Mono j]
    (A : Type*) [Category* A] [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
      (smallEtaleTopology X)).IsRightAdjoint] (F : Sheaf (smallEtaleTopology X) A) :
    IsIso ((j.smallEtalePullback A).map
      ((j.smallEtaleExtensionByZeroAdjunction A).counit.app F)) := by
  have h := (j.smallEtaleExtensionByZeroAdjunction A).right_triangle_components F
  have : IsIso ((j.smallEtaleExtensionByZeroAdjunction A).unit.app
      ((j.smallEtalePullback A).obj F) ≫ (j.smallEtalePullback A).map
        ((j.smallEtaleExtensionByZeroAdjunction A).counit.app F)) := by
    rw [h]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_left ((j.smallEtaleExtensionByZeroAdjunction A).unit.app _) _

/-- For a closed immersion `i`, the inverse image along `i` of the unit `F ⟶ i_* i^* F` is an
isomorphism. -/
instance isIso_smallEtalePullback_map_smallEtaleAdjunction_unit_app [IsClosedImmersion i]
    (A : Type*) [Category* A] [(i.smallEtalePushforward A).IsRightAdjoint]
    (F : Sheaf (smallEtaleTopology X) A) :
    IsIso ((i.smallEtalePullback A).map ((i.smallEtaleAdjunction A).unit.app F)) := by
  have h := (i.smallEtaleAdjunction A).left_triangle_components F
  have : IsIso ((i.smallEtalePullback A).map ((i.smallEtaleAdjunction A).unit.app F) ≫
      (i.smallEtaleAdjunction A).counit.app ((i.smallEtalePullback A).obj F)) := by
    rw [h]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_right _ ((i.smallEtaleAdjunction A).counit.app _)

end Hom

section ShortComplex

variable {U X Z : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X) [Etale j]
  (hij : Disjoint (Set.range i) (Set.range j)) {A : Type*} [Category* A] [HasZeroMorphisms A]
  [(i.smallEtalePushforward A).IsRightAdjoint]
  [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
    (smallEtaleTopology X)).IsRightAdjoint]

include hij in
/-- The composite `j_! j^* F ⟶ F ⟶ i_* i^* F` of the counit and the unit is zero if the images of
`i` and `j` are disjoint. -/
@[reassoc]
theorem smallEtaleExtensionByZeroAdjunction_counit_app_comp_unit_app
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
  zero := smallEtaleExtensionByZeroAdjunction_counit_app_comp_unit_app j i hij F

/-- The open-closed short complex `j_! j^* F ⟶ F ⟶ i_* i^* F`, as a functor of `F`. -/
@[expose, simps]
noncomputable def openClosedShortComplexFunctor :
    Sheaf (smallEtaleTopology X) A ⥤ ShortComplex (Sheaf (smallEtaleTopology X) A) where
  obj := openClosedShortComplex j i hij
  map φ :=
    { τ₁ := (j.smallEtaleExtensionByZero A).map ((j.smallEtalePullback A).map φ)
      τ₂ := φ
      τ₃ := (i.smallEtalePushforward A).map ((i.smallEtalePullback A).map φ)
      comm₁₂ := (j.smallEtaleExtensionByZeroAdjunction A).counit.naturality φ
      comm₂₃ := (i.smallEtaleAdjunction A).unit.naturality φ }

end ShortComplex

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
    (openClosedShortComplex j i hij.disjoint F).ShortExact := by
  rw [shortExact_iff_shortExact_map_smallEtalePullback j i hij.symm.sup_eq_top]
  constructor
  · let T := (openClosedShortComplex j i hij.disjoint F).map (j.smallEtalePullback A)
    have h₃ : IsZero T.X₃ :=
      j.isZero_smallEtalePullback_smallEtalePushforward_obj i hij.disjoint _
    have hf : IsIso T.f :=
      j.isIso_smallEtalePullback_map_smallEtaleExtensionByZeroAdjunction_counit_app A F
    have hg : T.g = 0 := h₃.eq_of_tgt _ _
    exact
      { exact := (T.exact_iff_epi hg).2 inferInstance
        mono_f := inferInstanceAs (Mono T.f)
        epi_g := ⟨fun _ _ _ ↦ h₃.eq_of_src _ _⟩ }
  · let T := (openClosedShortComplex j i hij.disjoint F).map (i.smallEtalePullback A)
    have h₁ : IsZero T.X₁ :=
      j.isZero_smallEtalePullback_smallEtaleExtensionByZero i hij.disjoint _
    have hg : IsIso T.g := i.isIso_smallEtalePullback_map_smallEtaleAdjunction_unit_app A F
    have hf : T.f = 0 := h₁.eq_of_src _ _
    exact
      { exact := (T.exact_iff_mono hf).2 inferInstance
        mono_f := ⟨fun _ _ _ ↦ h₁.eq_of_tgt _ _⟩
        epi_g := inferInstanceAs (Epi T.g) }

include hij in
/-- **Supports are detected on the open complement**: `F` is supported on `Z` if and only if
`j^* F = 0`. -/
theorem _root_.CategoryTheory.Sheaf.isSupportedOn_iff_isZero_smallEtalePullback
    (F : Sheaf (smallEtaleTopology X) A) :
    F.IsSupportedOn i ↔ IsZero ((j.smallEtalePullback A).obj F) := by
  have h₀ := j.isZero_smallEtalePullback_smallEtalePushforward_obj i hij.disjoint
    ((i.smallEtalePullback A).obj F)
  rw [Sheaf.isSupportedOn_iff, isIso_iff_isIso_smallEtalePullback_map j i hij.symm.sup_eq_top]
  refine ⟨fun h ↦ h₀.of_iso (@asIso _ _ _ _ _ h.1), fun h ↦ ⟨h.isIso h₀ _, inferInstance⟩⟩

/-- If `Z` is empty, the map `j_! j^* F ⟶ F` of the open-closed sequence is an isomorphism. -/
theorem isIso_openClosedShortComplex_f_of_isEmpty [IsEmpty Z] (F : Sheaf (smallEtaleTopology X) A) :
    IsIso (openClosedShortComplex j i hij.disjoint F).f :=
  (shortExact_openClosedShortComplex j i hij F).isIso_f_iff.2
    ((i.smallEtalePushforward A).map_isZero (isZero_sheaf_smallEtaleTopology_of_isEmpty _))

/-- If `U` is empty, the map `F ⟶ i_* i^* F` of the open-closed sequence is an isomorphism. -/
theorem isIso_openClosedShortComplex_g_of_isEmpty [IsEmpty U] (F : Sheaf (smallEtaleTopology X) A) :
    IsIso (openClosedShortComplex j i hij.disjoint F).g :=
  (shortExact_openClosedShortComplex j i hij F).isIso_g_iff.2
    ((j.smallEtaleExtensionByZero A).map_isZero (isZero_sheaf_smallEtaleTopology_of_isEmpty _))

/-- If `U` is nonempty, the constant sheaf on a nonzero object `M` is not supported on `Z`. -/
theorem _root_.CategoryTheory.Sheaf.not_isSupportedOn_constantSheaf [Nonempty U]
    (hij : IsCompl (Set.range i) (Set.range j)) {M : A} (hM : ¬ IsZero M) :
    ¬ ((constantSheaf (smallEtaleTopology X) A).obj M).IsSupportedOn i := by
  rw [Sheaf.isSupportedOn_iff_isZero_smallEtalePullback j i hij]
  intro h
  let s := TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.ofPoint (Classical.arbitrary U)
  exact hM (((pointSmallEtale s.hom).sheafFiber.map_isZero
    (h.of_iso (j.smallEtalePullbackConstantSheafIso A M).symm)).of_iso
      ((pointSmallEtale s.hom).sheafFiberConstantSheafIso M).symm)

end Exact

/-- **Direct image along a closed immersion is exact**: `i_*` sends short exact sequences of étale
sheaves on `Z` to short exact sequences on `X`. -/
theorem Hom.shortExact_map_smallEtalePushforward_of_isClosedImmersion {X Z : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i]
    {A : Type*} [Category.{u} A] [Abelian A] [IsGrothendieckAbelian.{u} A]
    {FA : A → A → Type*} {CD : A → Type u}
    [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
    [PreservesLimits (CategoryTheory.forget A)]
    [(CategoryTheory.forget A).ReflectsIsomorphisms]
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [∀ S : Scheme.{u}, (smallEtaleTopology S).HasSheafCompose (CategoryTheory.forget A)]
    {T : ShortComplex (Sheaf (smallEtaleTopology Z) A)} (hT : T.ShortExact) :
    (T.map (i.smallEtalePushforward A)).ShortExact := by
  let V : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hV : IsCompl (Set.range i) (Set.range V.ι) := by
    rw [Scheme.Opens.range_ι]
    exact isCompl_compl
  rw [shortExact_iff_shortExact_map_smallEtalePullback V.ι i hV.symm.sup_eq_top]
  have h (F : Sheaf (smallEtaleTopology Z) A) :
      IsZero ((V.ι.smallEtalePullback A).obj ((i.smallEtalePushforward A).obj F)) :=
    V.ι.isZero_smallEtalePullback_smallEtalePushforward_obj i hV.disjoint F
  refine ⟨?_, ?_⟩
  · exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ (h T.X₂)
        mono_f := ⟨fun _ _ _ ↦ (h T.X₁).eq_of_tgt _ _⟩
        epi_g := ⟨fun _ _ _ ↦ (h T.X₃).eq_of_src _ _⟩ }
  · exact ShortComplex.shortExact_of_iso
      (T.mapNatIso (asIso (i.smallEtaleAdjunction A).counit)).symm hT

end AlgebraicGeometry.Scheme
