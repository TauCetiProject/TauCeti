/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.BaseChange
public import TauCeti.AlgebraicGeometry.Sites.Etale.OpenClosed
public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Sheaves
public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Thickening
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
public import TauCeti.CategoryTheory.Recollement.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Assoc
import TauCeti.CategoryTheory.Adjunction.IsZero

/-!
# Sections with support and exceptional inverse image on the small étale site

Let `i : Z ⟶ X` be a closed immersion of schemes and let `U = X \ Z` be its canonical open
complement `i.closedComplOpens`, with open immersion `j : U ⟶ X`.

When `A` has zero morphisms and equalizers, the subsheaf of sections of an étale sheaf `F` on `X`
supported on `Z` is defined as the kernel of the unit `F ⟶ j_* j^* F` for the canonical open
complement `U = (Set.range i)ᶜ`:

  `i.smallEtaleSupportedSubsheaf A`
  (`Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology X) A`).

Since `j^*` preserves limits and sends `F ⟶ j_* j^* F` to a split monomorphism, `j^*` kills
`Γ_Z F`, so `Γ_Z F` is supported on `Z` under the standard conservativity hypotheses on `A`.
Defining the exceptional inverse image `i^! := Γ_Z ⋙ i^*` (`i.smallEtaleUpperShriek A`) gives a
canonical isomorphism `Γ_Z ≅ i_* ∘ i^!` and the adjunction `i_* ⊣ i^!`
(`AlgebraicGeometry.Scheme.Hom.smallEtalePushforwardUpperShriekAdjunction`). Together with
`i^* ⊣ i_*` and `j_! ⊣ j^* ⊣ j_*`, this yields the abelian open–closed recollement
(`AlgebraicGeometry.Scheme.Hom.smallEtaleRecollement`).

We also establish:
* **Independence of the open complement**: for every étale morphism `j : U ⟶ X` with
  `IsCompl (Set.range i) (Set.range j)`, `0 ⟶ i_* i^! F ⟶ F ⟶ j_* j^* F` is a kernel
  (`isLimitKernelForkSmallEtalePushforwardUpperShriekAdjunctionCounit`).
* **Nested supports**: `(i' ≫ i)^! ≅ i'^! ∘ i^!` (`smallEtaleUpperShriekComp`).
* **Excision**: if `i = i' ≫ u` for an open immersion `u : V ⟶ X`, then `u_! ∘ i'_* ≅ i_*`
  (`smallEtalePushforwardCompExtensionByZeroIso`); for any étale morphism `u : V ⟶ X` with
  `u ⁻¹' Set.range i = Set.range i'`, `u^* Γ_Z F ≅ Γ_{Z, V}(u^* F)`
  (`smallEtaleSupportedSubsheafCompPullbackIso`); and for any étale morphism `u : V ⟶ X` and
  closed immersion `i' : Z ⟶ V` with `i' ≫ u = i`, `i^! ≅ i'^! ∘ u^*`
  (`smallEtaleUpperShriekExcisionIso`), without conservative-stalk hypotheses.
* **Thickening invariance**: for a thickening `i`, `i^! ≅ i^*`
  (`smallEtaleUpperShriekIsoPullbackOfIsThickening`, without conservative-stalk hypotheses), and
  `Γ_Z` depends only on the underlying closed subset `Set.range i`
  (`smallEtaleSupportedSubsheafIsoOfRangeEq`).

## References

* The Stacks Project, Section 59.46 (tag 04E1) and Section 59.79 (tag 09XP).
* P. Deligne, *Cohomologie à supports propres*, SGA 4, Exposé XVII, §5.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

section ClosedVanishing

variable {U X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  {A : Type*} [Category* A] [HasZeroMorphisms A]

/-- If the images of a closed immersion `i : Z ⟶ X` and a morphism `j : U ⟶ X` are disjoint,
then `j^* i_* F = 0` for any coefficient category `A` with zero morphisms. -/
theorem isZero_smallEtalePullback_smallEtalePushforward_obj_of_isClosedImmersion
    (j : U ⟶ X) [(j.smallEtalePushforward A).IsRightAdjoint]
    (hij : Disjoint (Set.range i) (Set.range j)) (F : Sheaf (smallEtaleTopology Z) A) :
    IsZero ((j.smallEtalePullback A).obj ((i.smallEtalePushforward A).obj F)) :=
  isZero_smallEtalePullback_of_isZero_smallEtalePullback_opens i.closedComplOpens j
    (by rw [coe_closedComplOpens]; exact hij.symm.subset_compl_right)
    (i.closedComplOpens.ι.isZero_smallEtalePullback_smallEtalePushforward_obj i
      i.isCompl_range_closedComplOpens.disjoint F)

end ClosedVanishing

section SupportedSubsheaf

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  (A : Type*) [Category* A] [HasZeroMorphisms A] [HasEqualizers A]

/-- **Sections supported on a closed subscheme**: `Γ_Z F` is the kernel of the unit
`F ⟶ j_* j^* F` for the canonical open complement `j : X \ Z ⟶ X` of the closed immersion
`i : Z ⟶ X`. -/
noncomputable def smallEtaleSupportedSubsheaf :
    Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology X) A where
  obj F := kernel ((i.closedComplOpens.ι.smallEtaleAdjunction A).unit.app F)
  map {F G} φ := kernel.map _ _ φ
    ((i.closedComplOpens.ι.smallEtalePushforward A).map
      ((i.closedComplOpens.ι.smallEtalePullback A).map φ))
    (((i.closedComplOpens.ι.smallEtaleAdjunction A).unit.naturality φ).symm)
  map_id _ := equalizer.hom_ext (by simp)
  map_comp _ _ := equalizer.hom_ext (by simp)

/-- The canonical inclusion `Γ_Z F ⟶ F` of the subsheaf of sections supported on `Z`. -/
noncomputable def smallEtaleSupportedSubsheafι :
    i.smallEtaleSupportedSubsheaf A ⟶ 𝟭 (Sheaf (smallEtaleTopology X) A) where
  app F := kernel.ι ((i.closedComplOpens.ι.smallEtaleAdjunction A).unit.app F)
  naturality _ _ _ := kernel.lift_ι _ _ _

instance mono_smallEtaleSupportedSubsheafι_app (F : Sheaf (smallEtaleTopology X) A) :
    Mono ((i.smallEtaleSupportedSubsheafι A).app F) :=
  inferInstanceAs (Mono (kernel.ι _))

private lemma smallEtaleSupportedSubsheafι_app_comp_closedComplOpens_unit
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.smallEtaleSupportedSubsheafι A).app F ≫
      (i.closedComplOpens.ι.smallEtaleAdjunction A).unit.app F = 0 :=
  kernel.condition _

private theorem isZero_closedComplOpens_smallEtalePullback_smallEtaleSupportedSubsheaf_obj
    (F : Sheaf (smallEtaleTopology X) A) :
    IsZero ((i.closedComplOpens.ι.smallEtalePullback A).obj
      ((i.smallEtaleSupportedSubsheaf A).obj F)) := by
  let j := i.closedComplOpens.ι
  have : IsSplitMono ((j.smallEtalePullback A).map ((j.smallEtaleAdjunction A).unit.app F)) :=
    IsSplitMono.mk'
      { retraction := (j.smallEtaleAdjunction A).counit.app ((j.smallEtalePullback A).obj F)
        id := (j.smallEtaleAdjunction A).left_triangle_components F }
  exact KernelFork.IsLimit.isZero_of_mono
    ((KernelFork.ofι _ (kernel.condition ((j.smallEtaleAdjunction A).unit.app F))).mapIsLimit
      (kernelIsKernel _) (j.smallEtalePullback A))

/-- Restricting `Γ_Z F` along any morphism `j : U ⟶ X` whose image is disjoint from `Z`
gives zero. -/
theorem isZero_smallEtalePullback_smallEtaleSupportedSubsheaf_obj {U : Scheme.{u}} (j : U ⟶ X)
    [(j.smallEtalePushforward A).IsRightAdjoint] (hij : Disjoint (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology X) A) :
    IsZero ((j.smallEtalePullback A).obj ((i.smallEtaleSupportedSubsheaf A).obj F)) :=
  isZero_smallEtalePullback_of_isZero_smallEtalePullback_opens i.closedComplOpens j
    (by rw [coe_closedComplOpens]; exact hij.symm.subset_compl_right)
    (i.isZero_closedComplOpens_smallEtalePullback_smallEtaleSupportedSubsheaf_obj A F)

/-- For any morphism `j : U ⟶ X` whose image is disjoint from `Z`,
`Γ_Z F ⟶ F ⟶ j_* j^* F` is zero. -/
@[reassoc]
lemma smallEtaleSupportedSubsheafι_app_comp_unit {U : Scheme.{u}} (j : U ⟶ X)
    [(j.smallEtalePushforward A).IsRightAdjoint] (hij : Disjoint (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.smallEtaleSupportedSubsheafι A).app F ≫ (j.smallEtaleAdjunction A).unit.app F = 0 :=
  (j.smallEtaleAdjunction A).eq_zero_of_isZero_left_obj
    (i.isZero_smallEtalePullback_smallEtaleSupportedSubsheaf_obj A j hij F) _

/-- For any étale morphism `j : U ⟶ X` complementary to `i`, `Γ_Z F ⟶ F` is the kernel of
`F ⟶ j_* j^* F`, showing that `Γ_Z` is independent of the choice of open complement. -/
noncomputable def isLimitKernelForkSmallEtaleSupportedSubsheafι {U : Scheme.{u}} (j : U ⟶ X)
    [Etale j] (hij : IsCompl (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology X) A) :
    IsLimit (KernelFork.ofι ((i.smallEtaleSupportedSubsheafι A).app F)
      (i.smallEtaleSupportedSubsheafι_app_comp_unit A j hij.disjoint F)) := by
  let j' := i.closedComplOpensLift j hij.disjoint
  have hj' : j' ≫ i.closedComplOpens.ι = j := i.closedComplOpensLift_comp_ι j hij.disjoint
  have : Etale (j' ≫ i.closedComplOpens.ι) := hj' ▸ ‹Etale j›
  have : Etale j' := Etale.of_comp j' i.closedComplOpens.ι
  have : Surjective j' := ⟨fun v ↦ by
    have hmem : i.closedComplOpens.ι v ∈ Set.range i ∪ Set.range j :=
      hij.sup_eq_top ▸ Set.mem_univ _
    obtain ⟨u, hu⟩ := hmem.resolve_left
      (i.isCompl_range_closedComplOpens.disjoint.notMem_of_mem_right (Set.mem_range_self v))
    exact ⟨u, i.closedComplOpens.ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, hj', hu])⟩⟩
  let hcomp : j.smallEtalePullback A ≅
      i.closedComplOpens.ι.smallEtalePullback A ⋙ j'.smallEtalePullback A :=
    smallEtalePullbackCongr hj'.symm A ≪≫ j'.smallEtalePullbackComp i.closedComplOpens.ι A
  refine KernelFork.isLimitOfIsLimitOfIff' (kernelIsKernel _)
    ((j.smallEtaleAdjunction A).unit.app F) fun {W} φ ↦ ?_
  dsimp only [Functor.id_obj] at φ ⊢
  rw [(i.closedComplOpens.ι.smallEtaleAdjunction A).comp_unit_app_eq_zero_iff,
    (j.smallEtaleAdjunction A).comp_unit_app_eq_zero_iff]
  have hfaithful : (j'.smallEtalePullback A).map
      ((i.closedComplOpens.ι.smallEtalePullback A).map φ) = 0 ↔
        (i.closedComplOpens.ι.smallEtalePullback A).map φ = 0 :=
    ⟨fun h ↦ (j'.smallEtalePullback A).map_injective
        (h.trans (Functor.map_zero (j'.smallEtalePullback A) _ _).symm),
      fun h ↦ by rw [h, Functor.map_zero]⟩
  rw [← hfaithful]
  have hnat := hcomp.hom.naturality φ
  dsimp only [Functor.comp_map] at hnat
  exact ⟨fun h ↦ by rw [← cancel_mono (hcomp.hom.app F), hnat, h, comp_zero, zero_comp],
    fun h ↦ by rw [← cancel_epi (hcomp.hom.app W), ← hnat, h, zero_comp, comp_zero]⟩

/-- Lifting a morphism `φ : G ⟶ F` killed by `F ⟶ j_* j^* F` to `Γ_Z F`. -/
noncomputable def smallEtaleSupportedSubsheafLift {U : Scheme.{u}} (j : U ⟶ X) [Etale j]
    (hij : IsCompl (Set.range i) (Set.range j)) {G F : Sheaf (smallEtaleTopology X) A}
    (φ : G ⟶ F) (hφ : φ ≫ (j.smallEtaleAdjunction A).unit.app F = 0) :
    G ⟶ (i.smallEtaleSupportedSubsheaf A).obj F :=
  (KernelFork.IsLimit.lift' (i.isLimitKernelForkSmallEtaleSupportedSubsheafι A j hij F) φ hφ).val

@[reassoc (attr := simp)]
lemma smallEtaleSupportedSubsheafLift_comp_ι {U : Scheme.{u}} (j : U ⟶ X) [Etale j]
    (hij : IsCompl (Set.range i) (Set.range j)) {G F : Sheaf (smallEtaleTopology X) A}
    (φ : G ⟶ F) (hφ : φ ≫ (j.smallEtaleAdjunction A).unit.app F = 0) :
    i.smallEtaleSupportedSubsheafLift A j hij φ hφ ≫ (i.smallEtaleSupportedSubsheafι A).app F =
      φ :=
  (KernelFork.IsLimit.lift' (i.isLimitKernelForkSmallEtaleSupportedSubsheafι A j hij F) φ
    hφ).property

/-- Two closed immersions with the same underlying closed subset define naturally isomorphic
subsheaves of sections with support, compatibly with their inclusions into `𝟭`. -/
noncomputable def smallEtaleSupportedSubsheafIsoOfRangeEq {Z₁ Z₂ : Scheme.{u}}
    (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h : Set.range i₁ = Set.range i₂) :
    i₁.smallEtaleSupportedSubsheaf A ≅ i₂.smallEtaleSupportedSubsheaf A := by
  have hij₁ := i₁.isCompl_range_closedComplOpens
  have hij₂ : IsCompl (Set.range i₂) (Set.range i₁.closedComplOpens.ι) := h ▸ hij₁
  let e (F : Sheaf (smallEtaleTopology X) A) :
      (i₁.smallEtaleSupportedSubsheaf A).obj F ≅ (i₂.smallEtaleSupportedSubsheaf A).obj F :=
    IsLimit.conePointUniqueUpToIso
      (i₁.isLimitKernelForkSmallEtaleSupportedSubsheafι A i₁.closedComplOpens.ι hij₁ F)
      (i₂.isLimitKernelForkSmallEtaleSupportedSubsheafι A i₁.closedComplOpens.ι hij₂ F)
  have he (F : Sheaf (smallEtaleTopology X) A) :
      (e F).hom ≫ (i₂.smallEtaleSupportedSubsheafι A).app F =
        (i₁.smallEtaleSupportedSubsheafι A).app F :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  refine NatIso.ofComponents e fun {F G} φ ↦ ?_
  rw [← cancel_mono ((i₂.smallEtaleSupportedSubsheafι A).app G), Category.assoc, Category.assoc,
    (i₂.smallEtaleSupportedSubsheafι A).naturality, reassoc_of% he, he,
    (i₁.smallEtaleSupportedSubsheafι A).naturality]

@[reassoc (attr := simp)]
lemma smallEtaleSupportedSubsheafIsoOfRangeEq_hom_app_comp_ι_app {Z₁ Z₂ : Scheme.{u}}
    (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h : Set.range i₁ = Set.range i₂) (F : Sheaf (smallEtaleTopology X) A) :
    (smallEtaleSupportedSubsheafIsoOfRangeEq A i₁ i₂ h).hom.app F ≫
        (i₂.smallEtaleSupportedSubsheafι A).app F =
      (i₁.smallEtaleSupportedSubsheafι A).app F :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (i₁.isLimitKernelForkSmallEtaleSupportedSubsheafι A i₁.closedComplOpens.ι
      i₁.isCompl_range_closedComplOpens F)
    (i₂.isLimitKernelForkSmallEtaleSupportedSubsheafι A i₁.closedComplOpens.ι
      (h ▸ i₁.isCompl_range_closedComplOpens) F) WalkingParallelPair.zero

end SupportedSubsheaf

section Additive

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  (A : Type*) [Category* A] [Preadditive A] [HasEqualizers A]

/-- The supported-sections subsheaf functor `Γ_Z` on étale sheaves is additive when `A` is
preadditive with equalizers. -/
instance additive_smallEtaleSupportedSubsheaf :
    (i.smallEtaleSupportedSubsheaf A).Additive where
  map_add {F G} φ ψ := (cancel_mono ((i.smallEtaleSupportedSubsheafι A).app G)).1 <| by
    have h₁ := (i.smallEtaleSupportedSubsheafι A).naturality (φ + ψ)
    have h₂ := (i.smallEtaleSupportedSubsheafι A).naturality φ
    have h₃ := (i.smallEtaleSupportedSubsheafι A).naturality ψ
    dsimp only [Functor.id_map] at h₁ h₂ h₃
    rw [h₁, Preadditive.add_comp, h₂, h₃, Preadditive.comp_add]

end Additive

section UpperShriek

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  (A : Type*) [Category* A] [HasZeroMorphisms A] [HasEqualizers A]
  [(i.smallEtalePushforward A).IsRightAdjoint]

/-- **Exceptional inverse image** `i^!` along a closed immersion `i : Z ⟶ X` on the small étale
site: take the subsheaf `Γ_Z F` of sections supported on `Z`, then pull back to `Z`. -/
noncomputable abbrev smallEtaleUpperShriek :
    Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology Z) A :=
  i.smallEtaleSupportedSubsheaf A ⋙ i.smallEtalePullback A

/-- If the images of a closed immersion `i : Z ⟶ X` and a morphism `j : U ⟶ X` are disjoint,
then `i^! j_* F = 0`. -/
theorem isZero_smallEtaleUpperShriek_smallEtalePushforward_obj {U : Scheme.{u}} (j : U ⟶ X)
    (hij : Disjoint (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology U) A) :
    IsZero ((i.smallEtaleUpperShriek A).obj ((j.smallEtalePushforward A).obj F)) := by
  have hι : (i.smallEtaleSupportedSubsheafι A).app ((j.smallEtalePushforward A).obj F) = 0 :=
    hom_smallEtalePushforward_eq_zero_of_isZero_smallEtalePullback_opens i.closedComplOpens j
      (by rw [coe_closedComplOpens]; exact hij.symm.subset_compl_right)
      (i.isZero_closedComplOpens_smallEtalePullback_smallEtaleSupportedSubsheaf_obj A _) _
  exact (i.smallEtalePullback A).map_isZero (IsZero.of_mono_eq_zero _ hι)

omit [HasEqualizers A] [(i.smallEtalePushforward A).IsRightAdjoint] in
private lemma smallEtalePushforward_hom_comp_closedComplOpens_unit
    (G : Sheaf (smallEtaleTopology Z) A) (F : Sheaf (smallEtaleTopology X) A)
    (φ : (i.smallEtalePushforward A).obj G ⟶ F) :
    φ ≫ (i.closedComplOpens.ι.smallEtaleAdjunction A).unit.app F = 0 :=
  (i.closedComplOpens.ι.smallEtaleAdjunction A).eq_zero_of_isZero_left_obj
    (i.closedComplOpens.ι.isZero_smallEtalePullback_smallEtalePushforward_obj i
      i.isCompl_range_closedComplOpens.disjoint G) _

variable [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
  {FA : A → A → Type*} {CD : A → Type u}
  [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [(smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget A)]

include FA CD

/-- The subsheaf `Γ_Z F` of sections supported on `Z` is indeed supported on `Z`. -/
theorem isSupportedOn_smallEtaleSupportedSubsheaf_obj (F : Sheaf (smallEtaleTopology X) A) :
    ((i.smallEtaleSupportedSubsheaf A).obj F).IsSupportedOn i :=
  (Sheaf.isSupportedOn_iff_isZero_smallEtalePullback i.closedComplOpens.ι i
    i.isCompl_range_closedComplOpens _).2
      (i.isZero_closedComplOpens_smallEtalePullback_smallEtaleSupportedSubsheaf_obj A F)

/-- The unit `Γ_Z F ⟶ i_* i^* (Γ_Z F) = i_* i^! F` is a natural isomorphism. -/
noncomputable def smallEtaleSupportedSubsheafIsoPushforwardUpperShriek :
    i.smallEtaleSupportedSubsheaf A ≅
      i.smallEtaleUpperShriek A ⋙ i.smallEtalePushforward A :=
  NatIso.ofComponents
    (fun F ↦ @asIso _ _ _ _ ((i.smallEtaleAdjunction A).unit.app
        ((i.smallEtaleSupportedSubsheaf A).obj F))
      ((Sheaf.isSupportedOn_iff i _).1 (i.isSupportedOn_smallEtaleSupportedSubsheaf_obj A F)))
    (fun φ ↦ (i.smallEtaleAdjunction A).unit.naturality ((i.smallEtaleSupportedSubsheaf A).map φ))

@[simp]
lemma smallEtaleSupportedSubsheafIsoPushforwardUpperShriek_hom_app
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).hom.app F =
      (i.smallEtaleAdjunction A).unit.app ((i.smallEtaleSupportedSubsheaf A).obj F) := by
  simp [smallEtaleSupportedSubsheafIsoPushforwardUpperShriek]

private noncomputable def smallEtalePushforwardUpperShriekHomEquiv
    (G : Sheaf (smallEtaleTopology Z) A) (F : Sheaf (smallEtaleTopology X) A) :
    ((i.smallEtalePushforward A).obj G ⟶ F) ≃ (G ⟶ (i.smallEtaleUpperShriek A).obj F) where
  toFun φ := (i.fullyFaithfulSmallEtalePushforward A).preimage
    (i.smallEtaleSupportedSubsheafLift A i.closedComplOpens.ι i.isCompl_range_closedComplOpens φ
      (i.smallEtalePushforward_hom_comp_closedComplOpens_unit A G F φ) ≫
      (i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).hom.app F)
  invFun ψ := (i.smallEtalePushforward A).map ψ ≫
    (i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).inv.app F ≫
    (i.smallEtaleSupportedSubsheafι A).app F
  left_inv φ := by
    dsimp only
    rw [(i.fullyFaithfulSmallEtalePushforward A).map_preimage, Category.assoc,
      Iso.hom_inv_id_app_assoc, smallEtaleSupportedSubsheafLift_comp_ι]
  right_inv ψ := by
    apply (i.fullyFaithfulSmallEtalePushforward A).map_injective
    rw [(i.fullyFaithfulSmallEtalePushforward A).map_preimage]
    have hker : i.smallEtaleSupportedSubsheafLift A i.closedComplOpens.ι
        i.isCompl_range_closedComplOpens
        ((i.smallEtalePushforward A).map ψ ≫
          (i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).inv.app F ≫
          (i.smallEtaleSupportedSubsheafι A).app F)
        (i.smallEtalePushforward_hom_comp_closedComplOpens_unit A G F _) =
        (i.smallEtalePushforward A).map ψ ≫
          (i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).inv.app F :=
      (cancel_mono ((i.smallEtaleSupportedSubsheafι A).app F)).1
        ((smallEtaleSupportedSubsheafLift_comp_ι _ _ _ _ _ _).trans (Category.assoc _ _ _).symm)
    rw [hker, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _

private lemma smallEtalePushforwardUpperShriekHomEquiv_apply
    {G : Sheaf (smallEtaleTopology Z) A} {F : Sheaf (smallEtaleTopology X) A}
    (φ : (i.smallEtalePushforward A).obj G ⟶ F) :
    i.smallEtalePushforwardUpperShriekHomEquiv A G F φ =
      (i.fullyFaithfulSmallEtalePushforward A).preimage
        (i.smallEtaleSupportedSubsheafLift A i.closedComplOpens.ι i.isCompl_range_closedComplOpens
          φ (i.smallEtalePushforward_hom_comp_closedComplOpens_unit A G F φ) ≫
          (i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).hom.app F) := by rfl

private lemma smallEtalePushforwardUpperShriekHomEquiv_symm_apply
    {G : Sheaf (smallEtaleTopology Z) A} {F : Sheaf (smallEtaleTopology X) A}
    (ψ : G ⟶ (i.smallEtaleUpperShriek A).obj F) :
    (i.smallEtalePushforwardUpperShriekHomEquiv A G F).symm ψ =
      (i.smallEtalePushforward A).map ψ ≫
        (i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).inv.app F ≫
        (i.smallEtaleSupportedSubsheafι A).app F := by rfl

/-- **Direct image along a closed immersion is left adjoint to `i^!`**: `i_* ⊣ i^!`. In particular,
the unit `𝟭 ⟶ i^! ∘ i_*` is an isomorphism. -/
noncomputable def smallEtalePushforwardUpperShriekAdjunction :
    i.smallEtalePushforward A ⊣ i.smallEtaleUpperShriek A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := i.smallEtalePushforwardUpperShriekHomEquiv A
      homEquiv_naturality_left_symm f g := by
        rw [smallEtalePushforwardUpperShriekHomEquiv_symm_apply,
          smallEtalePushforwardUpperShriekHomEquiv_symm_apply, Functor.map_comp, Category.assoc]
      homEquiv_naturality_right {G F₁ F₂} φ g := by
        apply (i.fullyFaithfulSmallEtalePushforward A).map_injective
        rw [smallEtalePushforwardUpperShriekHomEquiv_apply,
          smallEtalePushforwardUpperShriekHomEquiv_apply, Functor.map_comp,
          (i.fullyFaithfulSmallEtalePushforward A).map_preimage,
          (i.fullyFaithfulSmallEtalePushforward A).map_preimage, Category.assoc]
        have hen := ((i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).hom.naturality
          g).symm
        dsimp only [Functor.comp_map] at hen ⊢
        rw [hen, ← Category.assoc]
        congr 1
        refine (cancel_mono ((i.smallEtaleSupportedSubsheafι A).app F₂)).1 ?_
        have hnat := (i.smallEtaleSupportedSubsheafι A).naturality g
        dsimp only [Functor.id_map] at hnat
        rw [smallEtaleSupportedSubsheafLift_comp_ι, Category.assoc, hnat,
          smallEtaleSupportedSubsheafLift_comp_ι_assoc] }

/-- The counit `i_* i^! F ⟶ F` is the identification `i_* i^! F ≅ Γ_Z F` followed by the
inclusion `Γ_Z F ⟶ F`. -/
lemma smallEtalePushforwardUpperShriekAdjunction_counit :
    (i.smallEtalePushforwardUpperShriekAdjunction A).counit =
      (i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).inv ≫
        i.smallEtaleSupportedSubsheafι A := by
  ext F : 2
  rw [NatTrans.comp_app, smallEtalePushforwardUpperShriekAdjunction,
    Adjunction.mkOfHomEquiv_counit_app, smallEtalePushforwardUpperShriekHomEquiv_symm_apply,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The counit `i_* i^! F ⟶ F` is a monomorphism. -/
instance mono_smallEtalePushforwardUpperShriekAdjunction_counit_app
    (F : Sheaf (smallEtaleTopology X) A) :
    Mono ((i.smallEtalePushforwardUpperShriekAdjunction A).counit.app F) := by
  rw [smallEtalePushforwardUpperShriekAdjunction_counit, NatTrans.comp_app]
  infer_instance

/-- The adjoint triple `i^* ⊣ i_* ⊣ i^!` on small étale sheaves for a closed immersion `i`. -/
@[expose, simps]
noncomputable def smallEtaleAdjointTripleOfIsClosedImmersion :
    Adjunction.Triple (i.smallEtalePullback A) (i.smallEtalePushforward A)
      (i.smallEtaleUpperShriek A) where
  adj₁ := i.smallEtaleAdjunction A
  adj₂ := i.smallEtalePushforwardUpperShriekAdjunction A

/-- For any morphism `j : U ⟶ X` whose image is disjoint from `Z`,
`i_* i^! F ⟶ F ⟶ j_* j^* F` is zero. -/
@[reassoc]
lemma smallEtalePushforwardUpperShriekAdjunction_counit_app_comp_unit {U : Scheme.{u}}
    (j : U ⟶ X) [(j.smallEtalePushforward A).IsRightAdjoint]
    (hij : Disjoint (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.smallEtalePushforwardUpperShriekAdjunction A).counit.app F ≫
      (j.smallEtaleAdjunction A).unit.app F = 0 := by
  rw [smallEtalePushforwardUpperShriekAdjunction_counit, NatTrans.comp_app, Category.assoc,
    i.smallEtaleSupportedSubsheafι_app_comp_unit A j hij F, comp_zero]

/-- For any étale morphism `j : U ⟶ X` complementary to `i`, `0 ⟶ i_* i^! F ⟶ F ⟶ j_* j^* F` is
a kernel. -/
noncomputable def isLimitKernelForkSmallEtalePushforwardUpperShriekAdjunctionCounit
    {U : Scheme.{u}} (j : U ⟶ X) [Etale j] (hij : IsCompl (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology X) A) :
    IsLimit (KernelFork.ofι ((i.smallEtalePushforwardUpperShriekAdjunction A).counit.app F)
      (i.smallEtalePushforwardUpperShriekAdjunction_counit_app_comp_unit A j hij.disjoint F)) :=
  IsLimit.ofIsoLimit (i.isLimitKernelForkSmallEtaleSupportedSubsheafι A j hij F)
    (Fork.ext ((i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).app F) (by
      dsimp [KernelFork.ofι]
      rw [smallEtalePushforwardUpperShriekAdjunction_counit, NatTrans.comp_app,
        Iso.hom_inv_id_app_assoc]))

end UpperShriek

section Recollement

variable {U X Z : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X) [Etale j] [Mono j] [IsClosedImmersion i]
  (hij : IsCompl (Set.range i) (Set.range j))
  (A : Type*) [Category* A] [HasZeroMorphisms A] [HasEqualizers A]
  [(i.smallEtalePushforward A).IsRightAdjoint]
  [(j.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
    (smallEtaleTopology X)).IsRightAdjoint]
  [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
  {FA : A → A → Type*} {CD : A → Type u}
  [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [(smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget A)]

include hij FA CD

/-- **The abelian open–closed recollement** on small étale sheaves for complementary étale
monomorphism `j : U ⟶ X` and closed immersion `i : Z ⟶ X`. -/
@[expose, simps]
noncomputable def smallEtaleRecollement :
    TauCeti.CategoryTheory.Recollement (i.smallEtalePushforward A) (j.smallEtalePullback A) where
  iL := i.smallEtalePullback A
  iR := i.smallEtaleUpperShriek A
  jL := j.smallEtaleExtensionByZero A
  jR := j.smallEtalePushforward A
  adjI := i.smallEtaleAdjointTripleOfIsClosedImmersion A
  adjJ := ⟨j.smallEtaleExtensionByZeroAdjunction A, j.smallEtaleAdjunction A⟩
  full_i := inferInstance
  faithful_i := inferInstance
  full_jR := inferInstance
  faithful_jR := inferInstance
  kernel_eq := by
    ext F
    exact (ObjectProperty.prop_inverseImage_iff IsZero (j.smallEtalePullback A) F).trans
      ((Sheaf.isSupportedOn_iff_isZero_smallEtalePullback j i hij F).symm.trans
        (Sheaf.isSupportedOn_iff_mem_essImage i F))

end Recollement

section NestedSupports

variable {Z' Z X : Scheme.{u}} (i' : Z' ⟶ Z) (i : Z ⟶ X)
  [IsClosedImmersion i'] [IsClosedImmersion i]
  (A : Type*) [Category* A] [HasZeroMorphisms A] [HasEqualizers A]
  [(i'.smallEtalePushforward A).IsRightAdjoint] [(i.smallEtalePushforward A).IsRightAdjoint]
  [((i' ≫ i).smallEtalePushforward A).IsRightAdjoint]
  [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
  {FA : A → A → Type*} {CD : A → Type u}
  [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [(smallEtaleTopology Z).HasSheafCompose (CategoryTheory.forget A)]
  [(smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget A)]

include FA CD

/-- **Nested-support compatibility**: for composable closed immersions `i' : Z' ⟶ Z` and
`i : Z ⟶ X`, `(i' ≫ i)^! ≅ i'^! ∘ i^!`. -/
noncomputable def smallEtaleUpperShriekComp :
    (i' ≫ i).smallEtaleUpperShriek A ≅
      i.smallEtaleUpperShriek A ⋙ i'.smallEtaleUpperShriek A :=
  ((i' ≫ i).smallEtalePushforwardUpperShriekAdjunction A).rightAdjointUniq
    (((i'.smallEtalePushforwardUpperShriekAdjunction A).comp
      (i.smallEtalePushforwardUpperShriekAdjunction A)).ofNatIsoLeft
      (i'.smallEtalePushforwardComp i A).symm)

/-- The nested-support isomorphism `(i' ≫ i)^! ≅ i'^! ∘ i^!` is compatible with the counits
`i_* i^! ⟶ 𝟭`. -/
@[reassoc]
lemma smallEtaleUpperShriekComp_hom_app_comp_counit_app (F : Sheaf (smallEtaleTopology X) A) :
    ((i' ≫ i).smallEtalePushforward A).map ((i'.smallEtaleUpperShriekComp i A).hom.app F) ≫
        (i'.smallEtalePushforwardComp i A).hom.app
          ((i'.smallEtaleUpperShriek A).obj ((i.smallEtaleUpperShriek A).obj F)) ≫
        (i.smallEtalePushforward A).map
          ((i'.smallEtalePushforwardUpperShriekAdjunction A).counit.app
            ((i.smallEtaleUpperShriek A).obj F)) ≫
        (i.smallEtalePushforwardUpperShriekAdjunction A).counit.app F =
      ((i' ≫ i).smallEtalePushforwardUpperShriekAdjunction A).counit.app F := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit
    ((i' ≫ i).smallEtalePushforwardUpperShriekAdjunction A)
    (((i'.smallEtalePushforwardUpperShriekAdjunction A).comp
      (i.smallEtalePushforwardUpperShriekAdjunction A)).ofNatIsoLeft
      (i'.smallEtalePushforwardComp i A).symm) F
  simpa [smallEtaleUpperShriekComp, Category.assoc] using h

end NestedSupports

section Excision

variable {Z V X : Scheme.{u}} (i : Z ⟶ X) (u : V ⟶ X) (i' : Z ⟶ V)

private lemma preimage_range_eq_of_isOpenImmersion [IsOpenImmersion u] (h : i' ≫ u = i) :
    u ⁻¹' Set.range i = Set.range i' := by
  ext v
  simp only [Set.mem_preimage, Set.mem_range]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, u.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, h, hz])⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, by rw [← hz, ← Scheme.Hom.comp_apply, h]⟩⟩

variable [IsClosedImmersion i] (A : Type*) [Category* A] [HasZeroMorphisms A]

/-- Restricting `u_! (i'_* G)` to the open complement `X \ Z` gives zero for an open immersion
`u : V ⟶ X` containing `Z`. -/
private theorem isZero_closedComplOpens_smallEtalePullback_extensionByZero_pushforward
    [IsOpenImmersion u]
    [(u.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology V)
      (smallEtaleTopology X)).IsRightAdjoint]
    (h : i' ≫ u = i) [IsClosedImmersion i'] (G : Sheaf (smallEtaleTopology Z) A) :
    IsZero ((i.closedComplOpens.ι.smallEtalePullback A).obj
      ((u.smallEtaleExtensionByZero A).obj ((i'.smallEtalePushforward A).obj G))) := by
  have hpre := i.preimage_range_eq_of_isOpenImmersion u i' h
  let j := i.closedComplOpens.ι; let j' := i'.closedComplOpens.ι
  let u' := i.closedComplOpensRestrict u i' hpre
  have sq : IsPullback j' u' u j := i.isPullback_closedComplOpensRestrict u i' hpre
  have : Etale (u' ≫ j) := sq.w ▸ inferInstance; have : Etale u' := Etale.of_comp u' j
  let F₀ := (j.smallEtalePullback A).obj
    ((u.smallEtaleExtensionByZero A).obj ((i'.smallEtalePushforward A).obj G))
  rw [IsZero.iff_id_eq_zero]
  apply ((j.smallEtaleAdjunction A).homEquiv _ F₀).injective
  apply ((u.smallEtaleExtensionByZeroAdjunction A).homEquiv _ _).injective
  apply (cancel_mono ((smallEtalePushforwardCompPullbackIsoOfIsPullback sq A).hom.app F₀)).1
  have h0 (φ : (i'.smallEtalePushforward A).obj G ⟶
      (j'.smallEtalePushforward A).obj ((u'.smallEtalePullback A).obj F₀)) : φ = 0 :=
    (j'.smallEtaleAdjunction A).eq_zero_of_isZero_left_obj
      (j'.isZero_smallEtalePullback_smallEtalePushforward_obj i'
        i'.isCompl_range_closedComplOpens.disjoint G) φ
  exact (h0 _).trans (h0 _).symm

/-- **Open excision for closed pushforward**: if a closed immersion `i : Z ⟶ X` factors as
`i' ≫ u` through an open immersion `u : V ⟶ X`, then `u_! ∘ i'_* ≅ i_*`. -/
noncomputable def smallEtalePushforwardCompExtensionByZeroIso [IsOpenImmersion u]
    [(u.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology V)
      (smallEtaleTopology X)).IsRightAdjoint] (h : i' ≫ u = i) :
    i'.smallEtalePushforward A ⋙ u.smallEtaleExtensionByZero A ≅ i.smallEtalePushforward A := by
  have : IsClosedImmersion (i' ≫ u) := h.symm ▸ ‹IsClosedImmersion i›
  have : IsClosedImmersion i' := IsClosedImmersion.of_comp i' u
  have sq : IsPullback i' (𝟙 Z) u i := h ▸ IsPullback.of_id_snd_comp_mono i' u
  let pbIso : i.smallEtalePushforward A ⋙ u.smallEtalePullback A ≅ i'.smallEtalePushforward A :=
    smallEtalePushforwardCompPullbackIsoOfIsPullback sq A ≪≫
      Functor.isoWhiskerRight (smallEtalePullbackId Z A) (i'.smallEtalePushforward A) ≪≫
      Functor.leftUnitor _
  let α : i'.smallEtalePushforward A ⋙ u.smallEtaleExtensionByZero A ⟶ i.smallEtalePushforward A :=
    { app G := ((u.smallEtaleExtensionByZeroAdjunction A).homEquiv _ _).symm (pbIso.inv.app G)
      naturality G₁ G₂ φ := by
        apply ((u.smallEtaleExtensionByZeroAdjunction A).homEquiv _ _).injective
        dsimp only [Functor.comp_map]
        rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact pbIso.inv.naturality φ }
  let j := i.closedComplOpens.ι
  let U : Bool → X.Etale := fun | true => Etale.mk u | false => Etale.mk j
  have hU : (smallEtaleTopology X).CoversTop U :=
    (coversTop_smallEtaleTopology_iff U).2 fun x ↦ by
      by_cases hx : x ∈ Set.range i
      · obtain ⟨z, rfl⟩ := hx
        exact ⟨true, i' z, by
          -- `(U true).hom` is `u` by definition of `U` and `Etale.mk`.
          dsimp only [U]
          exact (Scheme.Hom.comp_apply i' u z).symm.trans (congrArg (fun f : Z ⟶ X ↦ f z) h)⟩
      · exact ⟨false, ⟨x, i.mem_closedComplOpens.2 hx⟩, rfl⟩
  have hα : ∀ G, IsIso (α.app G) := fun G ↦ by
    rw [(jointlyReflectIsomorphisms_smallEtalePullback U hU A).isIso_iff]
    rintro (_ | _)
    · exact (i.isZero_closedComplOpens_smallEtalePullback_extensionByZero_pushforward u i' A h
        G).isIso (j.isZero_smallEtalePullback_smallEtalePushforward_obj i
          i.isCompl_range_closedComplOpens.disjoint G) _
    · -- `(U true).hom` is `u` by definition of `U` and `Etale.mk`.
      change IsIso ((u.smallEtalePullback A).map (α.app G))
      have hfac : (u.smallEtaleExtensionByZeroAdjunction A).unit.app _ ≫
          (u.smallEtalePullback A).map (α.app G) = pbIso.inv.app G :=
        ((u.smallEtaleExtensionByZeroAdjunction A).homEquiv_unit _ _ _).symm.trans
          (((u.smallEtaleExtensionByZeroAdjunction A).homEquiv _ _).apply_symm_apply _)
      have : IsIso ((u.smallEtaleExtensionByZeroAdjunction A).unit.app _ ≫
          (u.smallEtalePullback A).map (α.app G)) := hfac ▸ inferInstance
      exact IsIso.of_isIso_comp_left ((u.smallEtaleExtensionByZeroAdjunction A).unit.app _) _
  exact @asIso _ _ _ _ α ((NatTrans.isIso_iff_isIso_app α).2 hα)

/-- Under `u_! ⊣ u^*`, the open-excision isomorphism `u_! i'_* G ≅ i_* G` transposes to the inverse
base-change isomorphism `i'_* G ≅ u^* i_* G`. -/
lemma homEquiv_smallEtalePushforwardCompExtensionByZeroIso_hom_app [IsOpenImmersion u]
    [(u.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology V)
      (smallEtaleTopology X)).IsRightAdjoint] (h : i' ≫ u = i)
    (G : Sheaf (smallEtaleTopology Z) A) :
    have : IsClosedImmersion (i' ≫ u) := h.symm ▸ ‹IsClosedImmersion i›
    have : IsClosedImmersion i' := IsClosedImmersion.of_comp i' u
    ((u.smallEtaleExtensionByZeroAdjunction A).homEquiv _ _)
        ((i.smallEtalePushforwardCompExtensionByZeroIso u i' A h).hom.app G) =
      (i'.smallEtalePushforward A).map ((smallEtalePullbackId Z A).inv.app G) ≫
        (smallEtalePushforwardCompPullbackIsoOfIsPullback
          (h ▸ IsPullback.of_id_snd_comp_mono i' u) A).inv.app G := by
  simp [smallEtalePushforwardCompExtensionByZeroIso]

variable [Etale u] [IsClosedImmersion i']

omit [HasZeroMorphisms A] in
/-- The unit `F ⟶ j_* j^* F` pulled back to `V` agrees, up to étale base change on
`(V \ Z, V, X \ Z, X)`, with the unit `u^* F ⟶ j'_* j'^* (u^* F)`. -/
private lemma smallEtalePullback_map_unit_comp_baseChange
    (hpre : u ⁻¹' Set.range i = Set.range i') (F : Sheaf (smallEtaleTopology X) A) :
    let j := i.closedComplOpens.ι; let j' := i'.closedComplOpens.ι
    let u' := i.closedComplOpensRestrict u i' hpre
    let sq : IsPullback j' u' u j := i.isPullback_closedComplOpensRestrict u i' hpre
    have : Etale (u' ≫ j) := sq.w ▸ inferInstance; have : Etale u' := Etale.of_comp u' j
    (u.smallEtalePullback A).map ((j.smallEtaleAdjunction A).unit.app F) ≫
        (smallEtalePushforwardCompPullbackIsoOfIsPullback sq A).hom.app
          ((j.smallEtalePullback A).obj F) ≫
        (j'.smallEtalePushforward A).map
          ((j.smallEtalePullbackSquareIso u j' u' A sq.w).inv.app F) =
      (j'.smallEtaleAdjunction A).unit.app ((u.smallEtalePullback A).obj F) := by
  let j := i.closedComplOpens.ι; let j' := i'.closedComplOpens.ι
  let u' := i.closedComplOpensRestrict u i' hpre
  have sq : IsPullback j' u' u j := i.isPullback_closedComplOpensRestrict u i' hpre
  have : Etale (u' ≫ j) := sq.w ▸ inferInstance; have : Etale u' := Etale.of_comp u' j
  let σ := j.smallEtalePullbackSquareIso u j' u' A sq.w
  apply ((j'.smallEtaleAdjunction A).homEquiv _ _).symm.injective
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [Adjunction.homEquiv_symm_unit, Adjunction.homEquiv_symm_apply, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc]
  have hε := (j'.smallEtaleAdjunction A).counit.naturality (σ.inv.app F)
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hε ⊢
  rw [hε, smallEtalePushforwardCompPullbackIsoOfIsPullback_hom_eq sq A,
    smallEtalePushforwardBaseChangeMap_counit_app_assoc]
  have hσ := σ.hom.naturality ((j.smallEtaleAdjunction A).unit.app F)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hσ
  rw [reassoc_of% hσ, ← Functor.map_comp_assoc,
    (j.smallEtaleAdjunction A).left_triangle_components, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id_app]
  -- Both sides are `𝟙 ((j'.smallEtalePullback A).obj ((u.smallEtalePullback A).obj F))`,
  -- differing only in the `Functor.comp_obj` wrapper on the left.
  rfl

private noncomputable def smallEtaleSupportedSubsheafCompPullbackArr
    (hpre : u ⁻¹' Set.range i = Set.range i') (F : Sheaf (smallEtaleTopology X) A) :
    Arrow.mk ((u.smallEtalePullback A).map
        ((i.closedComplOpens.ι.smallEtaleAdjunction A).unit.app F)) ≅
      Arrow.mk ((i'.closedComplOpens.ι.smallEtaleAdjunction A).unit.app
        ((u.smallEtalePullback A).obj F)) :=
  let j := i.closedComplOpens.ι; let j' := i'.closedComplOpens.ι
  let u' := i.closedComplOpensRestrict u i' hpre
  have sq : IsPullback j' u' u j := i.isPullback_closedComplOpensRestrict u i' hpre
  have : Etale (u' ≫ j) := sq.w ▸ inferInstance; have : Etale u' := Etale.of_comp u' j
  let Φ := (smallEtalePushforwardCompPullbackIsoOfIsPullback sq A).app
      ((j.smallEtalePullback A).obj F) ≪≫
    (j'.smallEtalePushforward A).mapIso
      ((j.smallEtalePullbackSquareIso u j' u' A sq.w).symm.app F)
  Arrow.isoMk (Iso.refl _) Φ
    (by simpa [Φ] using (i.smallEtalePullback_map_unit_comp_baseChange u i' A hpre F).symm)

private noncomputable def smallEtaleSupportedSubsheafCompPullbackIsoObj
    (hpre : u ⁻¹' Set.range i = Set.range i') [HasEqualizers A]
    (F : Sheaf (smallEtaleTopology X) A) :
    (u.smallEtalePullback A).obj ((i.smallEtaleSupportedSubsheaf A).obj F) ≅
      (i'.smallEtaleSupportedSubsheaf A).obj ((u.smallEtalePullback A).obj F) :=
  KernelFork.mapIsoOfIsLimit
    ((KernelFork.ofι _ (kernel.condition
      ((i.closedComplOpens.ι.smallEtaleAdjunction A).unit.app F))).mapIsLimit
      (kernelIsKernel _) (u.smallEtalePullback A))
    (limit.isLimit (parallelPair ((i'.closedComplOpens.ι.smallEtaleAdjunction A).unit.app
      ((u.smallEtalePullback A).obj F)) 0))
    (i.smallEtaleSupportedSubsheafCompPullbackArr u i' A hpre F)

private lemma smallEtaleSupportedSubsheafCompPullbackIsoObj_hom_comp_ι_app
    (hpre : u ⁻¹' Set.range i = Set.range i') [HasEqualizers A]
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.smallEtaleSupportedSubsheafCompPullbackIsoObj u i' A hpre F).hom ≫
        (i'.smallEtaleSupportedSubsheafι A).app ((u.smallEtalePullback A).obj F) =
      (u.smallEtalePullback A).map ((i.smallEtaleSupportedSubsheafι A).app F) := by
  simpa [smallEtaleSupportedSubsheafCompPullbackIsoObj, smallEtaleSupportedSubsheafCompPullbackArr,
    smallEtaleSupportedSubsheaf, smallEtaleSupportedSubsheafι] using
    KernelFork.mapOfIsLimit_ι
      (kf := (KernelFork.ofι _ (kernel.condition
        ((i.closedComplOpens.ι.smallEtaleAdjunction A).unit.app F))).map (u.smallEtalePullback A))
      (limit.isLimit (parallelPair ((i'.closedComplOpens.ι.smallEtaleAdjunction A).unit.app
        ((u.smallEtalePullback A).obj F)) 0))
      (i.smallEtaleSupportedSubsheafCompPullbackArr u i' A hpre F).hom

/-- **Excision for sections with support**: pulling back `Γ_Z F` along an étale neighbourhood
`u : V ⟶ X` of `Z` with `u ⁻¹' Set.range i = Set.range i'` yields `Γ_{Z, V} (u^* F)`. -/
noncomputable def smallEtaleSupportedSubsheafCompPullbackIso
    (hpre : u ⁻¹' Set.range i = Set.range i') [HasEqualizers A] :
    i.smallEtaleSupportedSubsheaf A ⋙ u.smallEtalePullback A ≅
      u.smallEtalePullback A ⋙ i'.smallEtaleSupportedSubsheaf A := by
  refine NatIso.ofComponents (i.smallEtaleSupportedSubsheafCompPullbackIsoObj u i' A hpre)
    fun {F G} φ ↦ ?_
  have he := i.smallEtaleSupportedSubsheafCompPullbackIsoObj_hom_comp_ι_app u i' A hpre
  rw [← cancel_mono ((i'.smallEtaleSupportedSubsheafι A).app ((u.smallEtalePullback A).obj G)),
    Category.assoc, Category.assoc]
  dsimp only [Functor.comp_map]
  rw [(i'.smallEtaleSupportedSubsheafι A).naturality, reassoc_of% he, he, ← Functor.map_comp,
    (i.smallEtaleSupportedSubsheafι A).naturality]
  exact (u.smallEtalePullback A).map_comp _ _

/-- The excision isomorphism `u^* Γ_Z F ≅ Γ_{Z, V} (u^* F)` is compatible with the inclusions
into `u^* F`. -/
@[reassoc (attr := simp)]
lemma smallEtaleSupportedSubsheafCompPullbackIso_hom_app_comp_ι_app
    (hpre : u ⁻¹' Set.range i = Set.range i') [HasEqualizers A]
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.smallEtaleSupportedSubsheafCompPullbackIso u i' A hpre).hom.app F ≫
        (i'.smallEtaleSupportedSubsheafι A).app ((u.smallEtalePullback A).obj F) =
      (u.smallEtalePullback A).map ((i.smallEtaleSupportedSubsheafι A).app F) :=
  i.smallEtaleSupportedSubsheafCompPullbackIsoObj_hom_comp_ι_app u i' A hpre F

/-- The excision isomorphism `i^! ≅ i'^! ∘ u^*` when `u ⁻¹' Set.range i = Set.range i'`. -/
private noncomputable def smallEtaleUpperShriekExcisionIsoOfPreimageEq
    (h : i' ≫ u = i) (hpre : u ⁻¹' Set.range i = Set.range i') [HasEqualizers A]
    [(i.smallEtalePushforward A).IsRightAdjoint] [(i'.smallEtalePushforward A).IsRightAdjoint] :
    i.smallEtaleUpperShriek A ≅ u.smallEtalePullback A ⋙ i'.smallEtaleUpperShriek A :=
  have : ((i' ≫ u).smallEtalePushforward A).IsRightAdjoint :=
    i'.isRightAdjoint_smallEtalePushforward_comp u A
  Functor.isoWhiskerLeft (i.smallEtaleSupportedSubsheaf A)
      (smallEtalePullbackCongr h.symm A ≪≫ i'.smallEtalePullbackComp u A) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (i.smallEtaleSupportedSubsheafCompPullbackIso u i' A hpre)
      (i'.smallEtalePullback A) ≪≫
    Functor.associator _ _ _

private lemma smallEtaleUpperShriekExcisionIsoOfPreimageEq_hom_app_comp_map_ι_app
    (h : i' ≫ u = i) (hpre : u ⁻¹' Set.range i = Set.range i')
    [HasEqualizers A] [(i.smallEtalePushforward A).IsRightAdjoint]
    [(i'.smallEtalePushforward A).IsRightAdjoint] (F : Sheaf (smallEtaleTopology X) A) :
    have : ((i' ≫ u).smallEtalePushforward A).IsRightAdjoint :=
      i'.isRightAdjoint_smallEtalePushforward_comp u A
    (i.smallEtaleUpperShriekExcisionIsoOfPreimageEq u i' A h hpre).hom.app F ≫
        (i'.smallEtalePullback A).map
          ((i'.smallEtaleSupportedSubsheafι A).app ((u.smallEtalePullback A).obj F)) =
      (i.smallEtalePullback A).map ((i.smallEtaleSupportedSubsheafι A).app F) ≫
        (smallEtalePullbackCongr h.symm A ≪≫ i'.smallEtalePullbackComp u A).hom.app F := by
  have := i'.isRightAdjoint_smallEtalePushforward_comp u A
  simp only [smallEtaleUpperShriekExcisionIsoOfPreimageEq, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Category.id_comp, Category.comp_id, Category.assoc, ← Functor.map_comp,
    smallEtaleSupportedSubsheafCompPullbackIso_hom_app_comp_ι_app]
  simp

/-- For an étale morphism `u : V ⟶ X` and closed immersions `i : Z ⟶ X` and `i' : Z ⟶ V` with
`i' ≫ u = i`, the open subscheme `V \ (u⁻¹(Z) \ i'(Z))` of `V` contains `i'(Z)` and has
`u⁻¹(Z)` equal to `i'(Z)` inside it. -/
private noncomputable def excisionNeighborhood (h : i' ≫ u = i) : V.Opens :=
  ⟨((u ⁻¹' Set.range i) \ Set.range i')ᶜ, by
    let s : Z ⟶ pullback u i := pullback.lift i' (𝟙 Z) (h.trans (Category.id_comp i).symm)
    have : IsOpenImmersion s := s.isOpenImmersion_of_comp_eq_id (pullback.lift_snd _ _ _)
    have hclosed : IsClosed (pullback.fst u i '' (Set.range s)ᶜ) :=
      (pullback.fst u i).isClosedEmbedding.isClosedMap _
        s.isOpenEmbedding.isOpen_range.isClosed_compl
    have heq : pullback.fst u i '' (Set.range s)ᶜ = (u ⁻¹' Set.range i) \ Set.range i' := by
      ext v
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_range, Set.mem_sdiff, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨pullback.snd u i w, by
            rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]⟩,
          fun ⟨z, hz⟩ ↦ hw ⟨z, (pullback.fst u i).isClosedEmbedding.injective
            (by rw [← Scheme.Hom.comp_apply, pullback.lift_fst, hz])⟩⟩
      · rintro ⟨⟨z, hz⟩, hnot⟩
        obtain ⟨w, rfl⟩ := (Scheme.Pullback.range_fst u i).symm.subset ⟨z, hz⟩
        exact ⟨w, fun ⟨z', hz'⟩ ↦ hnot ⟨z', by rw [← hz', ← Scheme.Hom.comp_apply,
          pullback.lift_fst]⟩, rfl⟩
    exact (heq ▸ hclosed).isOpen_compl⟩

private noncomputable def excisionLift (h : i' ≫ u = i) :
    Z ⟶ (i.excisionNeighborhood u i' h).toScheme :=
  IsOpenImmersion.lift _ i' <| by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; simp [excisionNeighborhood]

omit [IsClosedImmersion i'] in
private lemma excisionLift_comp (h : i' ≫ u = i) :
    i.excisionLift u i' h ≫ (i.excisionNeighborhood u i' h).ι = i' :=
  IsOpenImmersion.lift_fac _ _ _

private instance isClosedImmersion_excisionLift (h : i' ≫ u = i) :
    IsClosedImmersion (i.excisionLift u i' h) := by
  have : IsClosedImmersion (i.excisionLift u i' h ≫ (i.excisionNeighborhood u i' h).ι) := by
    rw [i.excisionLift_comp u i' h]; infer_instance
  exact IsClosedImmersion.of_comp (i.excisionLift u i' h) (i.excisionNeighborhood u i' h).ι

omit [IsClosedImmersion i'] in
private lemma preimage_range_excisionNeighborhood (h : i' ≫ u = i) :
    ((i.excisionNeighborhood u i' h).ι ≫ u) ⁻¹' Set.range i =
      Set.range (i.excisionLift u i' h) := by
  let V' := i.excisionNeighborhood u i' h; have hi'' := i.excisionLift_comp u i' h
  ext v; simp only [Set.mem_preimage, Set.mem_range, Scheme.Hom.comp_apply]
  constructor
  · intro hv
    have hv' : V'.ι v ∈ V' := V'.range_ι.subset (Set.mem_range_self v)
    obtain ⟨z, hz⟩ : V'.ι v ∈ Set.range i' := by by_contra hnot; exact hv' ⟨hv, hnot⟩
    exact ⟨z, V'.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hi'', hz])⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by rw [← Scheme.Hom.comp_apply _ V'.ι, hi'', ← Scheme.Hom.comp_apply, h]⟩

/-- **Étale excision for `i^!`**: if a closed immersion `i : Z ⟶ X` factors as `i' ≫ u` through
an étale morphism `u : V ⟶ X` and a closed immersion `i' : Z ⟶ V`, then `i^! ≅ i'^! ∘ u^*`. -/
noncomputable def smallEtaleUpperShriekExcisionIso (h : i' ≫ u = i)
    [HasEqualizers A] [(i.smallEtalePushforward A).IsRightAdjoint]
    [(i'.smallEtalePushforward A).IsRightAdjoint] :
    i.smallEtaleUpperShriek A ≅ u.smallEtalePullback A ⋙ i'.smallEtaleUpperShriek A :=
  let V' := i.excisionNeighborhood u i' h; let i'' := i.excisionLift u i' h
  have hi'' := i.excisionLift_comp u i' h
  have hu' : i'' ≫ (V'.ι ≫ u) = i := (Category.assoc _ _ _).symm.trans (hi''.symm ▸ h)
  have := V'.ι.isRightAdjoint_smallEtalePushforward_of_comp_etale_mono i'' i' hi'' A
  i.smallEtaleUpperShriekExcisionIsoOfPreimageEq (V'.ι ≫ u) i'' A hu'
      (i.preimage_range_excisionNeighborhood u i' h) ≪≫
    Functor.isoWhiskerRight (V'.ι.smallEtalePullbackComp u A) (i''.smallEtaleUpperShriek A) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (u.smallEtalePullback A)
      (i'.smallEtaleUpperShriekExcisionIsoOfPreimageEq V'.ι i'' A hi''
        (i'.preimage_range_eq_of_isOpenImmersion V'.ι i'' hi'')).symm

private lemma smallEtaleUpperShriekExcisionIso_hom_app (h : i' ≫ u = i)
    [HasEqualizers A] [(i.smallEtalePushforward A).IsRightAdjoint]
    [(i'.smallEtalePushforward A).IsRightAdjoint] (F : Sheaf (smallEtaleTopology X) A) :
    let V' := i.excisionNeighborhood u i' h; let i'' := i.excisionLift u i' h
    have hi'' := i.excisionLift_comp u i' h
    have hu' : i'' ≫ (V'.ι ≫ u) = i := (Category.assoc _ _ _).symm.trans (hi''.symm ▸ h)
    have := V'.ι.isRightAdjoint_smallEtalePushforward_of_comp_etale_mono i'' i' hi'' A
    (i.smallEtaleUpperShriekExcisionIso u i' A h).hom.app F =
      (i.smallEtaleUpperShriekExcisionIsoOfPreimageEq (V'.ι ≫ u) i'' A hu'
        (i.preimage_range_excisionNeighborhood u i' h)).hom.app F ≫
      (i''.smallEtaleUpperShriek A).map ((V'.ι.smallEtalePullbackComp u A).hom.app F) ≫
      (i'.smallEtaleUpperShriekExcisionIsoOfPreimageEq V'.ι i'' A hi''
        (i'.preimage_range_eq_of_isOpenImmersion V'.ι i'' hi'')).inv.app
          ((u.smallEtalePullback A).obj F) := by
  simp [smallEtaleUpperShriekExcisionIso]

/-- The étale excision isomorphism `i^! F ≅ i'^! (u^* F)` is compatible with the inclusions
`Γ_Z F ⟶ F` and `Γ_{Z, V} (u^* F) ⟶ u^* F`. -/
@[reassoc]
lemma smallEtaleUpperShriekExcisionIso_hom_app_comp_map_ι_app
    (h : i' ≫ u = i) [HasEqualizers A] [(i.smallEtalePushforward A).IsRightAdjoint]
    [(i'.smallEtalePushforward A).IsRightAdjoint] (F : Sheaf (smallEtaleTopology X) A) :
    have : ((i' ≫ u).smallEtalePushforward A).IsRightAdjoint :=
      i'.isRightAdjoint_smallEtalePushforward_comp u A
    (i.smallEtaleUpperShriekExcisionIso u i' A h).hom.app F ≫
        (i'.smallEtalePullback A).map
          ((i'.smallEtaleSupportedSubsheafι A).app ((u.smallEtalePullback A).obj F)) =
      (i.smallEtalePullback A).map ((i.smallEtaleSupportedSubsheafι A).app F) ≫
        (smallEtalePullbackCongr h.symm A ≪≫ i'.smallEtalePullbackComp u A).hom.app F := by
  let V' := i.excisionNeighborhood u i' h; let i'' := i.excisionLift u i' h
  have hi'' := i.excisionLift_comp u i' h
  have hu' : i'' ≫ (V'.ι ≫ u) = i := (Category.assoc _ _ _).symm.trans (hi''.symm ▸ h)
  have := V'.ι.isRightAdjoint_smallEtalePushforward_of_comp_etale_mono i'' i' hi'' A
  have := i'.isRightAdjoint_smallEtalePushforward_comp u A
  have := i''.isRightAdjoint_smallEtalePushforward_comp V'.ι A
  have := i''.isRightAdjoint_smallEtalePushforward_comp (V'.ι ≫ u) A
  let c₁ := smallEtalePullbackCongr hi''.symm A ≪≫ i''.smallEtalePullbackComp V'.ι A
  apply (cancel_mono (c₁.hom.app ((u.smallEtalePullback A).obj F))).1
  have h₁' : (i'.smallEtaleUpperShriekExcisionIsoOfPreimageEq V'.ι i'' A hi''
      (i'.preimage_range_eq_of_isOpenImmersion V'.ι i'' hi'')).inv.app
        ((u.smallEtalePullback A).obj F) ≫
      (i'.smallEtalePullback A).map
        ((i'.smallEtaleSupportedSubsheafι A).app ((u.smallEtalePullback A).obj F)) ≫
      c₁.hom.app ((u.smallEtalePullback A).obj F) =
      (i''.smallEtalePullback A).map ((i''.smallEtaleSupportedSubsheafι A).app
        ((V'.ι.smallEtalePullback A).obj ((u.smallEtalePullback A).obj F))) := by
    rw [← i'.smallEtaleUpperShriekExcisionIsoOfPreimageEq_hom_app_comp_map_ι_app V'.ι i'' A hi''
      (i'.preimage_range_eq_of_isOpenImmersion V'.ι i'' hi'') ((u.smallEtalePullback A).obj F),
      Iso.inv_hom_id_app_assoc]
  have h₂ := i.smallEtaleUpperShriekExcisionIsoOfPreimageEq_hom_app_comp_map_ι_app (V'.ι ≫ u) i'' A
    hu' (i.preimage_range_excisionNeighborhood u i' h) F
  have hnat := (i''.smallEtaleSupportedSubsheafι A).naturality
    ((V'.ι.smallEtalePullbackComp u A).hom.app F)
  dsimp only [Functor.comp_obj, Functor.id_map] at hnat
  have hassoc := smallEtalePullbackComp_assoc_hom_app A i'' V'.ι u i' (V'.ι ≫ u) i
    hi''.symm rfl h.symm hu'.symm F
  simp only [smallEtalePullbackCongr_refl, Iso.refl_trans] at hassoc
  rw [i.smallEtaleUpperShriekExcisionIso_hom_app u i' A h F]; simp only [Category.assoc]
  rw [h₁']; dsimp only [smallEtaleUpperShriek, Functor.comp_map]
  rw [← Functor.map_comp, hnat, Functor.map_comp, reassoc_of% h₂, hassoc]

end Excision

section Degenerate

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  (A : Type*) [Category* A] [HasZeroMorphisms A] [HasEqualizers A]

/-- If `Z` is empty, `Γ_Z F = 0` for every étale sheaf `F` on `X`. -/
theorem isZero_smallEtaleSupportedSubsheaf_obj_of_isEmpty [IsEmpty Z]
    (F : Sheaf (smallEtaleTopology X) A) :
    IsZero ((i.smallEtaleSupportedSubsheaf A).obj F) := by
  let j := i.closedComplOpens.ι
  have htop : Set.range i ∪ Set.range j = Set.univ := i.isCompl_range_closedComplOpens.sup_eq_top
  have : Surjective j := ⟨Set.range_eq_univ.1 (by simpa [Set.range_eq_empty] using htop)⟩
  have : IsIso j := (isIso_iff_isOpenImmersion_and_surjective j).2 ⟨inferInstance, this⟩
  exact IsZero.of_mono_eq_zero ((i.smallEtaleSupportedSubsheafι A).app F)
    ((cancel_mono ((j.smallEtaleAdjunction A).unit.app F)).1
      (by rw [i.smallEtaleSupportedSubsheafι_app_comp_closedComplOpens_unit, zero_comp]))

end Degenerate

section Thickening

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsThickening i]
  (A : Type*) [Category* A] [HasZeroMorphisms A] [HasEqualizers A]

/-- If `i : Z ⟶ X` is a thickening (for instance `Z_red ⟶ Z` or `X ⟶ X`), then every sheaf is
supported on `Z` and the inclusion `Γ_Z F ⟶ F` is an isomorphism. -/
instance isIso_smallEtaleSupportedSubsheafι_app_of_isThickening
    (F : Sheaf (smallEtaleTopology X) A) :
    IsIso ((i.smallEtaleSupportedSubsheafι A).app F) := by
  let j := i.closedComplOpens.ι
  have : IsEmpty i.closedComplOpens.toScheme := ⟨fun x ↦
    i.isCompl_range_closedComplOpens.disjoint.le_bot
      ⟨i.surjective.range_eq ▸ Set.mem_univ _, Set.mem_range_self x⟩⟩
  have hunit : (j.smallEtaleAdjunction A).unit.app F = 0 :=
    ((j.smallEtalePushforward A).map_isZero
      (isZero_sheaf_smallEtaleTopology_of_isEmpty _)).eq_of_tgt _ _
  exact KernelFork.IsLimit.isIso_ι
    (KernelFork.ofι ((i.smallEtaleSupportedSubsheafι A).app F)
      (i.smallEtaleSupportedSubsheafι_app_comp_unit A j
        i.isCompl_range_closedComplOpens.disjoint F))
    (i.isLimitKernelForkSmallEtaleSupportedSubsheafι A j i.isCompl_range_closedComplOpens F) hunit

/-- **Thickening invariance for `i^!`**: for a thickening `i : Z ⟶ X`, `i^! ≅ i^*`. -/
noncomputable def smallEtaleUpperShriekIsoPullbackOfIsThickening :
    i.smallEtaleUpperShriek A ≅ i.smallEtalePullback A :=
  have : IsIso (i.smallEtaleSupportedSubsheafι A) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun _ ↦ inferInstance
  Functor.isoWhiskerRight (asIso (i.smallEtaleSupportedSubsheafι A)) (i.smallEtalePullback A) ≪≫
    Functor.leftUnitor _

/-- On components, the thickening isomorphism `i^! F ≅ i^* F` is `i^*` applied to the inclusion
`Γ_Z F ⟶ F`. -/
@[simp]
lemma smallEtaleUpperShriekIsoPullbackOfIsThickening_hom_app
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.smallEtaleUpperShriekIsoPullbackOfIsThickening A).hom.app F =
      (i.smallEtalePullback A).map ((i.smallEtaleSupportedSubsheafι A).app F) := by
  simp [smallEtaleUpperShriekIsoPullbackOfIsThickening]

end Thickening

end AlgebraicGeometry.Scheme.Hom
