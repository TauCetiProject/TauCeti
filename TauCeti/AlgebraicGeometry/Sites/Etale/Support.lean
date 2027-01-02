/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Sites.Limits
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.AlgebraicGeometry.Sites.Etale.OpenClosed
public import TauCeti.CategoryTheory.Recollement.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.BaseChange
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Conservative
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Sheaves
import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance.Thickening
import TauCeti.CategoryTheory.Adjunction.IsZero
import TauCeti.CategoryTheory.Adjunction.Unique
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.CategoryTheory.Sites.Continuous

/-!
# Sections with support and exceptional inverse image on the small étale site

Let `i : Z ⟶ X` be a closed immersion of schemes and let `U = X \ Z` be its canonical open
complement, with open immersion `j : U ⟶ X`.

For any étale monomorphism `j : U ⟶ X` (in particular an open immersion) and any coefficient
category `A`, the direct image `j_*` on small étale sheaves is fully faithful: the counit
`j^* j_* ⟶ 𝟭` of `j^* ⊣ j_*` is an isomorphism
(`AlgebraicGeometry.Scheme.Hom.isIso_smallEtaleAdjunction_counit_of_etale_mono`,
`AlgebraicGeometry.Scheme.Hom.fullyFaithfulSmallEtalePushforwardOfEtaleMono`).
For composable étale morphisms, extension by zero satisfies `(j₁ ≫ j₂)_! ≅ j₂! ∘ j₁!`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleExtensionByZeroComp`).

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

From the adjunction `i_* ⊣ i^!` we deduce:
* **Independence of the open complement**: for every open immersion `j : U ⟶ X` with
  `IsCompl (Set.range i) (Set.range j)`, `0 ⟶ i_* i^! F ⟶ F ⟶ j_* j^* F` is a kernel
  (`isLimitKernelForkSmallEtalePushforwardUpperShriekAdjunctionCounit`).
* **Nested supports**: `(i' ≫ i)^! ≅ i'^! ∘ i^!` (`smallEtaleUpperShriekComp`).
* **Open excision**: if `i = i' ≫ u` for an open immersion `u : V ⟶ X`, then `u_! ∘ i'_* ≅ i_*`
  (`smallEtalePushforwardCompExtensionByZeroIso`) and `i^! ≅ i'^! ∘ u^*`
  (`smallEtaleUpperShriekExcisionIso`).
* **Thickening invariance**: for a thickening `i`, `i^! ≅ i^*`
  (`smallEtaleUpperShriekIsoPullbackOfIsThickening`), and `Γ_Z` depends only on the underlying
  closed subset `Set.range i` (`smallEtaleSupportedSubsheafIsoOfRangeEq`).

## References

* The Stacks Project, Section 59.46 (tag 04E1) and Section 59.79 (tag 03S9).
* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé XVII, §5.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

section EtaleLimits

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

/-- Inverse image along an étale morphism preserves all limits that exist in `A`, because it
identifies with the pushforward along the continuous functor `j.smallEtaleMap`. -/
instance preservesLimitsOfShape_smallEtalePullback_of_etale (A : Type*) [Category* A]
    (J : Type*) [Category* J] [HasLimitsOfShape J A] :
    PreservesLimitsOfShape J (j.smallEtalePullback A) :=
  preservesLimitsOfShape_of_natIso (j.smallEtalePullbackIsoMapPushforward A).symm

end EtaleLimits

section EtaleMonoPushforward

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j] [Mono j]

/-- **The counit `j^* j_* ⟶ 𝟭` is an isomorphism** for an étale monomorphism `j` (for instance an
open immersion) and any coefficient category `A`. -/
instance isIso_smallEtaleAdjunction_counit_of_etale_mono (A : Type*) [Category* A] :
    IsIso (j.smallEtaleAdjunction A).counit := by
  let adj := j.smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous (E := A)
    (smallEtaleTopology U) (smallEtaleTopology X)
  have : IsIso j.smallEtaleMapBaseChangeAdj.unit := by
    rw [← j.smallEtaleMapCompSmallEtaleBaseChangeIso_inv]
    infer_instance
  have : IsIso j.smallEtaleMapBaseChangeAdj.op.counit :=
    inferInstanceAs (IsIso (NatTrans.op j.smallEtaleMapBaseChangeAdj.unit))
  have : IsIso (j.smallEtaleMapBaseChangeAdj.op.whiskerLeft A).counit :=
    (NatTrans.isIso_iff_isIso_app _).2 fun P ↦ by
      dsimp [Adjunction.whiskerLeft]
      infer_instance
  have : IsIso adj.counit := (NatTrans.isIso_iff_isIso_app _).2 fun F ↦ by
    have : IsIso ((sheafToPresheaf (smallEtaleTopology U) A).map (adj.counit.app F)) :=
      inferInstanceAs (IsIso ((j.smallEtaleMapBaseChangeAdj.op.whiskerLeft A).counit.app F.obj))
    exact isIso_of_reflects_iso _ (sheafToPresheaf (smallEtaleTopology U) A)
  rw [← Adjunction.leftAdjointUniq_hom_counit (j.smallEtaleAdjunction A) adj]
  infer_instance

/-- **Direct image along an étale monomorphism is fully faithful** on small étale sheaves, with
values in any category `A`. -/
noncomputable def fullyFaithfulSmallEtalePushforwardOfEtaleMono (A : Type*) [Category* A] :
    (j.smallEtalePushforward A).FullyFaithful :=
  (j.smallEtaleAdjunction A).fullyFaithfulROfIsIsoCounit

instance full_smallEtalePushforward_of_etale_mono (A : Type*) [Category* A] :
    (j.smallEtalePushforward A).Full :=
  (j.fullyFaithfulSmallEtalePushforwardOfEtaleMono A).full

instance faithful_smallEtalePushforward_of_etale_mono (A : Type*) [Category* A] :
    (j.smallEtalePushforward A).Faithful :=
  (j.fullyFaithfulSmallEtalePushforwardOfEtaleMono A).faithful

/-- For an étale monomorphism `j`, restricting a direct image back to `U` recovers the sheaf:
`j^* j_* ≅ 𝟭`. -/
noncomputable def smallEtalePushforwardCompSmallEtalePullbackIso (A : Type*) [Category* A] :
    j.smallEtalePushforward A ⋙ j.smallEtalePullback A ≅ 𝟭 _ :=
  asIso (j.smallEtaleAdjunction A).counit

end EtaleMonoPushforward

section ExtensionByZeroComp

variable {U V X : Scheme.{u}} (j₁ : U ⟶ V) (j₂ : V ⟶ X) [Etale j₁] [Etale j₂]
  (A : Type*) [Category* A]
  [(j₁.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
    (smallEtaleTopology V)).IsRightAdjoint]
  [(j₂.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology V)
    (smallEtaleTopology X)).IsRightAdjoint]
  [((j₁ ≫ j₂).smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology U)
    (smallEtaleTopology X)).IsRightAdjoint]

/-- **Composition of extension by zero**: for composable étale morphisms `j₁ : U ⟶ V` and
`j₂ : V ⟶ X`, `(j₁ ≫ j₂)_! ≅ j₂! ∘ j₁!`, as the left-adjoint mate of
`(j₁ ≫ j₂)^* ≅ j₁^* ∘ j₂^*`. -/
noncomputable def smallEtaleExtensionByZeroComp :
    (j₁ ≫ j₂).smallEtaleExtensionByZero A ≅
      j₁.smallEtaleExtensionByZero A ⋙ j₂.smallEtaleExtensionByZero A :=
  ((j₁ ≫ j₂).smallEtaleExtensionByZeroAdjunction A).leftAdjointUniq
    (((j₁.smallEtaleExtensionByZeroAdjunction A).comp
      (j₂.smallEtaleExtensionByZeroAdjunction A)).ofNatIsoRight
      (j₁.smallEtalePullbackComp j₂ A).symm)

end ExtensionByZeroComp

section SupportedSubsheaf

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The canonical open complement `X \ Z` of a closed immersion `i : Z ⟶ X`. -/
private def closedComplOpens : X.Opens :=
  ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

private lemma isCompl_range_closedComplOpens :
    IsCompl (Set.range i) (Set.range (closedComplOpens i).ι) := by
  rw [Scheme.Opens.range_ι]
  exact isCompl_compl

variable (A : Type*) [Category* A] [HasZeroMorphisms A] [HasEqualizers A]

/-- **Sections supported on a closed subscheme**: `Γ_Z F` is the kernel of the unit
`F ⟶ j_* j^* F` for the canonical open complement `j : X \ Z ⟶ X` of the closed immersion
`i : Z ⟶ X`. -/
noncomputable def smallEtaleSupportedSubsheaf :
    Sheaf (smallEtaleTopology X) A ⥤ Sheaf (smallEtaleTopology X) A where
  obj F := kernel (((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F)
  map {F G} φ := kernel.map _ _ φ
    (((closedComplOpens i).ι.smallEtalePushforward A).map
      (((closedComplOpens i).ι.smallEtalePullback A).map φ))
    ((((closedComplOpens i).ι.smallEtaleAdjunction A).unit.naturality φ).symm)
  map_id F := by
    apply equalizer.hom_ext
    simp
  map_comp φ ψ := by
    apply equalizer.hom_ext
    simp

/-- The canonical inclusion `Γ_Z F ⟶ F` of the subsheaf of sections supported on `Z`. -/
noncomputable def smallEtaleSupportedSubsheafι :
    i.smallEtaleSupportedSubsheaf A ⟶ 𝟭 (Sheaf (smallEtaleTopology X) A) where
  app F := kernel.ι (((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F)
  naturality _ _ _ := kernel.lift_ι _ _ _

instance mono_smallEtaleSupportedSubsheafι_app (F : Sheaf (smallEtaleTopology X) A) :
    Mono ((i.smallEtaleSupportedSubsheafι A).app F) :=
  inferInstanceAs (Mono (kernel.ι _))

private lemma smallEtaleSupportedSubsheafι_app_comp_closedComplOpens_unit
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.smallEtaleSupportedSubsheafι A).app F ≫
      ((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F = 0 :=
  kernel.condition _

private theorem isZero_closedComplOpens_smallEtalePullback_smallEtaleSupportedSubsheaf_obj
    (F : Sheaf (smallEtaleTopology X) A) :
    IsZero ((((closedComplOpens i).ι).smallEtalePullback A).obj
      ((i.smallEtaleSupportedSubsheaf A).obj F)) := by
  have hzero : ((closedComplOpens i).ι.smallEtalePullback A).map
      ((i.smallEtaleSupportedSubsheafι A).app F) = 0 :=
    calc ((closedComplOpens i).ι.smallEtalePullback A).map
            ((i.smallEtaleSupportedSubsheafι A).app F)
        = ((closedComplOpens i).ι.smallEtalePullback A).map
              ((i.smallEtaleSupportedSubsheafι A).app F) ≫
            (((closedComplOpens i).ι.smallEtalePullback A).map
                (((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F) ≫
              ((closedComplOpens i).ι.smallEtaleAdjunction A).counit.app
                (((closedComplOpens i).ι.smallEtalePullback A).obj F)) := by
          dsimp only [Functor.id_obj]
          rw [((closedComplOpens i).ι.smallEtaleAdjunction A).left_triangle_components F,
            Category.comp_id]
      _ = ((closedComplOpens i).ι.smallEtalePullback A).map
              ((i.smallEtaleSupportedSubsheafι A).app F ≫
                ((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F) ≫ _ := by
          rw [Functor.map_comp, Category.assoc]
      _ = 0 := by
          rw [i.smallEtaleSupportedSubsheafι_app_comp_closedComplOpens_unit, Functor.map_zero,
            zero_comp]
  have hc : IsLimit (((closedComplOpens i).ι.smallEtalePullback A).mapCone
      (limit.cone (parallelPair (((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F) 0))) :=
    isLimitOfPreserves ((closedComplOpens i).ι.smallEtalePullback A) (limit.isLimit _)
  rw [IsZero.iff_id_eq_zero]
  refine hc.hom_ext fun k ↦ ?_
  have h0 : ((closedComplOpens i).ι.smallEtalePullback A).map ((limit.cone (parallelPair
      (((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F) 0)).π.app .zero) = 0 := hzero
  cases k with
  | zero =>
    change 𝟙 _ ≫ ((closedComplOpens i).ι.smallEtalePullback A).map ((limit.cone (parallelPair
        (((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F) 0)).π.app .zero) =
      0 ≫ _
    rw [Category.id_comp, zero_comp, h0]
  | one =>
    have hw := (limit.cone (parallelPair
      (((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F) 0)).w
      WalkingParallelPairHom.left
    change 𝟙 _ ≫ ((closedComplOpens i).ι.smallEtalePullback A).map ((limit.cone (parallelPair
        (((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F) 0)).π.app .one) =
      0 ≫ _
    rw [Category.id_comp, zero_comp, ← hw, Functor.map_comp, h0, zero_comp]

/-- Restricting `Γ_Z F` along any étale morphism `j : U ⟶ X` whose image is disjoint from `Z`
gives zero. -/
theorem isZero_smallEtalePullback_smallEtaleSupportedSubsheaf_obj {U : Scheme.{u}} (j : U ⟶ X)
    [Etale j] (hij : Disjoint (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology X) A) :
    IsZero ((j.smallEtalePullback A).obj ((i.smallEtaleSupportedSubsheaf A).obj F)) := by
  have hsub : Set.range j ⊆ Set.range (closedComplOpens i).ι := by
    rw [Scheme.Opens.range_ι]
    exact hij.symm.subset_compl_right
  let j' : U ⟶ (closedComplOpens i).toScheme := IsOpenImmersion.lift (closedComplOpens i).ι j hsub
  have hj' : j' ≫ (closedComplOpens i).ι = j :=
    IsOpenImmersion.lift_fac (closedComplOpens i).ι j hsub
  have : Etale (j' ≫ (closedComplOpens i).ι) := hj'.symm ▸ ‹Etale j›
  have : Etale j' := Etale.of_comp j' (closedComplOpens i).ι
  have hcomp : j.smallEtalePullback A ≅
      (closedComplOpens i).ι.smallEtalePullback A ⋙ j'.smallEtalePullback A :=
    smallEtalePullbackCongr hj'.symm A ≪≫ j'.smallEtalePullbackComp (closedComplOpens i).ι A
  exact ((j'.smallEtalePullback A).map_isZero
    (i.isZero_closedComplOpens_smallEtalePullback_smallEtaleSupportedSubsheaf_obj A F)).of_iso
      (hcomp.app _)

/-- For any étale morphism `j : U ⟶ X` whose image is disjoint from `Z`,
`Γ_Z F ⟶ F ⟶ j_* j^* F` is zero. -/
@[reassoc]
lemma smallEtaleSupportedSubsheafι_app_comp_unit {U : Scheme.{u}} (j : U ⟶ X)
    [Etale j] (hij : Disjoint (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.smallEtaleSupportedSubsheafι A).app F ≫ (j.smallEtaleAdjunction A).unit.app F = 0 :=
  (j.smallEtaleAdjunction A).eq_zero_of_isZero_left_obj
    (i.isZero_smallEtalePullback_smallEtaleSupportedSubsheaf_obj A j hij F) _

/-- For any open immersion `j : U ⟶ X` complementary to `i`, `Γ_Z F ⟶ F` is the kernel of
`F ⟶ j_* j^* F`, showing that `Γ_Z` is independent of the choice of open complement. -/
noncomputable def isLimitKernelForkSmallEtaleSupportedSubsheafι {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (hij : IsCompl (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology X) A) :
    IsLimit (KernelFork.ofι ((i.smallEtaleSupportedSubsheafι A).app F)
      (i.smallEtaleSupportedSubsheafι_app_comp_unit A j hij.disjoint F)) := by
  have heq : Set.range (closedComplOpens i).ι = Set.range j := by
    rw [Scheme.Opens.range_ι]
    exact hij.symm.eq_compl.symm
  let e : (closedComplOpens i).toScheme ≅ U := IsOpenImmersion.isoOfRangeEq _ j heq
  have he : e.hom ≫ j = (closedComplOpens i).ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ j heq
  have hlift : ∀ {W : Sheaf (smallEtaleTopology X) A} (φ : W ⟶ F),
      φ ≫ (j.smallEtaleAdjunction A).unit.app F = 0 →
        φ ≫ ((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F = 0 := fun {W} φ hφ ↦ by
    have hjφ : (j.smallEtalePullback A).map φ = 0 :=
      calc (j.smallEtalePullback A).map φ
          = (j.smallEtalePullback A).map φ ≫
              ((j.smallEtalePullback A).map ((j.smallEtaleAdjunction A).unit.app F) ≫
                (j.smallEtaleAdjunction A).counit.app _) := by
            rw [(j.smallEtaleAdjunction A).left_triangle_components, Category.comp_id]
        _ = (j.smallEtalePullback A).map (φ ≫ (j.smallEtaleAdjunction A).unit.app F) ≫ _ := by
            rw [Functor.map_comp, Category.assoc]
        _ = 0 := by rw [hφ, Functor.map_zero, zero_comp]
    have hcomp : (closedComplOpens i).ι.smallEtalePullback A ≅
        j.smallEtalePullback A ⋙ e.hom.smallEtalePullback A :=
      smallEtalePullbackCongr he.symm A ≪≫ e.hom.smallEtalePullbackComp j A
    have hVφ : ((closedComplOpens i).ι.smallEtalePullback A).map φ = 0 := by
      rw [← cancel_mono (hcomp.hom.app F), hcomp.hom.naturality, Functor.comp_map, hjφ,
        Functor.map_zero, comp_zero, zero_comp]
    apply (((closedComplOpens i).ι.smallEtaleAdjunction A).homEquiv W
      (((closedComplOpens i).ι.smallEtalePullback A).obj F)).symm.injective
    rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply, Functor.map_comp,
      Category.assoc, ((closedComplOpens i).ι.smallEtaleAdjunction A).left_triangle_components,
      Category.comp_id, hVφ, Functor.map_zero, zero_comp]
  exact KernelFork.IsLimit.ofι _ _ (fun {W} φ hφ ↦ kernel.lift _ φ (hlift φ hφ))
    (fun {W} φ hφ ↦ kernel.lift_ι _ φ (hlift φ hφ))
    (fun {W} φ hφ m hm ↦ (cancel_mono (kernel.ι
      (((closedComplOpens i).ι.smallEtaleAdjunction A).unit.app F))).1
      (hm.trans (kernel.lift_ι _ φ (hlift φ hφ)).symm))

/-- Lifting a morphism `φ : G ⟶ F` killed by `F ⟶ j_* j^* F` to `Γ_Z F`. -/
noncomputable def smallEtaleSupportedSubsheafLift {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (hij : IsCompl (Set.range i) (Set.range j)) {G F : Sheaf (smallEtaleTopology X) A}
    (φ : G ⟶ F) (hφ : φ ≫ (j.smallEtaleAdjunction A).unit.app F = 0) :
    G ⟶ (i.smallEtaleSupportedSubsheaf A).obj F :=
  (KernelFork.IsLimit.lift' (i.isLimitKernelForkSmallEtaleSupportedSubsheafι A j hij F) φ hφ).val

@[reassoc (attr := simp)]
lemma smallEtaleSupportedSubsheafLift_comp_ι {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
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
  have hij₁ := isCompl_range_closedComplOpens i₁
  have hij₂ : IsCompl (Set.range i₂) (Set.range (closedComplOpens i₁).ι) := h ▸ hij₁
  let e (F : Sheaf (smallEtaleTopology X) A) :
      (i₁.smallEtaleSupportedSubsheaf A).obj F ≅ (i₂.smallEtaleSupportedSubsheaf A).obj F :=
    IsLimit.conePointUniqueUpToIso
      (i₁.isLimitKernelForkSmallEtaleSupportedSubsheafι A (closedComplOpens i₁).ι hij₁ F)
      (i₂.isLimitKernelForkSmallEtaleSupportedSubsheafι A (closedComplOpens i₁).ι hij₂ F)
  have he (F : Sheaf (smallEtaleTopology X) A) :
      (e F).hom ≫ (i₂.smallEtaleSupportedSubsheafι A).app F =
        (i₁.smallEtaleSupportedSubsheafι A).app F :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  refine NatIso.ofComponents e fun {F G} φ ↦ ?_
  rw [← cancel_mono ((i₂.smallEtaleSupportedSubsheafι A).app G), Category.assoc, Category.assoc,
    (i₂.smallEtaleSupportedSubsheafι A).naturality, reassoc_of% he, he,
    (i₁.smallEtaleSupportedSubsheafι A).naturality]

@[reassoc (attr := simp)]
lemma smallEtaleSupportedSubsheafIsoOfRangeEq_hom_comp_ι {Z₁ Z₂ : Scheme.{u}}
    (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h : Set.range i₁ = Set.range i₂) (F : Sheaf (smallEtaleTopology X) A) :
    (smallEtaleSupportedSubsheafIsoOfRangeEq A i₁ i₂ h).hom.app F ≫
        (i₂.smallEtaleSupportedSubsheafι A).app F =
      (i₁.smallEtaleSupportedSubsheafι A).app F :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (i₁.isLimitKernelForkSmallEtaleSupportedSubsheafι A (closedComplOpens i₁).ι
      (isCompl_range_closedComplOpens i₁) F)
    (i₂.isLimitKernelForkSmallEtaleSupportedSubsheafι A (closedComplOpens i₁).ι
      (h ▸ isCompl_range_closedComplOpens i₁) F) WalkingParallelPair.zero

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
  (Sheaf.isSupportedOn_iff_isZero_smallEtalePullback (closedComplOpens i).ι i
    (isCompl_range_closedComplOpens i) _).2
      (i.isZero_closedComplOpens_smallEtalePullback_smallEtaleSupportedSubsheaf_obj A F)

/-- The unit `Γ_Z F ⟶ i_* i^* (Γ_Z F) = i_* i^! F` is a natural isomorphism. -/
noncomputable def smallEtaleSupportedSubsheafIsoPushforwardUpperShriek :
    i.smallEtaleSupportedSubsheaf A ≅
      i.smallEtaleUpperShriek A ⋙ i.smallEtalePushforward A :=
  NatIso.ofComponents
    (fun F ↦
      @asIso _ _ _ _ ((i.smallEtaleAdjunction A).unit.app ((i.smallEtaleSupportedSubsheaf A).obj F))
        ((Sheaf.isSupportedOn_iff i _).1 (i.isSupportedOn_smallEtaleSupportedSubsheaf_obj A F)))
    (fun φ ↦ (i.smallEtaleAdjunction A).unit.naturality ((i.smallEtaleSupportedSubsheaf A).map φ))

@[simp]
lemma smallEtaleSupportedSubsheafIsoPushforwardUpperShriek_hom_app
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).hom.app F =
      (i.smallEtaleAdjunction A).unit.app ((i.smallEtaleSupportedSubsheaf A).obj F) := by
  simp [smallEtaleSupportedSubsheafIsoPushforwardUpperShriek]

/-- **Direct image along a closed immersion is left adjoint to `i^!`**: `i_* ⊣ i^!`. -/
noncomputable def smallEtalePushforwardUpperShriekAdjunction :
    i.smallEtalePushforward A ⊣ i.smallEtaleUpperShriek A := by
  let j := (closedComplOpens i).ι
  have hij := isCompl_range_closedComplOpens i
  have hzero (G : Sheaf (smallEtaleTopology Z) A) (F : Sheaf (smallEtaleTopology X) A)
      (φ : (i.smallEtalePushforward A).obj G ⟶ F) :
      φ ≫ (j.smallEtaleAdjunction A).unit.app F = 0 :=
    (j.smallEtaleAdjunction A).eq_zero_of_isZero_left_obj
      (j.isZero_smallEtalePullback_smallEtalePushforward_obj i hij.disjoint G) _
  let ff := i.fullyFaithfulSmallEtalePushforward A
  let e := i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A
  refine Adjunction.mkOfHomEquiv
    { homEquiv G F :=
        { toFun φ := ff.preimage (i.smallEtaleSupportedSubsheafLift A j hij φ (hzero G F φ) ≫
            e.hom.app F)
          invFun ψ := (i.smallEtalePushforward A).map ψ ≫ e.inv.app F ≫
            (i.smallEtaleSupportedSubsheafι A).app F
          left_inv φ := by
            dsimp only
            rw [ff.map_preimage, Category.assoc, Iso.hom_inv_id_app_assoc,
              smallEtaleSupportedSubsheafLift_comp_ι]
          right_inv ψ := by
            apply ff.map_injective
            rw [ff.map_preimage]
            have hker : i.smallEtaleSupportedSubsheafLift A j hij
                ((i.smallEtalePushforward A).map ψ ≫ e.inv.app F ≫
                  (i.smallEtaleSupportedSubsheafι A).app F) (hzero G F _) =
                (i.smallEtalePushforward A).map ψ ≫ e.inv.app F :=
              (cancel_mono ((i.smallEtaleSupportedSubsheafι A).app F)).1
                ((smallEtaleSupportedSubsheafLift_comp_ι _ _ _ _ _ _).trans
                  (Category.assoc _ _ _).symm)
            rw [hker, Category.assoc, Iso.inv_hom_id_app]; exact Category.comp_id _ }
      homEquiv_naturality_left_symm _ _ := by simp [e, Category.assoc]
      homEquiv_naturality_right {G F₁ F₂} φ g := by
        apply ff.map_injective
        change (i.smallEtalePushforward A).map (ff.preimage _) =
          (i.smallEtalePushforward A).map (ff.preimage _ ≫ (i.smallEtaleUpperShriek A).map g)
        have hen := (e.hom.naturality g).symm
        rw [Functor.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc]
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
  simp [smallEtalePushforwardUpperShriekAdjunction]

/-- The counit `i_* i^! F ⟶ F` is a monomorphism. -/
instance mono_smallEtalePushforwardUpperShriekAdjunction_counit_app
    (F : Sheaf (smallEtaleTopology X) A) :
    Mono ((i.smallEtalePushforwardUpperShriekAdjunction A).counit.app F) := by
  rw [smallEtalePushforwardUpperShriekAdjunction_counit, NatTrans.comp_app]
  infer_instance

/-- The unit `G ⟶ i^! i_* G` is an isomorphism, because `i_*` is fully faithful. -/
instance isIso_smallEtalePushforwardUpperShriekAdjunction_unit :
    IsIso (i.smallEtalePushforwardUpperShriekAdjunction A).unit :=
  have := (i.fullyFaithfulSmallEtalePushforward A).full
  have := (i.fullyFaithfulSmallEtalePushforward A).faithful
  inferInstance

/-- The adjoint triple `i^* ⊣ i_* ⊣ i^!` on small étale sheaves for a closed immersion `i`. -/
noncomputable def smallEtaleAdjointTripleOfIsClosedImmersion :
    Adjunction.Triple (i.smallEtalePullback A) (i.smallEtalePushforward A)
      (i.smallEtaleUpperShriek A) where
  adj₁ := i.smallEtaleAdjunction A
  adj₂ := i.smallEtalePushforwardUpperShriekAdjunction A

/-- For any étale morphism `j : U ⟶ X` whose image is disjoint from `Z`,
`i_* i^! F ⟶ F ⟶ j_* j^* F` is zero. -/
@[reassoc]
lemma smallEtalePushforwardUpperShriekAdjunction_counit_app_comp_unit {U : Scheme.{u}}
    (j : U ⟶ X) [Etale j] (hij : Disjoint (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology X) A) :
    (i.smallEtalePushforwardUpperShriekAdjunction A).counit.app F ≫
      (j.smallEtaleAdjunction A).unit.app F = 0 := by
  rw [smallEtalePushforwardUpperShriekAdjunction_counit, NatTrans.comp_app, Category.assoc,
    i.smallEtaleSupportedSubsheafι_app_comp_unit A j hij F, comp_zero]

/-- For any open immersion `j : U ⟶ X` complementary to `i`, `0 ⟶ i_* i^! F ⟶ F ⟶ j_* j^* F` is
a kernel. -/
noncomputable def isLimitKernelForkSmallEtalePushforwardUpperShriekAdjunctionCounit
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (hij : IsCompl (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology X) A) :
    IsLimit (KernelFork.ofι ((i.smallEtalePushforwardUpperShriekAdjunction A).counit.app F)
      (i.smallEtalePushforwardUpperShriekAdjunction_counit_app_comp_unit A j hij.disjoint F)) :=
  IsLimit.ofIsoLimit (i.isLimitKernelForkSmallEtaleSupportedSubsheafι A j hij F)
    (Fork.ext ((i.smallEtaleSupportedSubsheafIsoPushforwardUpperShriek A).app F) (by
      dsimp [KernelFork.ofι]
      rw [smallEtalePushforwardUpperShriekAdjunction_counit, NatTrans.comp_app,
        Iso.hom_inv_id_app_assoc]))

/-- If the images of a closed immersion `i : Z ⟶ X` and an étale morphism `j : U ⟶ X` are
disjoint, then `i^! j_* F = 0`. -/
theorem isZero_smallEtaleUpperShriek_smallEtalePushforward_obj {U : Scheme.{u}} (j : U ⟶ X)
    [Etale j] (hij : Disjoint (Set.range i) (Set.range j))
    (F : Sheaf (smallEtaleTopology U) A) :
    IsZero ((i.smallEtaleUpperShriek A).obj ((j.smallEtalePushforward A).obj F)) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((i.smallEtalePushforwardUpperShriekAdjunction A).homEquiv _ _).symm.injective
  apply ((j.smallEtaleAdjunction A).homEquiv _ _).symm.injective
  exact (j.isZero_smallEtalePullback_smallEtalePushforward_obj i hij _).eq_of_src _ _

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
noncomputable def smallEtaleRecollement :
    TauCeti.CategoryTheory.Recollement (i.smallEtalePushforward A) (j.smallEtalePullback A) where
  iL := i.smallEtalePullback A
  iR := i.smallEtaleUpperShriek A
  jL := j.smallEtaleExtensionByZero A
  jR := j.smallEtalePushforward A
  adjI := i.smallEtaleAdjointTripleOfIsClosedImmersion A
  adjJ := ⟨j.smallEtaleExtensionByZeroAdjunction A, j.smallEtaleAdjunction A⟩
  full_i := (i.fullyFaithfulSmallEtalePushforward A).full
  faithful_i := (i.fullyFaithfulSmallEtalePushforward A).faithful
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
`i : Z ⟶ X`, `(i' ≫ i)^! ≅ i'^! ∘ i^!`, as right adjoints of `(i' ≫ i)_* ≅ i_* ∘ i'_*`. -/
noncomputable def smallEtaleUpperShriekComp :
    (i' ≫ i).smallEtaleUpperShriek A ≅
      i.smallEtaleUpperShriek A ⋙ i'.smallEtaleUpperShriek A :=
  ((i' ≫ i).smallEtalePushforwardUpperShriekAdjunction A).rightAdjointUniq
    (((i'.smallEtalePushforwardUpperShriekAdjunction A).comp
      (i.smallEtalePushforwardUpperShriekAdjunction A)).ofNatIsoLeft
      (i'.smallEtalePushforwardComp i A).symm)

end NestedSupports

section OpenExcision

variable {Z V X : Scheme.{u}} (i : Z ⟶ X) (u : V ⟶ X) (i' : Z ⟶ V)
  [IsClosedImmersion i] [IsOpenImmersion u]

variable (A : Type*) [Category* A] [HasZeroMorphisms A]
  [(u.smallEtaleMap.sheafPushforwardContinuous A (smallEtaleTopology V)
    (smallEtaleTopology X)).IsRightAdjoint]
  [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]

/-- Stalks of `u_! (i'_* G)` vanish at every geometric point over `X \ Z`. -/
private theorem isZero_sheafFiber_extensionByZero_pushforward (h : i' ≫ u = i)
    (G : Sheaf (smallEtaleTopology Z) A) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ (closedComplOpens i).toScheme) :
    IsZero ((pointSmallEtale s).sheafFiber.obj (((closedComplOpens i).ι.smallEtalePullback A).obj
      ((u.smallEtaleExtensionByZero A).obj ((i'.smallEtalePushforward A).obj G)))) := by
  have : IsClosedImmersion (i' ≫ u) := h.symm ▸ ‹IsClosedImmersion i›
  have hi' : IsClosedImmersion i' := IsClosedImmersion.of_comp i' u
  let j := (closedComplOpens i).ι
  refine IsZero.of_iso ?_ ((j.smallEtalePullbackCompSheafFiberIso A s).app _)
  by_cases hs : (s ≫ j) default ∈ Set.range u
  · have hsub : Set.range (s ≫ j) ⊆ Set.range u := by
      rintro _ ⟨t, rfl⟩
      exact (Subsingleton.elim t default) ▸ hs
    let s' : Spec (.of Ω) ⟶ V := IsOpenImmersion.lift u (s ≫ j) hsub
    have hs' : s' ≫ u = s ≫ j := IsOpenImmersion.lift_fac u (s ≫ j) hsub
    have hnot : s' default ∉ Set.range i' := by
      rintro ⟨z, hz⟩
      have hmem : (s ≫ j) default ∈ Set.range i :=
        ⟨z, by rw [← congrArg (fun f ↦ f z) h, Scheme.Hom.comp_apply, hz,
          ← Scheme.Hom.comp_apply, hs']⟩
      exact (isCompl_range_closedComplOpens i).disjoint.le_bot
        ⟨hmem, Set.mem_range_self (s default)⟩
    have hVsub : Set.range s' ⊆ Set.range (closedComplOpens i').ι := by
      rintro _ ⟨t, rfl⟩
      rw [Subsingleton.elim t default, Scheme.Opens.range_ι]
      exact hnot
    let s'' : Spec (.of Ω) ⟶ (closedComplOpens i').toScheme :=
      IsOpenImmersion.lift (closedComplOpens i').ι s' hVsub
    have hs'' : s'' ≫ (closedComplOpens i').ι = s' := IsOpenImmersion.lift_fac _ _ _
    have hzeroV :
        IsZero ((pointSmallEtale s').sheafFiber.obj ((i'.smallEtalePushforward A).obj G)) := by
      rw [← hs'']
      refine IsZero.of_iso ?_ (((closedComplOpens i').ι.smallEtalePullbackCompSheafFiberIso
        A s'').app _).symm
      exact (pointSmallEtale s'').sheafFiber.map_isZero
        ((closedComplOpens i').ι.isZero_smallEtalePullback_smallEtalePushforward_obj i'
          (isCompl_range_closedComplOpens i').disjoint G)
    rw [← hs']
    exact hzeroV.of_iso ((u.smallEtaleExtensionByZeroCompSheafFiberIso A s').app _)
  · exact u.isZero_sheafFiber_smallEtaleExtensionByZero_obj_of_notMem_range A hs _

section Conservative

variable {FA : A → A → Type*} {CD : A → Type u}
  [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
  [∀ S : Scheme.{u}, (smallEtaleTopology S).HasSheafCompose (CategoryTheory.forget A)]

include FA CD

/-- Restricting `u_! (i'_* G)` to the open complement `X \ Z` gives zero. -/
private theorem isZero_closedComplOpens_smallEtalePullback_extensionByZero_pushforward
    (h : i' ≫ u = i) (G : Sheaf (smallEtaleTopology Z) A) :
    IsZero (((closedComplOpens i).ι.smallEtalePullback A).obj
      ((u.smallEtaleExtensionByZero A).obj ((i'.smallEtalePushforward A).obj G))) := by
  rw [IsZero.iff_id_eq_zero]
  let F₀ := ((closedComplOpens i).ι.smallEtalePullback A).obj
    ((u.smallEtaleExtensionByZero A).obj ((i'.smallEtalePushforward A).obj G))
  have h0 : IsIso (0 : F₀ ⟶ F₀) := by
    let p (x : (closedComplOpens i).toScheme) :=
      TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.ofPoint x
    have hp : ⋃ x : (closedComplOpens i).toScheme, Set.range (p x).hom = .univ :=
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, default,
        TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.ofPoint_hom_apply x default⟩
    have : ∀ Φ : (ObjectProperty.ofObj fun x : (closedComplOpens i).toScheme ↦
        pointSmallEtale (p x).hom).FullSubcategory,
        IsIso (Φ.obj.sheafFiber.map (0 : F₀ ⟶ F₀)) := by
      rintro ⟨_, ⟨x⟩⟩
      exact (i.isZero_sheafFiber_extensionByZero_pushforward u i' A h G (p x).hom).isIso
        (i.isZero_sheafFiber_extensionByZero_pushforward u i' A h G (p x).hom) _
    exact ((isConservative_pointSmallEtale _ hp).jointlyReflectIsomorphisms A).isIso 0
  have : IsIso (0 : F₀ ⟶ F₀) := h0
  rw [← IsIso.hom_inv_id (0 : F₀ ⟶ F₀), zero_comp]

/-- **Open excision for closed pushforward**: if a closed immersion `i : Z ⟶ X` factors as
`i' ≫ u` through an open immersion `u : V ⟶ X`, then `u_! ∘ i'_* ≅ i_*`. -/
noncomputable def smallEtalePushforwardCompExtensionByZeroIso (h : i' ≫ u = i) :
    i'.smallEtalePushforward A ⋙ u.smallEtaleExtensionByZero A ≅ i.smallEtalePushforward A := by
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
  have hα : ∀ G, IsIso (α.app G) := fun G ↦ by
    let j := (closedComplOpens i).ι
    have hcov : Set.range u ∪ Set.range j = .univ := by
      rw [Scheme.Opens.range_ι]
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases hx : x ∈ Set.range i
      · obtain ⟨z, rfl⟩ := hx
        exact Or.inl ⟨i' z, by rw [← Scheme.Hom.comp_apply, h]⟩
      · exact Or.inr hx
    rw [u.isIso_iff_isIso_smallEtalePullback_map j hcov]
    constructor
    · have hfac : (u.smallEtaleExtensionByZeroAdjunction A).unit.app
            ((i'.smallEtalePushforward A).obj G) ≫
          (u.smallEtalePullback A).map (α.app G) = pbIso.inv.app G :=
        ((u.smallEtaleExtensionByZeroAdjunction A).homEquiv_unit _ _ (α.app G)).symm.trans
          (((u.smallEtaleExtensionByZeroAdjunction A).homEquiv _ _).apply_symm_apply
            (pbIso.inv.app G))
      have : IsIso ((u.smallEtaleExtensionByZeroAdjunction A).unit.app
          ((i'.smallEtalePushforward A).obj G) ≫ (u.smallEtalePullback A).map (α.app G)) := by
        rw [hfac]; infer_instance
      exact IsIso.of_isIso_comp_left ((u.smallEtaleExtensionByZeroAdjunction A).unit.app _) _
    · exact (i.isZero_closedComplOpens_smallEtalePullback_extensionByZero_pushforward u i' A h
        G).isIso (j.isZero_smallEtalePullback_smallEtalePushforward_obj i
          (isCompl_range_closedComplOpens i).disjoint G) _
  exact @asIso _ _ _ _ α ((NatTrans.isIso_iff_isIso_app α).2 hα)

/-- **Open excision for `i^!`**: if a closed immersion `i : Z ⟶ X` factors as `i' ≫ u` through an
open immersion `u : V ⟶ X`, then `i^! ≅ i'^! ∘ u^*`. -/
noncomputable def smallEtaleUpperShriekExcisionIso (h : i' ≫ u = i) [HasEqualizers A]
    [(i.smallEtalePushforward A).IsRightAdjoint] [(i'.smallEtalePushforward A).IsRightAdjoint] :
    have : IsClosedImmersion (i' ≫ u) := h.symm ▸ ‹IsClosedImmersion i›
    have : IsClosedImmersion i' := IsClosedImmersion.of_comp i' u
    i.smallEtaleUpperShriek A ≅ u.smallEtalePullback A ⋙ i'.smallEtaleUpperShriek A :=
  have : IsClosedImmersion (i' ≫ u) := h.symm ▸ ‹IsClosedImmersion i›
  have : IsClosedImmersion i' := IsClosedImmersion.of_comp i' u
  (i.smallEtalePushforwardUpperShriekAdjunction A).rightAdjointUniq
    (((i'.smallEtalePushforwardUpperShriekAdjunction A).comp
      (u.smallEtaleExtensionByZeroAdjunction A)).ofNatIsoLeft
      (i.smallEtalePushforwardCompExtensionByZeroIso u i' A h))

end Conservative

end OpenExcision

section Degenerate

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  (A : Type*) [Category* A] [HasZeroMorphisms A] [HasEqualizers A]

/-- If `Z` is empty, `Γ_Z F = 0` for every étale sheaf `F` on `X`. -/
theorem isZero_smallEtaleSupportedSubsheaf_of_isEmpty [IsEmpty Z]
    (F : Sheaf (smallEtaleTopology X) A) :
    IsZero ((i.smallEtaleSupportedSubsheaf A).obj F) := by
  let j := (closedComplOpens i).ι
  have htop : Set.range i ∪ Set.range j = Set.univ := (isCompl_range_closedComplOpens i).sup_eq_top
  have : Surjective j :=
    ⟨Set.range_eq_univ.1 (by simpa [Set.range_eq_empty] using htop)⟩
  have : IsIso j := (isIso_iff_isOpenImmersion_and_surjective j).2 ⟨inferInstance, this⟩
  have : IsIso ((j.smallEtaleAdjunction A).unit.app F) := inferInstance
  exact IsZero.of_mono_eq_zero ((i.smallEtaleSupportedSubsheafι A).app F)
    ((cancel_mono ((j.smallEtaleAdjunction A).unit.app F)).1
      (by rw [i.smallEtaleSupportedSubsheafι_app_comp_closedComplOpens_unit, zero_comp]))

end Degenerate

section Thickening

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsThickening i]
  (A : Type*) [Category* A] [HasZeroMorphisms A] [HasEqualizers A]

/-- If `i : Z ⟶ X` is a thickening (for instance `Z_red ⟶ Z` or `X ⟶ X`), then every sheaf is
supported on `Z` and the inclusion `Γ_Z F ⟶ F` is an isomorphism. -/
instance isIso_smallEtaleSupportedSubsheafι_of_isThickening
    (F : Sheaf (smallEtaleTopology X) A) :
    IsIso ((i.smallEtaleSupportedSubsheafι A).app F) := by
  let j := (closedComplOpens i).ι
  have hempty : IsEmpty (closedComplOpens i).toScheme :=
    ⟨fun x ↦ by
      have hx : j x ∈ Set.range i := i.surjective.range_eq ▸ Set.mem_univ _
      exact (isCompl_range_closedComplOpens i).disjoint.le_bot ⟨hx, Set.mem_range_self x⟩⟩
  have hzeroU : IsZero ((j.smallEtalePullback A).obj F) :=
    isZero_sheaf_smallEtaleTopology_of_isEmpty _
  have hzero : IsZero ((j.smallEtalePushforward A).obj ((j.smallEtalePullback A).obj F)) :=
    (j.smallEtalePushforward A).map_isZero hzeroU
  have hunit : (j.smallEtaleAdjunction A).unit.app F = 0 := hzero.eq_of_tgt _ _
  change IsIso (kernel.ι ((j.smallEtaleAdjunction A).unit.app F))
  rw [hunit]
  infer_instance

/-- **Thickening invariance for `i^!`**: for a thickening `i : Z ⟶ X`, `i^! ≅ i^*`. -/
noncomputable def smallEtaleUpperShriekIsoPullbackOfIsThickening
    [(i.smallEtalePushforward A).IsRightAdjoint]
    [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
    {FA : A → A → Type*} {CD : A → Type u}
    [∀ M N, FunLike (FA M N) (CD M) (CD N)] [ConcreteCategory.{u} A FA]
    [(CategoryTheory.forget A).ReflectsIsomorphisms]
    [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]
    [(smallEtaleTopology X).HasSheafCompose (CategoryTheory.forget A)] :
    i.smallEtaleUpperShriek A ≅ i.smallEtalePullback A :=
  (i.smallEtalePushforwardUpperShriekAdjunction A).rightAdjointUniq
    ((i.smallEtaleAdjunction A).toEquivalence.symm.toAdjunction)

end Thickening

end AlgebraicGeometry.Scheme.Hom
