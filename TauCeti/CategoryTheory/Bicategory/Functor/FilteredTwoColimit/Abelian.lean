/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Limits
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Linear

/-!
# Abelian filtered 2-colimits and exactness of their stage functors

Consider preadditive categories with additive transitions. If a stage has finite limits
and all outgoing transitions preserve them, the stage functor preserves finite limits.
If a stage has finite colimits and all outgoing transitions preserve them, the stage functor
preserves finite colimits.
In particular, exact transitions between abelian categories give exact stage functors.

The equation that defines a map to a kernel need only hold after a further transition.
At that stage the image of the kernel is still a kernel, so the map factors there.
Eventual cancellation gives uniqueness even for nonfaithful transitions.
The dual argument treats cokernels. Neither argument assumes that the colimit is abelian.

If the index category is filtered, the stages are abelian and the transitions are exact,
then the 2-colimit is abelian. To prove this, represent each arrow up to isomorphism at a stage
and transport the coimage-to-image comparison along the exact stage functor.
This comparison argument adapts Mathlib’s `CategoryTheory.abelianOfAdjunction`.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor Limits

noncomputable section

section Stages

variable {J : Type u} [Category.{v} J] [IsFilteredOrEmpty J]
  {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}} (j : J)

variable [∀ i : J, Preadditive (F.obj (.mk i))]
  [∀ {i k : J} (a : i ⟶ k), (F.map a.toLoc).toFunctor.Additive]

section Limits

/-- The stage functor preserves an existing kernel of a morphism if all outgoing
transitions preserve this kernel. -/
lemma preservesKernel_ι {X Y : F.obj (.mk j)} (f : X ⟶ Y) [HasKernel f]
    [∀ {k : J} (a : j ⟶ k), PreservesLimit (parallelPair f 0) (F.map a.toLoc).toFunctor] :
    PreservesLimit (parallelPair f 0) (ι F j) := by
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
  apply (isLimitMapConeForkEquiv' (ι F j) (kernel.condition f)).symm _
  have : Mono ((ι F j).map (kernel.ι f)) :=
    mono_ι_map _ fun a ↦
      Fork.IsLimit.mono (isLimitOfHasKernelOfPreservesLimit (F.map a.toLoc).toFunctor f)
  apply KernelFork.IsLimit.ofι'
  intro Z u hu
  apply Classical.indefiniteDescription
  obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk u
  rw [ι_map_eq_homMk f b, homMk_comp_homMk,
    ← homMk_zero (X := Z) (Y := (ι F j).obj Y) a b] at hu
  obtain ⟨l, c, d, ac, bc, ha, hb, ha', hb', h⟩ := homMk_eq_homMk_iff.mp hu
  have hw : pushHom φ c ac bc ha hb ≫ (F.map bc.toLoc).toFunctor.map f = 0 := by
    rw [← pushHom_map f c bc hb, ← pushHom_comp φ _ c ac bc bc ha hb hb, h]
    simp [pushHom_eq]
  obtain ⟨m, hm⟩ := KernelFork.IsLimit.lift'
    (isLimitOfHasKernelOfPreservesLimit (F.map bc.toLoc).toFunctor f) _ hw
  refine ⟨homMk (X := Z) (Y := (ι F j).obj (kernel f)) ac bc m, ?_⟩
  rw [ι_map_eq_homMk (kernel.ι f) bc, homMk_comp_homMk]
  rw [Fork.ι_ofι] at hm
  rw [hm, homMk_pushHom]

/-- If a stage has finite limits and all outgoing transitions preserve them,
its stage functor preserves finite limits. -/
instance preservesFiniteLimits_ι
    [∀ {k : J} (a : j ⟶ k), PreservesFiniteLimits (F.map a.toLoc).toFunctor]
    [HasFiniteLimits (F.obj (.mk j))] :
    PreservesFiniteLimits (ι F j) := by
  have : HasZeroObject (F.obj (.mk j)) := hasZeroObject_of_hasTerminal_object
  have : HasBinaryBiproducts (F.obj (.mk j)) := HasBinaryBiproducts.of_hasBinaryProducts
  have : HasZeroObject (FilteredTwoColimit F) := (ι F j).hasZeroObject_of_additive
  have : ∀ {X Y : F.obj (.mk j)} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) (ι F j) :=
    fun f ↦ preservesKernel_ι j f
  exact Functor.preservesFiniteLimits_of_preservesKernels (ι F j)

end Limits

section Colimits

/-- The stage functor preserves an existing cokernel of a morphism if all outgoing
transitions preserve this cokernel. -/
lemma preservesCokernel_ι {X Y : F.obj (.mk j)} (f : X ⟶ Y) [HasCokernel f]
    [∀ {k : J} (a : j ⟶ k), PreservesColimit (parallelPair f 0) (F.map a.toLoc).toFunctor] :
    PreservesColimit (parallelPair f 0) (ι F j) := by
  apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
  apply (isColimitMapCoconeCoforkEquiv' (ι F j) (cokernel.condition f)).symm _
  have : Epi ((ι F j).map (cokernel.π f)) :=
    epi_ι_map _ fun a ↦
      Cofork.IsColimit.epi (isColimitOfHasCokernelOfPreservesColimit (F.map a.toLoc).toFunctor f)
  apply CokernelCofork.IsColimit.ofπ'
  intro Z u hu
  apply Classical.indefiniteDescription
  obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk u
  rw [ι_map_eq_homMk f a, homMk_comp_homMk,
    ← homMk_zero (X := (ι F j).obj X) (Y := Z) a b] at hu
  obtain ⟨l, c, d, ac, bc, ha, hb, ha', hb', h⟩ := homMk_eq_homMk_iff.mp hu
  have hw : (F.map ac.toLoc).toFunctor.map f ≫ pushHom φ c ac bc ha hb = 0 := by
    rw [← pushHom_map f c ac ha, ← pushHom_comp _ φ c ac ac bc ha ha hb, h]
    simp [pushHom_eq]
  obtain ⟨m, hm⟩ := CokernelCofork.IsColimit.desc'
    (isColimitOfHasCokernelOfPreservesColimit (F.map ac.toLoc).toFunctor f) _ hw
  refine ⟨homMk (X := (ι F j).obj (cokernel f)) (Y := Z) ac bc m, ?_⟩
  rw [ι_map_eq_homMk (cokernel.π f) ac, homMk_comp_homMk]
  rw [Cofork.π_ofπ] at hm
  rw [hm, homMk_pushHom]

/-- If a stage has finite colimits and all outgoing transitions preserve them,
its stage functor preserves finite colimits. -/
instance preservesFiniteColimits_ι
    [∀ {k : J} (a : j ⟶ k), PreservesFiniteColimits (F.map a.toLoc).toFunctor]
    [HasFiniteColimits (F.obj (.mk j))] :
    PreservesFiniteColimits (ι F j) := by
  have : HasZeroObject (F.obj (.mk j)) := hasZeroObject_of_hasInitial_object
  have : HasBinaryBiproducts (F.obj (.mk j)) := HasBinaryBiproducts.of_hasBinaryCoproducts
  have : HasZeroObject (FilteredTwoColimit F) := (ι F j).hasZeroObject_of_additive
  have : ∀ {X Y : F.obj (.mk j)} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) (ι F j) :=
    fun f ↦ preservesCokernel_ι j f
  exact Functor.preservesFiniteColimits_of_preservesCokernels (ι F j)

end Colimits

end Stages

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}

/-- The filtered 2-colimit of abelian categories along exact functors is abelian. -/
instance abelian [IsFiltered J] [∀ i : J, Abelian (F.obj (.mk i))]
    [∀ {i k : J} (a : i ⟶ k), PreservesFiniteLimits (F.map a.toLoc).toFunctor]
    [∀ {i k : J} (a : i ⟶ k), PreservesFiniteColimits (F.map a.toLoc).toFunctor] :
    Abelian (FilteredTwoColimit F) := by
  have : ∀ {i k : J} (a : i ⟶ k), (F.map a.toLoc).toFunctor.Additive :=
    fun a ↦ Functor.additive_of_preserves_binary_products (F.map a.toLoc).toFunctor
  have h : ∀ {X Y : FilteredTwoColimit F} (f : X ⟶ Y), HasKernel f ∧ HasCokernel f := by
    intro X Y f
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    rw [homMk_eq_ιCompIso_comp]
    exact ⟨hasKernel_iso_comp _ _, hasCokernel_epi_comp _ _⟩
  have : HasKernels (FilteredTwoColimit F) := ⟨fun f ↦ (h f).1⟩
  have : HasCokernels (FilteredTwoColimit F) := ⟨fun f ↦ (h f).2⟩
  have : ∀ {X Y : FilteredTwoColimit F} (f : X ⟶ Y),
      IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    let e : Arrow.mk ((ι F k).map φ) ≅ Arrow.mk (homMk (X := X) (Y := Y) a b φ) :=
      Arrow.isoMk' _ _ ((ιCompIso (F := F) a).app X.obj) ((ιCompIso (F := F) b).app Y.obj)
        (by simp [homMk_eq_ιCompIso_comp])
    let i : Arrow.mk ((ι F k).map (Abelian.coimageImageComparison φ)) ≅
        Arrow.mk (Abelian.coimageImageComparison (homMk (X := X) (Y := Y) a b φ)) :=
      Abelian.PreservesCoimageImageComparison.iso (ι F k) φ ≪≫
        Abelian.coimageImageComparisonFunctor.mapIso e
    rw [Arrow.isIso_iff_isIso_of_isIso i.inv]
    infer_instance
  exact Abelian.ofCoimageImageComparisonIsIso

end

end TauCeti.CategoryTheory.FilteredTwoColimit
