/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Linear

/-!
# Abelian filtered 2-colimits and exactness of their stage functors

For a diagram of preadditive categories with additive transitions, each stage functor
preserves finite limits if the transitions do, and similarly for finite colimits.
In particular, exact transitions between abelian categories give exact stage functors.

The equation that defines a map to a kernel need only hold after a further transition.
At that stage the image of the kernel is still a kernel, so the map factors there.
Eventual cancellation gives uniqueness even for nonfaithful transitions.
The dual argument treats cokernels. Neither argument assumes that the colimit is abelian.

If the stages are abelian and the index category is nonempty, use a common stage
for each finite product. Every arrow is isomorphic to an arrow from a stage.
Its coimage-to-image comparison is therefore an isomorphism by exactness.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor Limits

noncomputable section

section Stages

variable {J : Type u} [Category.{v} J] [IsFilteredOrEmpty J]
  {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}} (j : J)

/-- Monomorphisms remain monic in the colimit if all transitions preserve them. -/
instance preservesMonomorphisms_ι
    [∀ {i k : J} (a : i ⟶ k), (F.map a.toLoc).toFunctor.PreservesMonomorphisms] :
    (ι F j).PreservesMonomorphisms where
  preserves f _ := by
    constructor
    intro Z u v huv
    obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ u v
    rw [ι_map_eq_homMk f b, homMk_comp_homMk, homMk_comp_homMk] at huv
    simp only [homMk_eq_ιCompIso_comp, cancel_epi, cancel_mono] at huv ⊢
    obtain ⟨l, c, hc⟩ := ι_map_eq_ι_map_iff.mp huv
    rw [Functor.map_comp, Functor.map_comp, cancel_mono] at hc
    exact ι_map_eq_ι_map_iff.mpr ⟨l, c, hc⟩

/-- Epimorphisms remain epic in the colimit if all transitions preserve them. -/
instance preservesEpimorphisms_ι
    [∀ {i k : J} (a : i ⟶ k), (F.map a.toLoc).toFunctor.PreservesEpimorphisms] :
    (ι F j).PreservesEpimorphisms where
  preserves f _ := by
    constructor
    intro Z u v huv
    obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ u v
    rw [ι_map_eq_homMk f a, homMk_comp_homMk, homMk_comp_homMk] at huv
    simp only [homMk_eq_ιCompIso_comp, cancel_epi, cancel_mono] at huv ⊢
    obtain ⟨l, c, hc⟩ := ι_map_eq_ι_map_iff.mp huv
    rw [Functor.map_comp, Functor.map_comp, cancel_epi] at hc
    exact ι_map_eq_ι_map_iff.mpr ⟨l, c, hc⟩

variable [∀ i : J, Preadditive (F.obj (.mk i))]
  [∀ {i k : J} (a : i ⟶ k), (F.map a.toLoc).toFunctor.Additive]

section Limits

variable [∀ {i k : J} (a : i ⟶ k), PreservesFiniteLimits (F.map a.toLoc).toFunctor]

/-- If the transitions preserve finite limits, the stage functor preserves the kernel of
`f` whenever it exists. The stage need not have all finite limits. -/
lemma preservesKernel_ι {X Y : F.obj (.mk j)} (f : X ⟶ Y) [HasKernel f] :
    PreservesLimit (parallelPair f 0) (ι F j) := by
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
  apply (isLimitMapConeForkEquiv' (ι F j) (kernel.condition f)).symm _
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
    (isLimitForkMapOfIsLimit' (F.map bc.toLoc).toFunctor (kernel.condition f)
      (kernelIsKernel f)) _ hw
  refine ⟨homMk (X := Z) (Y := (ι F j).obj (kernel f)) ac bc m, ?_⟩
  rw [ι_map_eq_homMk (kernel.ι f) bc, homMk_comp_homMk]
  rw [KernelFork.ι_ofι] at hm
  rw [hm, homMk_pushHom]

/-- A stage with finite limits maps left exactly into the colimit. -/
instance preservesFiniteLimits_ι [HasFiniteLimits (F.obj (.mk j))] :
    PreservesFiniteLimits (ι F j) := by
  have : HasZeroObject (F.obj (.mk j)) := hasZeroObject_of_hasTerminal_object
  have : HasBinaryBiproducts (F.obj (.mk j)) := HasBinaryBiproducts.of_hasBinaryProducts
  have : HasZeroObject (FilteredTwoColimit F) := (ι F j).hasZeroObject_of_additive
  have : ∀ {X Y : F.obj (.mk j)} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) (ι F j) :=
    fun f ↦ preservesKernel_ι j f
  exact Functor.preservesFiniteLimits_of_preservesKernels (ι F j)

end Limits

section Colimits

variable [∀ {i k : J} (a : i ⟶ k), PreservesFiniteColimits (F.map a.toLoc).toFunctor]

/-- If the transitions preserve finite colimits, the stage functor preserves the cokernel of
`f` whenever it exists. The stage need not have all finite colimits. -/
lemma preservesCokernel_ι {X Y : F.obj (.mk j)} (f : X ⟶ Y) [HasCokernel f] :
    PreservesColimit (parallelPair f 0) (ι F j) := by
  apply preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
  apply (isColimitMapCoconeCoforkEquiv' (ι F j) (cokernel.condition f)).symm _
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
    (isColimitCoforkMapOfIsColimit' (F.map ac.toLoc).toFunctor (cokernel.condition f)
      (cokernelIsCokernel f)) _ hw
  refine ⟨homMk (X := (ι F j).obj (cokernel f)) (Y := Z) ac bc m, ?_⟩
  rw [ι_map_eq_homMk (cokernel.π f) ac, homMk_comp_homMk]
  rw [CokernelCofork.π_ofπ] at hm
  rw [hm, homMk_pushHom]

/-- A stage with finite colimits maps right exactly into the colimit. -/
instance preservesFiniteColimits_ι [HasFiniteColimits (F.obj (.mk j))] :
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

/-- A finite family of objects can be moved to one stage, which supplies its product. -/
instance hasFiniteProducts [IsFiltered J] [∀ i : J, Preadditive (F.obj (.mk i))]
    [∀ {i k : J} (a : i ⟶ k), (F.map a.toLoc).toFunctor.Additive]
    [∀ i : J, HasFiniteProducts (F.obj (.mk i))] :
    HasFiniteProducts (FilteredTwoColimit F) where
  out n := by
    classical
    constructor
    intro K
    let j (i : Fin n) := (K.obj ⟨i⟩).stage
    obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
    let a (i : Fin n) : j i ⟶ k := (hk (Finset.mem_image_of_mem j (Finset.mem_univ i))).some
    let X (i : Fin n) := (F.map (a i).toLoc).toFunctor.obj (K.obj ⟨i⟩).obj
    exact hasLimit_of_iso (F := Discrete.functor X ⋙ ι F k)
      (Discrete.natIso (fun i ↦ (ιCompIso (F := F) (a i.as)).app (K.obj i).obj))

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
