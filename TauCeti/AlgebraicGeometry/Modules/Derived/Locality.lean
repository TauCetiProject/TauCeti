/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk

/-!
# Local detection in the derived category of a scheme

Derived restriction to the members of an open cover jointly detects isomorphisms, zero
objects and the vanishing of cohomology sheaves above a given degree
(`AlgebraicGeometry.Scheme.Modules.isLE_derivedCategory_iff_of_iSup_eq_top`). These criteria
reduce, via cohomology sheaves and the cone of a morphism, to the fact that
a module sheaf is zero when its restrictions to an open cover are zero
(`AlgebraicGeometry.Scheme.Modules.isZero_iff_of_iSup_eq_top`). On an empty scheme every object of
the derived category is zero (`AlgebraicGeometry.Scheme.Modules.isZero_derivedCategory_of_isEmpty`).

The restriction of a complex along an open immersion is zero exactly when the stalks of its
cohomology sheaves vanish at the points of the image
(`AlgebraicGeometry.Scheme.Hom.isZero_derivedRestrict_iff_forall_subsingleton_stalk_homology`).

On a quasi-compact scheme it follows that a complex which is cohomologically bounded above near
every point is bounded above
(`AlgebraicGeometry.Scheme.Modules.exists_isLE_derivedCategory_iff_forall_exists_derivedRestrict`).
-/

public section

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

universe u w w'

namespace AlgebraicGeometry.Scheme.Hom

open DerivedCategory

/-- The derived restriction of a complex of module sheaves along an open immersion `j` is zero if
and only if the stalks of its cohomology sheaves vanish at the points of the image of `j`. -/
theorem isZero_derivedRestrict_iff_forall_subsingleton_stalk_homology
    {V X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} V.Modules]
    (j : V ⟶ X) [IsOpenImmersion j] (K : DerivedCategory X.Modules) :
    IsZero (j.derivedRestrict.obj K) ↔ ∀ (n : ℤ) (x : V),
      Subsingleton (((homologyFunctor X.Modules n).obj K).presheaf.stalk (j x)) :=
  (Functor.isZero_mapDerivedCategory_obj_iff _ K).trans <|
    forall_congr' fun _ ↦ Modules.isZero_restrict_iff_forall_subsingleton_stalk _ j

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

open DerivedCategory

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {ι : Type*}
  (U : ι → X.Opens) (hU : iSup U = ⊤)
  [∀ i, HasDerivedCategory.{w'} (U i).toScheme.Modules]

include hU in
/-- A complex of module sheaves is zero in the derived category if and only if its restrictions
to the members of an open cover are zero. -/
theorem isZero_derivedCategory_iff_of_iSup_eq_top (K : DerivedCategory X.Modules) :
    IsZero K ↔ ∀ i, IsZero ((U i).ι.derivedRestrict.obj K) := by
  refine ⟨fun h i ↦ (U i).ι.derivedRestrict.map_isZero h, fun h ↦ ?_⟩
  have hz (n : ℤ) : IsZero ((homologyFunctor X.Modules n).obj K) :=
    (isZero_iff_of_iSup_eq_top U hU _).2 fun i ↦
      ((homologyFunctor (U i).toScheme.Modules n).map_isZero (h i)).of_iso
        (((restrictFunctor (U i).ι).mapDerivedCategoryCompHomologyFunctorIso n).app K).symm
  exact (isZero_iff_forall_isZero_homologyFunctor_obj K).2 hz

include hU in
/-- A complex of module sheaves has cohomology sheaves vanishing in degrees `> n` if and only if
its restrictions to the members of an open cover do. -/
theorem isLE_derivedCategory_iff_of_iSup_eq_top (K : DerivedCategory X.Modules) (n : ℤ) :
    K.IsLE n ↔ ∀ i, ((U i).ι.derivedRestrict.obj K).IsLE n := by
  refine ⟨fun _ i ↦
    (restrictFunctor (U i).ι).mapDerivedCategory.isLE_obj TStructure.t TStructure.t K n, ?_⟩
  simp only [isLE_iff]
  exact fun h m hm ↦ (isZero_iff_of_iSup_eq_top U hU _).2 fun i ↦ (h i m hm).of_iso
    (((restrictFunctor (U i).ι).mapDerivedCategoryCompHomologyFunctorIso m).app K).symm

/-- On a quasi-compact scheme, a complex of module sheaves is cohomologically bounded above if and
only if it is so near every point. -/
theorem exists_isLE_derivedCategory_iff_forall_exists_derivedRestrict [CompactSpace X]
    (K : DerivedCategory X.Modules) :
    (∃ b : ℤ, K.IsLE b) ↔ ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      letI := HasDerivedCategory.standard V.toScheme.Modules
      ∃ b : ℤ, (V.ι.derivedRestrict.obj K).IsLE b := by
  refine ⟨fun ⟨b, _⟩ x ↦ ⟨⊤, trivial, b, ?_⟩, fun h ↦ ?_⟩
  · let := HasDerivedCategory.standard (⊤ : X.Opens).toScheme.Modules
    exact (⊤ : X.Opens).ι.derivedRestrict.isLE_obj TStructure.t TStructure.t K b
  · choose V hxV b hb using h
    obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (V x : Set X))
      fun x ↦ (V x).isOpen.mem_nhds (hxV x)
    obtain ⟨B, hB⟩ := (s.image b).bddAbove
    let (x : X) : HasDerivedCategory (V x).toScheme.Modules := HasDerivedCategory.standard _
    refine ⟨B, (isLE_derivedCategory_iff_of_iSup_eq_top (fun x : s ↦ V x)
      (TopologicalSpace.Opens.ext (by simpa [Set.iUnion_subtype] using hs)) K B).2 fun x ↦ ?_⟩
    have := hb x
    exact TStructure.t.isLE_of_le _ (b x) B (hB (Finset.mem_image_of_mem b x.property))

/-- Every object of the derived category of module sheaves on an empty scheme is zero. -/
theorem isZero_derivedCategory_of_isEmpty [IsEmpty X] (K : DerivedCategory X.Modules) :
    IsZero K :=
  (isZero_iff_forall_isZero_homologyFunctor_obj K).2 fun _ ↦ isZero_of_isEmpty _

include hU in
/-- A morphism in the derived category of module sheaves is invertible if and only if its
restrictions to the members of an open cover are invertible. -/
theorem isIso_derivedCategory_iff_of_iSup_eq_top {K L : DerivedCategory X.Modules} (φ : K ⟶ L) :
    IsIso φ ↔ ∀ i, IsIso ((U i).ι.derivedRestrict.map φ) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle φ
  apply (Triangle.isZero₃_iff_isIso₁ _ hT).1
  exact (isZero_derivedCategory_iff_of_iSup_eq_top U hU C).2 fun i ↦
    (Triangle.isZero₃_iff_isIso₁ _ ((U i).ι.derivedRestrict.map_distinguished _ hT)).2 (h i)

end AlgebraicGeometry.Scheme.Modules
