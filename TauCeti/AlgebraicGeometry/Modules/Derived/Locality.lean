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
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Local detection in the derived category of a scheme

Derived restriction to the members of an open cover jointly detects isomorphisms, zero
objects and the vanishing of cohomology sheaves above a given degree
(`AlgebraicGeometry.Scheme.Modules.isLE_derivedCategory_iff_of_iSup_eq_top`). These criteria
reduce, via cohomology sheaves and the cone of a morphism, to the fact that
a module sheaf is zero when its restrictions to an open cover are zero
(`AlgebraicGeometry.Scheme.Modules.isZero_iff_of_iSup_eq_top`). On an empty scheme every object of
the derived category is zero (`AlgebraicGeometry.Scheme.Modules.isZero_derivedCategory_of_isEmpty`).
-/

public section

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

universe u w w'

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
  simp only [isLE_iff]
  refine ⟨fun h i m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · exact ((restrictFunctor (U i).ι).map_isZero (h m hm)).of_iso
      (((restrictFunctor (U i).ι).mapDerivedCategoryCompHomologyFunctorIso m).app K)
  · exact (isZero_iff_of_iSup_eq_top U hU _).2 fun i ↦ (h i m hm).of_iso
      (((restrictFunctor (U i).ι).mapDerivedCategoryCompHomologyFunctorIso m).app K).symm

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
