/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Hypercohomology.DerivedSections
public import TauCeti.CategoryTheory.Triangulated.Milnor

/-!
# Milnor sequences for derived sections on a ringed site

On a ringed site, write `Hᵐ(U, K)` for the additive group of morphisms from the
free module sheaf on `U` in degree zero to `K⟦m⟧` in the derived category.
This is degree `m` of `CategoryTheory.Sheaf.derivedSectionsFunctor`.

## Main results

* Given a tower with product and a distinguished triangle `L ⟶ ∏ Kₙ ⟶ ∏ Kₙ ⟶ L⟦1⟧`
  whose middle arrow is the tower difference, apply
  `CategoryTheory.Functor.milnorShortExactSequence_shortExact` to the derived sections functor.
  The two product comparisons are invertible because both shifts preserve small limits.
  `CategoryTheory.Functor.milnorπ_towerLimCone_π_app` identifies the stage maps.
* `CategoryTheory.Sheaf.injective_map_projection_of_isZero_towerLimOne` gives injectivity on
  degree `m` sections at stage `N` if lim¹ vanishes in degree `m - 1` and every transition
  from a stage `n ≥ N` to `N` is injective in degree `m`.

## References

* The Stacks Project, *Cohomology on Sites*, Lemmas 21.23.2 and 21.23.6, Tags 0D6K and 0D6L.
* `CategoryTheory.Functor.milnorShortExactSequence_shortExact` for homological functors.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Pretriangulated DerivedCategory

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{v}) [HasSheafify J AddCommGrpCat.{v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasDerivedCategory.{w} (SheafOfModules.{v} R)] (U : C)

local notation "H" => derivedSectionsFunctor R U

attribute [local instance] Limits.hasProduct_comp

/-- Resolve kernels before unfolding the mapped tower difference. -/
private local instance hasKernel_groupMap {X Y : AddCommGrpCat.{w}} (f : X ⟶ Y) : HasKernel f :=
  HasKernels.has_limit f

/-- Resolve cokernels before unfolding the mapped tower difference. -/
private local instance hasCokernel_groupMap {X Y : AddCommGrpCat.{w}} (f : X ⟶ Y) : HasCokernel f :=
  HasCokernels.has_colimit f

/-- Use the products of abelian groups directly for the values of shifted sections. -/
private local instance hasProduct_shiftedSections (F : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{v} R))
    (q : ℤ) : HasProduct (fun n : ℕ ↦ ((H).shift q).obj (F.obj (op n))) :=
  HasLimitsOfShape.has_limit _

variable (K : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{v} R))
  [HasProduct fun n : ℕ ↦ K.obj (op n)] {L : DerivedCategory (SheafOfModules.{v} R)}
  (i : L ⟶ ∏ᶜ fun n : ℕ ↦ K.obj (op n))
  (p : (∏ᶜ fun n : ℕ ↦ K.obj (op n)) ⟶ L⟦(1 : ℤ)⟧)
  (hT : Triangle.mk i K.towerDifference p ∈ distTriang _) (m : ℤ)

include hT in
/-- For a distinguished product-difference triangle, the map on degree `m` derived sections
to stage `N` is injective if lim¹ vanishes in degree `m - 1` and all transitions from
stages `n ≥ N` to `N` are injective in degree `m`. -/
theorem injective_map_projection_of_isZero_towerLimOne (N : ℕ)
    (hz : IsZero (K ⋙ (H).shift (m - 1)).towerLimOne)
    (hm : ∀ n : ℕ, ∀ h : N ≤ n, Function.Injective ((K ⋙ (H).shift m).map (homOfLE h).op)) :
    Function.Injective (((H).shift m).map (i ≫ Pi.π _ N)) := by
  -- Shrink the two preservation instances to the universe of the countable products.
  have := preservesSmallestLimits_of_preservesLimits ((H).shift (m - 1))
  have := preservesSmallestLimits_of_preservesLimits ((H).shift m)
  apply (AddCommGrpCat.mono_iff_injective _).mp
  exact K.mono_map_π_of_isZero_towerLimOne H i p hT m N hz fun n h ↦
    (AddCommGrpCat.mono_iff_injective _).mpr (hm n h)

end CategoryTheory.Sheaf
