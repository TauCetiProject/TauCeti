/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing
import Mathlib.Topology.Sheaves.Functors
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.PlusIndependence
import TauCeti.CategoryTheory.Sites.Retract

/-!
# Retracts of sheafy Huber rings are sheafy

Let `φ : A → B` and `ψ : B → A` be continuous homomorphisms of Huber pairs with `ψ ∘ φ = id`, and
let `f : Spa(B, B⁺) → Spa(A, A⁺)` be the map induced by `φ`. For a rational subset `R(T/s)` of
`Spa(A, A⁺)` with preimage `R(φ(T)/φ(s))`, the base changes

```text
A⟨T/s⟩ → B⟨φ(T)/φ(s)⟩ → A⟨T/s⟩
```

of `φ` and `ψ` compose to the identity. They are compatible with restriction, so they make the
structure presheaf of `Spa(A, A⁺)` a retract of `f_* 𝒪_{Spa B}`. Hence it is a sheaf as soon as the
structure presheaf of `Spa(B, B⁺)` is one. No finiteness or flatness condition on `φ` is needed.

## Main definitions

* `TauCeti.ValuationSpectrum.presentationLimitPresheafRetraction`: the morphism
  `f_* 𝒪_{Spa B} ⟶ 𝒪_{Spa A}` induced by `ψ`.
* `TauCeti.ValuationSpectrum.presentationLimitPresheafRetract`: the structure presheaf of
  `Spa(A, A⁺)` as a retract of `f_* 𝒪_{Spa B}`.

## Main results

* `TauCeti.ValuationSpectrum.isSheaf_presentationLimitPresheaf_of_leftInverse`: the structure
  presheaf of `Spa(A, A⁺)` is a sheaf if that of `Spa(B, B⁺)` is.
* `TauCeti.Huber.IsSheafyRing.of_leftInverse`: a Tate ring which is a retract of a sheafy Huber
  ring is sheafy.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.1, for the structure presheaf
  and its functoriality.
-/

open CategoryTheory Opposite _root_.TopologicalSpace

public section

universe v

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition

variable {A B : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] {P : PairOfDefinition A}
  {P' : PairOfDefinition B} {Aplus : Subring A} {Bplus : Subring B}
  (φ : A →+* B) (hφ : Continuous φ)
  (hopen : ∀ ⦃J : Ideal A⦄, IsOpen (J : Set A) → IsOpen (J.map φ : Set B))
  (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) (ψ : B →+* A) (hψ : Continuous ψ)
  (hψφ : Function.LeftInverse ψ φ)

section Components

variable {U : Opens ↥(spa Aplus)}

/-- The component at an index `i` of `U` of the retraction: project `𝒪_{Spa B}(f⁻¹U)` to
`B⟨φ(i)⟩`, then apply the base change `B⟨φ(i)⟩ → A⟨i⟩` of `ψ`. -/
private noncomputable def presentationLimitRetractionLeg
    (i : PresentationIndex (P := P) Aplus U) :
    presentationLimit (P := P') Bplus ((Opens.map (spaComapTopHom φ hφ hplus)).obj U) ⟶
      i.pres.completionLocObj :=
  presentationLimitπToPresentation Bplus _ (i.comap φ hφ hopen hplus) ≫
    Presentation.mapHom ψ hψ _ i.pres (by rw [PresentationIndex.map_pres_den, hψφ])
      fun t ht ↦ by
        classical
        rw [PresentationIndex.map_pres_num] at ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
        rwa [hψφ]

private theorem presentationLimitRetractionLeg_comp_restrictionHom
    {i j : PresentationIndex (P := P) Aplus U} (h : i ⟶ j) :
    presentationLimitRetractionLeg (P' := P') φ hφ hopen hplus ψ hψ hψφ i ≫
        Presentation.restrictionHom h.le =
      presentationLimitRetractionLeg φ hφ hopen hplus ψ hψ hψφ j := by
  refine (Category.assoc _ _ _).trans (presentationLimitπToPresentation_comp_eq
    (PresentationIndex.map_mono _ _ _ _ _ h.le) ?_)
  simp [Presentation.toCompletionLocTopHom_comp_mapHom_assoc,
    Presentation.toCompletionLocTopHom_comp_restrictionHom,
    Presentation.toCompletionLocTopHom_comp_mapHom]

variable (U) in
/-- **The component at `U` of the retraction `f_* 𝒪_{Spa B} ⟶ 𝒪_{Spa A}`** induced by a left
inverse `ψ` of `φ`. Its projection at an index `i` of `U` is the projection to `B⟨φ(i)⟩` followed by
the base change `B⟨φ(i)⟩ → A⟨i⟩` of `ψ` (`presentationLimitRetraction_comp_πToPresentation`). -/
noncomputable def presentationLimitRetraction :
    presentationLimit (P := P') Bplus ((Opens.map (spaComapTopHom φ hφ hplus)).obj U) ⟶
      presentationLimit (P := P) Aplus U :=
  eqToHom (presentationIndexCone_pt Aplus U _
      (presentationLimitRetractionLeg φ hφ hopen hplus ψ hψ hψφ)
      fun f ↦ presentationLimitRetractionLeg_comp_restrictionHom φ hφ hopen hplus ψ hψ hψφ f).symm ≫
    presentationLimitLift Aplus U (presentationIndexCone Aplus U _
      (presentationLimitRetractionLeg φ hφ hopen hplus ψ hψ hψφ)
      fun f ↦ presentationLimitRetractionLeg_comp_restrictionHom φ hφ hopen hplus ψ hψ hψφ f)

/-- The projection of `presentationLimitRetraction` at an index `i` of `U` is the projection to
`B⟨φ(i)⟩` followed by the base change `B⟨φ(i)⟩ → A⟨i⟩` of `ψ`. -/
@[reassoc]
theorem presentationLimitRetraction_comp_πToPresentation
    (i : PresentationIndex (P := P) Aplus U) :
    presentationLimitRetraction (P' := P') φ hφ hopen hplus ψ hψ hψφ U ≫
        presentationLimitπToPresentation Aplus U i =
      presentationLimitπToPresentation Bplus _ (i.comap φ hφ hopen hplus) ≫
        Presentation.mapHom ψ hψ _ i.pres (by rw [PresentationIndex.map_pres_den, hψφ])
          fun t ht ↦ by
            classical
            rw [PresentationIndex.map_pres_num] at ht
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
            rwa [hψφ] := by
  rw [presentationLimitRetraction, Category.assoc]
  exact presentationIndexCone_lift_comp_πToPresentation Aplus U _ _ _ i

/-- The components of the retraction commute with restriction. -/
@[reassoc]
theorem presentationLimitMap_comp_presentationLimitRetraction {U' : Opens ↥(spa Aplus)}
    (h : U' ≤ U) :
    presentationLimitMap (P := P') ((Opens.map (spaComapTopHom φ hφ hplus)).monotone h) ≫
        presentationLimitRetraction (P := P) φ hφ hopen hplus ψ hψ hψφ U' =
      presentationLimitRetraction φ hφ hopen hplus ψ hψ hψφ U ≫ presentationLimitMap h := by
  refine presentationLimit_hom_ext_toPresentation fun i ↦ ?_
  simp only [Category.assoc, presentationLimitRetraction_comp_πToPresentation,
    presentationLimitRetraction_comp_πToPresentation_assoc,
    reassoc_of% presentationLimitMap_comp_πToPresentation,
    presentationLimitMap_comp_πToPresentation]
  -- both sides project at indices with the same presentation, then map compatibly with `ψ`
  refine presentationLimitπToPresentation_comp_eq
    (le_of_eq (PresentationIndex.ext (Presentation.ext ?_ ?_))) ?_
  · simp [PresentationIndex.map_pres_num]
  · simp [PresentationIndex.map_pres_den]
  · simp [Presentation.toCompletionLocTopHom_comp_mapHom_assoc,
      Presentation.toCompletionLocTopHom_comp_mapHom]

variable (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b)
  (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
    (presentationLimitPresheaf P' Bplus))

/-- The morphism `𝒪_{Spa A}(U) → 𝒪_{Spa B}(f⁻¹U)` induced by `φ`, followed by the retraction induced
by `ψ`, is the identity. -/
@[reassoc (attr := simp)]
theorem presentationLimitComap_comp_presentationLimitRetraction :
    presentationLimitComap (P := P) φ hφ hplus hBplus hsheaf U ≫
      presentationLimitRetraction φ hφ hopen hplus ψ hψ hψφ U = 𝟙 _ := by
  refine presentationLimit_hom_ext_toPresentation fun i ↦ ?_
  have key := presentationLimitComap_comp_map_comp_π_of_le φ hφ hopen hplus hBplus hsheaf i le_rfl
    (i.comap φ hφ hopen hplus) subset_rfl
  rw [homOfRationalSubsetSubset_self, Category.comp_id, presentationLimitMap_refl,
    Category.id_comp] at key
  rw [Category.assoc, presentationLimitRetraction_comp_πToPresentation, reassoc_of% key,
    Category.id_comp]
  -- the base changes of `φ` and `ψ` compose to the identity of `A⟨i⟩`
  refine (congrArg _ (i.pres.hom_ext ?_)).trans (Category.comp_id _)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    Category.comp_id, Presentation.toCompletionLocTopHom_comp_mapHom_assoc,
    Presentation.toCompletionLocTopHom_comp_mapHom]
  let f : TopCommRingCat.of A ⟶ TopCommRingCat.of B := ⟨φ, hφ⟩
  let g : TopCommRingCat.of B ⟶ TopCommRingCat.of A := ⟨ψ, hψ⟩
  have hcomp : ψ.comp φ = RingHom.id A := RingHom.ext hψφ
  have hid : f ≫ g = 𝟙 _ := by exact Subtype.ext hcomp
  rw [← Category.assoc]
  exact (eq_whisker hid _).trans (Category.id_comp _)

end Components

/-- **The retraction `f_* 𝒪_{Spa B} ⟶ 𝒪_{Spa A}`** of structure presheaves induced by a left
inverse `ψ` of `φ`, with the components `presentationLimitRetraction`. -/
noncomputable def presentationLimitPresheafRetraction :
    (TopCat.Presheaf.pushforward _ (spaComapTopHom φ hφ hplus)).obj
        (presentationLimitPresheaf P' Bplus) ⟶ presentationLimitPresheaf P Aplus where
  app U := eqToHom (presentationLimitPresheaf_obj P' Bplus _) ≫
    presentationLimitRetraction φ hφ hopen hplus ψ hψ hψφ U.unop ≫
    eqToHom (presentationLimitPresheaf_obj P Aplus U).symm
  naturality U U' g := by
    simp only [presentationLimitPresheaf_map, TopCat.Presheaf.pushforward_obj_map, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [presentationLimitMap_comp_presentationLimitRetraction_assoc]

/-- The component of `presentationLimitPresheafRetraction` at an open is
`presentationLimitRetraction`, transported along the evaluation equations of the two presheaves. -/
@[simp]
theorem presentationLimitPresheafRetraction_app (U : (Opens ↥(spa Aplus))ᵒᵖ) :
    (presentationLimitPresheafRetraction (P := P) (P' := P') φ hφ hopen hplus ψ hψ hψφ).app U =
      eqToHom (presentationLimitPresheaf_obj P' Bplus _) ≫
        presentationLimitRetraction φ hφ hopen hplus ψ hψ hψφ U.unop ≫
        eqToHom (presentationLimitPresheaf_obj P Aplus U).symm :=
  (rfl)

variable (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b)
  (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
    (presentationLimitPresheaf P' Bplus))

/-- **The structure presheaf of `Spa(A, A⁺)` is a retract of `f_* 𝒪_{Spa B}`** when `φ : A → B` has
a continuous left inverse `ψ` and `𝒪_{Spa B}` is a sheaf. -/
noncomputable def presentationLimitPresheafRetract :
    Retract (presentationLimitPresheaf P Aplus)
      ((TopCat.Presheaf.pushforward _ (spaComapTopHom φ hφ hplus)).obj
        (presentationLimitPresheaf P' Bplus)) where
  i := presentationLimitPresheafComap φ hφ hplus hBplus hsheaf
  r := presentationLimitPresheafRetraction φ hφ hopen hplus ψ hψ hψφ
  retract := by
    ext U : 2
    simp

/-- The inclusion of `presentationLimitPresheafRetract` is the morphism of structure presheaves
induced by `φ`. -/
@[simp]
theorem presentationLimitPresheafRetract_i :
    (presentationLimitPresheafRetract (P := P) φ hφ hopen hplus ψ hψ hψφ hBplus hsheaf).i =
      presentationLimitPresheafComap φ hφ hplus hBplus hsheaf :=
  (rfl)

/-- The retraction of `presentationLimitPresheafRetract` is `presentationLimitPresheafRetraction`. -/
@[simp]
theorem presentationLimitPresheafRetract_r :
    (presentationLimitPresheafRetract (P := P) φ hφ hopen hplus ψ hψ hψφ hBplus hsheaf).r =
      presentationLimitPresheafRetraction φ hφ hopen hplus ψ hψ hψφ :=
  (rfl)

include hφ hopen hplus hψ hψφ hBplus hsheaf in
/-- **The sheaf property passes to retracts**: if `φ : A → B` has a continuous left inverse, and
carries open ideals to open ideals and `A⁺` into `B⁺`, then the structure presheaf of `Spa(A, A⁺)`
is a sheaf when that of `Spa(B, B⁺)` is. -/
theorem isSheaf_presentationLimitPresheaf_of_leftInverse :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus) :=
  (TopCat.Sheaf.pushforward_sheaf_of_sheaf (spaComapTopHom φ hφ hplus) hsheaf).of_retract
    (presentationLimitPresheafRetract φ hφ hopen hplus ψ hψ hψφ hBplus hsheaf)

end TauCeti.ValuationSpectrum

namespace TauCeti.Huber

open TauCeti.ValuationSpectrum

/-- **A retract of a sheafy ring is sheafy**: if `φ : A → B` is a continuous homomorphism from a
Tate ring to a sheafy Huber ring and `φ` has a continuous left inverse, then `A` is sheafy. Neither
ring need be complete. -/
theorem IsSheafyRing.of_leftInverse {A B : Type v} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsHuberRing B] (hB : IsSheafyRing B)
    {φ : A →+* B} (hφ : Continuous φ) {ψ : B →+* A} (hψ : Continuous ψ)
    (hψφ : Function.LeftInverse ψ φ) : IsSheafyRing A := by
  have hA := isRingOfIntegralElements_powerBoundedSubring (A := A)
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨P', -, hP'⟩ := (hB.isSheafyForEveryPresentation
    (isRingOfIntegralElements_powerBoundedSubring (A := B))).exists_compatible_isSheaf
  refine (isSheafyRing_iff_isSheafyForEveryPresentation hA).mpr
    ((isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf P).mpr ⟨hA, ?_⟩)
  exact isSheaf_presentationLimitPresheaf_of_leftInverse φ hφ
    (fun _ hJ ↦ IsTateRing.isOpen_map_of_isOpen φ hJ)
    (fun _ ha ↦ mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp ha).map_of_isTateRing hφ.continuousAt)) ψ hψ hψφ
    (fun _ ↦ mem_powerBoundedSubring.mp) hP'

end TauCeti.Huber

end
