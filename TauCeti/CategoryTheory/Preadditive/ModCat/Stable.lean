/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Equivalence

/-!
# Finitely presented functors modulo projectives

For a preadditive category `C`, the stable category of finitely presented functors is the
quotient by maps factoring through finitely generated projectives. The inclusion
`ModCat.ofFinitelyPresented` induces a fully faithful functor to the projective stable category
of `ModCat.{v} C`, where the value universe `v` is the hom universe of `C`. A factorization
through a projective lifts along a finite free epimorphism onto the target by
`ExactStructure.mem_projectiveStableIdeal_iff_of_isDeflation`. The comparison then uses
`MorphismIdeal.map`. The ring analogue is `FGModuleCat.projectiveStableIdeal_eq_comap`.

A morphism between finitely generated projectives determines an object of the finite stable
category by taking its cokernel. The construction uses the cokernel closure from
`IsFinitelyPresentedFunctor.cokernel`, and
`ModCat.isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation` supplies such a
representative for every object. These objects are the inputs to stable transpose duality.

## References

* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969),
  Definition 1.43 and Lemma 2.2, for the projective stabilization and the finite projective
  factorization over rings.
-/

public section

open CategoryTheory Limits

noncomputable section

universe v u

namespace TauCeti.ModCat

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The category of finitely presented functors modulo maps through finitely generated
projective modules. -/
abbrev StableFP := (projInMod C).factorIdeal.Quotient

/-- The quotient functor to the stable category of finitely presented functors. -/
abbrev stableFPFunctor : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ StableFP C :=
  (projInMod C).factorIdeal.quotientFunctor

/-- A morphism vanishes in the stable quotient exactly when it factors through a finitely
generated projective. -/
@[simp high]
theorem stableFPFunctor_map_eq_zero_iff {X Y : (isFinitelyPresentedFunctor C).FullSubcategory}
    {f : X ⟶ Y} :
    (stableFPFunctor C).map f = 0 ↔ (projInMod C).FactorsThrough f := by
  have : HasBinaryBiproducts (isFinitelyPresentedFunctor C).FullSubcategory := .of_hasBinaryProducts
  rw [MorphismIdeal.quotientFunctor_map_eq_zero_iff, ObjectProperty.mem_factorIdeal_iff]

/-- An object vanishes in the stable quotient exactly when its underlying module is
projective. -/
@[simp high]
theorem isZero_stableFPFunctor_obj_iff (X : (isFinitelyPresentedFunctor C).FullSubcategory) :
    IsZero ((stableFPFunctor C).obj X) ↔ Projective ((ofFinitelyPresented C).obj X) := by
  rw [IsZero.iff_id_eq_zero, ← (stableFPFunctor C).map_id, stableFPFunctor_map_eq_zero_iff,
    ObjectProperty.factorsThrough_id_iff, projInMod_iff]

/-- Between finitely presented modules, the ideal of maps through finitely generated projectives
is the restriction of the ambient projective stable ideal. -/
theorem projInMod_factorIdeal_eq_comap :
    (projInMod C).factorIdeal =
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableIdeal.comap
        (ofFinitelyPresented C) := by
  let F := ofFinitelyPresented C
  let E := ExactStructure.abelian (ModCat.{v} C)
  have hProj : projInMod C = E.isProjective.inverseImage F := by
    funext X
    exact propext ((projInMod_iff C X).trans (ExactStructure.abelian_isProjective_iff _).symm)
  rw [hProj]
  apply E.factorIdeal_inverseImage_isProjective_eq_comap F
  intro Y
  have hY : IsFinitelyPresentedFunctor (F.obj Y).obj := by
    simpa only [F, ObjectProperty.ιOfLE_obj_obj] using Y.property
  obtain ⟨Q, hQ, p, hp⟩ :=
    isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree.1 hY.isFinitelyGeneratedFunctor
  let P : (isFinitelyPresentedFunctor C).FullSubcategory :=
    ⟨Q.obj, isFinitelyPresentedFunctor_of_isFiniteFree hQ⟩
  have hP : F.obj P = Q := ObjectProperty.FullSubcategory.ext (ObjectProperty.ιOfLE_obj_obj _ _)
  let e := eqToIso hP
  refine ⟨P, F.preimage (e.hom ≫ p), ?_, ?_⟩
  · exact hP.symm ▸
      (ExactStructure.abelian_isProjective_iff Q).2 (projective_of_isFiniteFree hQ)
  · rw [Functor.map_preimage]
    exact E.isDeflation_comp _ _ (E.deflations.of_isIso e.hom)
      ((ExactStructure.abelian_isDeflation_iff p).2 hp)

/-- The inclusion of finitely presented functors induces a functor to the projective stable
category of `ModCat.{v} C`, where the module value universe `v` is the hom universe of `C`. -/
def stableFPToProjectiveStable :
    StableFP C ⥤ (ExactStructure.abelian (ModCat.{v} C)).ProjectiveStableCategory :=
  (projInMod C).factorIdeal.map _ (ofFinitelyPresented C)
    (projInMod_factorIdeal_eq_comap C).le

/-- The stable comparison composed with the quotient functor is the inclusion followed by the
ambient stable quotient. -/
@[simp]
theorem stableFPFunctor_comp_stableFPToProjectiveStable :
    stableFPFunctor C ⋙ stableFPToProjectiveStable C =
      ofFinitelyPresented C ⋙ (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor :=
  MorphismIdeal.quotientFunctor_comp_map _ _ _ _

instance : (stableFPToProjectiveStable C).Additive := by
  unfold stableFPToProjectiveStable
  infer_instance

instance : (stableFPToProjectiveStable C).Full := by
  unfold stableFPToProjectiveStable
  infer_instance

instance : (stableFPToProjectiveStable C).Faithful := by
  unfold stableFPToProjectiveStable
  exact (MorphismIdeal.faithful_map_iff _ _ _ _).2 (projInMod_factorIdeal_eq_comap C).ge

/-- The stable comparison takes an object to the class of its underlying module. -/
@[simp]
theorem stableFPToProjectiveStable_obj (X : StableFP C) :
    (stableFPToProjectiveStable C).obj X =
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj
        ((ofFinitelyPresented C).obj X.as) := by
  rw [← (projInMod C).factorIdeal.quotientFunctor_obj_as X]
  exact MorphismIdeal.map_obj_quotientFunctor_obj _ _ _ _ _

/-- The stable comparison sends a morphism class to the class of the underlying module
morphism. -/
@[simp]
theorem stableFPToProjectiveStable_map_stableFPFunctor_map
    {X Y : (isFinitelyPresentedFunctor C).FullSubcategory} (f : X ⟶ Y) :
    (stableFPToProjectiveStable C).map ((stableFPFunctor C).map f) ≫
        eqToHom (stableFPToProjectiveStable_obj C ((stableFPFunctor C).obj Y)) =
      eqToHom (stableFPToProjectiveStable_obj C ((stableFPFunctor C).obj X)) ≫
        (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map
          ((ofFinitelyPresented C).map f) :=
  MorphismIdeal.map_map_quotientFunctor_map _ _ _ _ _

variable {C}

/-- The stable class of the cokernel of a morphism from a finitely generated module to a
finitely presented module. -/
def StableFP.ofCokernel {M N : ModCat.{v} C} (f : M ⟶ N)
    (hM : IsFinitelyGeneratedFunctor M.obj) (hN : IsFinitelyPresentedFunctor N.obj) :
    StableFP C := by
  let F := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι
  have := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).preservesCokernels_ι f
  exact (stableFPFunctor C).obj ⟨(cokernel f).obj,
    (IsFinitelyPresentedFunctor.cokernel (F.map f) hM hN).of_iso (PreservesCokernel.iso F f).symm⟩

/-- The class of the cokernel of a presentation by finitely generated projectives. -/
abbrev StableFP.ofPresentation {P₁ P₀ : (proj C).FullSubcategory} (f : P₁ ⟶ P₀) : StableFP C :=
  ofCokernel f.hom (isFinitelyGeneratedFunctor_of_proj P₁)
    (proj_iff_projective_and_isFinitelyPresentedFunctor.1 P₀.property).2

/-- The module representing a stable cokernel class is the original cokernel. -/
@[simp]
theorem StableFP.ofFinitelyPresented_obj_ofCokernel_as {M N : ModCat.{v} C} (f : M ⟶ N)
    (hM : IsFinitelyGeneratedFunctor M.obj) (hN : IsFinitelyPresentedFunctor N.obj) :
    (ofFinitelyPresented C).obj (ofCokernel f hM hN).as = cokernel f := by
  unfold ofCokernel
  exact ObjectProperty.FullSubcategory.ext (ObjectProperty.ιOfLE_obj_obj _ _)

/-- Every object of the finite stable category is isomorphic to the class of a cokernel
of a morphism between finitely generated projectives. -/
theorem StableFP.exists_iso_ofPresentation (X : StableFP C) :
    ∃ (P₁ P₀ : (proj C).FullSubcategory) (f : P₁ ⟶ P₀),
      Nonempty (ofPresentation f ≅ X) := by
  let M := (ofFinitelyPresented C).obj X.as
  have hM : IsFinitelyPresentedFunctor M.obj := by
    simpa only [M, ObjectProperty.ιOfLE_obj_obj] using X.as.property
  obtain ⟨U, V, hU, hV, d, _, _, ⟨hc⟩⟩ :=
    isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.1 hM
  let P₁ : (proj C).FullSubcategory := ⟨U, proj_of_isFiniteFree hU⟩
  let P₀ : (proj C).FullSubcategory := ⟨V, proj_of_isFiniteFree hV⟩
  refine ⟨P₁, P₀, ObjectProperty.homMk d, ⟨(stableFPToProjectiveStable C).preimageIso ?_⟩⟩
  simp only [stableFPToProjectiveStable_obj, ofPresentation, ofFinitelyPresented_obj_ofCokernel_as]
  exact (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.mapIso
    ((cokernelIsCokernel d).coconePointUniqueUpToIso hc)

end TauCeti.ModCat
