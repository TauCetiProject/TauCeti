/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Equivalence

/-!
# Finitely presented functors modulo projectives

For a preadditive category `C`, the stable category of finitely presented functors is the
quotient by maps factoring through finitely generated projectives. Its inclusion into the
projective stable category of all `C`-modules is fully faithful. Indeed, a factorization
through a projective lifts along a finite free epimorphism onto the target.

A morphism between finitely generated projectives determines an object of the finite stable
category by taking its cokernel. These objects are the inputs to stable transpose duality.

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

/-- The finitely generated projectives among the finitely presented functors. -/
def projInMod : ObjectProperty (isFinitelyPresentedFunctor C).FullSubcategory :=
  (proj C).inverseImage (ofFinitelyPresented C)

/-- A finitely presented functor is in `projInMod C` exactly when its associated module is
projective. -/
@[simp]
theorem projInMod_iff (X : (isFinitelyPresentedFunctor C).FullSubcategory) :
    projInMod C X ↔ Projective ((ofFinitelyPresented C).obj X) :=
  proj_iff_projective_and_isFinitelyPresentedFunctor.trans
    (and_iff_left X.property)

/-- The category of finitely presented functors modulo maps through finitely generated
projective modules. -/
abbrev StableFP := (projInMod C).factorIdeal.Quotient

/-- The quotient functor to the stable category of finitely presented functors. -/
abbrev stableFPFunctor : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ StableFP C :=
  (projInMod C).factorIdeal.quotientFunctor

/-- Between finitely presented modules, the ideal of maps through finitely generated projectives
is the restriction of the ambient projective stable ideal. -/
theorem projInMod_factorIdeal_eq_comap :
    (projInMod C).factorIdeal =
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableIdeal.comap
        (ofFinitelyPresented C) := by
  let F := ofFinitelyPresented C
  let E := ExactStructure.abelian (ModCat.{v} C)
  refine le_antisymm (ObjectProperty.factorIdeal_le_iff.2 ?_) (MorphismIdeal.le_def.2 ?_)
  · intro X Y P hP i p
    have h : E.isProjective (F.obj P) :=
      (ExactStructure.abelian_isProjective_iff _).2 ((projInMod_iff C P).1 hP)
    rw [MorphismIdeal.mem_comap_hom, Functor.map_comp, ExactStructure.mem_projectiveStableIdeal_iff]
    exact ObjectProperty.factorsThrough_comp _ h (F.map i) (F.map p)
  · intro X Y f hf
    obtain ⟨Q, hQ, p, hp⟩ := (isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree
      (F := F.obj Y)).1
      Y.property.isFinitelyGeneratedFunctor
    have hQproj := projective_of_isFiniteFree hQ
    let P : (isFinitelyPresentedFunctor C).FullSubcategory :=
      ⟨Q.obj, isFinitelyPresentedFunctor_of_isFiniteFree hQ⟩
    have hP : projInMod C P := (projInMod_iff C P).2 hQproj
    have hp' : E.IsDeflation p := (ExactStructure.abelian_isDeflation_iff p).2 hp
    obtain ⟨t, ht⟩ := (E.mem_projectiveStableIdeal_iff_of_isDeflation hp'
      ((ExactStructure.abelian_isProjective_iff Q).2 hQproj) (F.map f)).1
      ((MorphismIdeal.mem_comap_hom _ _).1 hf)
    have he : F.preimage (Y := P) t ≫ F.preimage (X := P) p = f := by
      apply F.map_injective
      simpa only [Functor.map_comp, Functor.map_preimage] using ht
    rw [← he]
    exact ObjectProperty.comp_mem_factorIdeal hP _ _

/-- The inclusion of finitely presented functors induces a functor to the projective stable
category of all modules. -/
def stableFPToProjectiveStable :
    StableFP C ⥤ (ExactStructure.abelian (ModCat.{v} C)).ProjectiveStableCategory :=
  (projInMod C).factorIdeal.map _ (ofFinitelyPresented C)
    (projInMod_factorIdeal_eq_comap C).le

instance : (stableFPToProjectiveStable C).Additive := by
  unfold stableFPToProjectiveStable
  infer_instance

instance : (stableFPToProjectiveStable C).Full := by
  unfold stableFPToProjectiveStable
  infer_instance

instance : (stableFPToProjectiveStable C).Faithful := by
  unfold stableFPToProjectiveStable
  exact (MorphismIdeal.faithful_map_iff _ _ _ _).2 (projInMod_factorIdeal_eq_comap C).ge

/-- Stabilizing a finitely presented functor and then including it agrees with including it
before stabilizing. -/
@[simp]
theorem stableFPFunctor_comp_stableFPToProjectiveStable :
    stableFPFunctor C ⋙ stableFPToProjectiveStable C =
      ofFinitelyPresented C ⋙ (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor :=
  MorphismIdeal.quotientFunctor_comp_map _ _ _ _

variable {C}

/-- The class of the cokernel of a presentation by finitely generated projectives. -/
def StableFP.ofPresentation {P₁ P₀ : (proj C).FullSubcategory} (f : P₁ ⟶ P₀) : StableFP C := by
  let F := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι
  have := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).preservesCokernels_ι f.hom
  refine (stableFPFunctor C).obj ⟨(cokernel f.hom).obj, ?_⟩
  exact IsFinitelyPresentedFunctor.of_isColimit_cokernelCofork
    (isColimitCoforkMapOfIsColimit' F (cokernel.condition f.hom) (cokernelIsCokernel f.hom))
    (isFinitelyGeneratedFunctor_of_proj P₁)
    (proj_iff_projective_and_isFinitelyPresentedFunctor.1 P₀.property).2

/-- The presentation class in the ambient stable category is represented by the same cokernel. -/
@[simp]
theorem stableFPToProjectiveStable_obj_ofPresentation {P₁ P₀ : (proj C).FullSubcategory}
    (f : P₁ ⟶ P₀) :
    (stableFPToProjectiveStable C).obj (StableFP.ofPresentation f) =
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom) := by
  unfold StableFP.ofPresentation
  exact Functor.congr_obj (stableFPFunctor_comp_stableFPToProjectiveStable C) _

/-- Every object of the finite stable category is isomorphic to the class of a cokernel
of a morphism between finitely generated projectives. -/
theorem StableFP.exists_iso_ofPresentation (X : StableFP C) :
    ∃ (P₁ P₀ : (proj C).FullSubcategory) (f : P₁ ⟶ P₀),
      Nonempty (ofPresentation f ≅ X) := by
  let M := (ofFinitelyPresented C).obj X.as
  obtain ⟨U, V, hU, hV, d, _, _, ⟨hc⟩⟩ :=
    (isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation (P := M)).1 X.as.property
  let P₁ : (proj C).FullSubcategory :=
    ⟨U, proj_iff_exists_retract_finiteFree.2 ⟨U, hU, ⟨Retract.refl U⟩⟩⟩
  let P₀ : (proj C).FullSubcategory :=
    ⟨V, proj_iff_exists_retract_finiteFree.2 ⟨V, hV, ⟨Retract.refl V⟩⟩⟩
  refine ⟨P₁, P₀, ObjectProperty.homMk d, ⟨(stableFPToProjectiveStable C).preimageIso ?_⟩⟩
  have hX := Functor.congr_obj (stableFPFunctor_comp_stableFPToProjectiveStable C) X.as
  simp only [Functor.comp_obj, (projInMod C).factorIdeal.quotientFunctor_obj_as] at hX
  rw [stableFPToProjectiveStable_obj_ofPresentation, hX]
  exact (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.mapIso
    ((cokernelIsCokernel d).coconePointUniqueUpToIso hc)

end TauCeti.ModCat
