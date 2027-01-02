/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.CategoryTheory.Projective.Separator

/-!
# Functors and monomorphisms, epimorphisms, and strong epimorphisms

Let `T : A ⥤ D ⥤ E` be a bifunctor. The objects `M` of `A` for which `T.obj M` preserves
monomorphisms are closed under coproducts preserved by `T`, provided coproducts of monomorphisms
of that shape are monomorphisms in `E`, and under retracts. A projective object `P` is a retract
of the coproduct of copies of a separator `G` indexed by `G ⟶ P`, when this coproduct exists. So
if `T` preserves this coproduct and coproducts of monomorphisms of this shape are monomorphisms in
`E`, it suffices to check the separator.

Faithful functors reflect rigidity of endomorphisms, and equivalences transfer
the `StrongEpiCategory` property.

Restricting an epimorphism of functors along a functor gives an epimorphism, if the target category
has pushouts.

## Main results

* `CategoryTheory.Functor.eq_id_of_isIso`, `CategoryTheory.Functor.eq_id_of_mono`, and
  `CategoryTheory.Functor.eq_id_of_epi`: reflection of endomorphism rigidity.
* `CategoryTheory.Functor.strongEpiCategory_imp_of_isEquivalence`: transfer of `StrongEpiCategory`.
* `CategoryTheory.Functor.preservesMonomorphisms_obj_sigma`: closure under coproducts.
* `CategoryTheory.Functor.preservesMonomorphisms_obj_of_projective`: if `T.obj G` preserves
  monomorphisms for a separator `G`, then so does `T.obj P` for a projective `P`, provided the
  coproduct of copies of `G` indexed by `G ⟶ P` exists and is preserved by `T`, and coproducts of
  monomorphisms of this shape are monomorphisms in `E`.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {A D E : Type*} [Category* A] [Category* D] [Category* E]

/-- A subobject of `F.obj X` whose domain belongs to the essential image lifts over
`X` if `F` is full and reflects monomorphisms. -/
theorem exists_mono_of_mem_essImage (F : A ⥤ D) [F.Full] [F.ReflectsMonomorphisms]
    {X : A} {Y : D} (i : Y ⟶ F.obj X) [Mono i] (hY : F.essImage Y) :
    ∃ (Z : A) (j : Z ⟶ X) (_ : Mono j) (e : F.obj Z ≅ Y), e.hom ≫ i = F.map j := by
  obtain ⟨Z, ⟨e⟩⟩ := hY
  obtain ⟨j, hj⟩ := F.map_surjective (e.hom ≫ i)
  exact ⟨Z, j, F.mono_of_mono_map (by rw [hj]; infer_instance), e, hj.symm⟩

/-- Let `T : A ⥤ D ⥤ E` preserve, in its first variable, the coproduct of a family `M`, and let
coproducts of monomorphisms of this shape in `E` be monomorphisms. If each `T.obj (M i)` preserves
monomorphisms, then so does `T.obj (∐ M)`. -/
theorem preservesMonomorphisms_obj_sigma (T : A ⥤ D ⥤ E) {ι : Type*} (M : ι → A)
    [HasCoproduct M] [(MorphismProperty.monomorphisms E).IsStableUnderCoproductsOfShape ι]
    [∀ X : D, PreservesColimit (Discrete.functor M) (T.flip.obj X)]
    [∀ i, (T.obj (M i)).PreservesMonomorphisms] :
    (T.obj (∐ M)).PreservesMonomorphisms where
  preserves {X Y} f _ := by
    -- The image of the coproduct cofan is a coproduct cofan.
    have (Z : D) : HasCoproduct fun i ↦ (T.flip.obj Z).obj (M i) :=
      HasColimit.mk ⟨_, isColimitCofanMkObjOfIsColimit (T.flip.obj Z) M _
        (coproductIsCoproduct M)⟩
    have h : sigmaComparison (T.flip.obj X) M ≫ (T.obj (∐ M)).map f =
        (Limits.Sigma.map fun i ↦ (T.obj (M i)).map f :
          (∐ fun i ↦ (T.flip.obj X).obj (M i)) ⟶ ∐ fun i ↦ (T.flip.obj Y).obj (M i)) ≫
            sigmaComparison (T.flip.obj Y) M :=
      Sigma.hom_ext _ _ fun i ↦ by
        rw [ι_comp_sigmaComparison_assoc, Limits.Sigma.ι_map_assoc, ι_comp_sigmaComparison]
        exact ((T.map (Sigma.ι M i)).naturality f).symm
    rw [← IsIso.eq_inv_comp] at h
    rw [h]
    infer_instance

/-- Let `G` be a separator of `A` and `P` a projective object. If `T.obj G` preserves
monomorphisms, `T` preserves in its first variable the coproduct of copies of `G` indexed by
`G ⟶ P`, and coproducts of monomorphisms of this shape in `E` are monomorphisms, then `T.obj P`
preserves monomorphisms. -/
theorem preservesMonomorphisms_obj_of_projective (T : A ⥤ D ⥤ E) {G : A} (hG : IsSeparator G)
    (P : A) [Projective P] [HasCoproduct fun _ : G ⟶ P ↦ G]
    [(MorphismProperty.monomorphisms E).IsStableUnderCoproductsOfShape (G ⟶ P)]
    [∀ X : D, PreservesColimit (Discrete.functor fun _ : G ⟶ P ↦ G) (T.flip.obj X)]
    [(T.obj G).PreservesMonomorphisms] :
    (T.obj P).PreservesMonomorphisms :=
  have := preservesMonomorphisms_obj_sigma T fun _ : G ⟶ P ↦ G
  .ofRetract ((hG.retractSigma P).map T)

/-- If the target category has pushouts, the restriction of an epimorphism of functors along a
functor `H` is an epimorphism. -/
instance epi_whiskerLeft [HasPushouts E] (H : A ⥤ D) {F G : D ⥤ E} (f : F ⟶ G) [Epi f] :
    Epi (whiskerLeft H f) :=
  (NatTrans.epi_iff_epi_app _).2 fun X ↦ by rw [whiskerLeft_app]; infer_instance

/-- A faithful functor reflects the property that every endomorphism isomorphism is the identity. -/
theorem eq_id_of_isIso {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Faithful] (hD : ∀ {Y : D} (g : Y ⟶ Y) [IsIso g], g = 𝟙 Y)
    {X : C} (f : X ⟶ X) [IsIso f] : f = 𝟙 X :=
  F.map_injective ((hD (F.map f)).trans (F.map_id X).symm)

/-- A faithful functor preserving monomorphisms reflects the property that every
endomorphism monomorphism is the identity. -/
theorem eq_id_of_mono {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Faithful] [F.PreservesMonomorphisms]
    (hD : ∀ {Y : D} (g : Y ⟶ Y) [Mono g], g = 𝟙 Y)
    {X : C} (f : X ⟶ X) [Mono f] : f = 𝟙 X :=
  F.map_injective ((hD (F.map f)).trans (F.map_id X).symm)

/-- A faithful functor preserving epimorphisms reflects the property that every
endomorphism epimorphism is the identity. -/
theorem eq_id_of_epi {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Faithful] [F.PreservesEpimorphisms]
    (hD : ∀ {Y : D} (g : Y ⟶ Y) [Epi g], g = 𝟙 Y)
    {X : C} (f : X ⟶ X) [Epi f] : f = 𝟙 X :=
  F.map_injective ((hD (F.map f)).trans (F.map_id X).symm)

/-- An equivalence of categories transfers `StrongEpiCategory`. -/
theorem strongEpiCategory_imp_of_isEquivalence {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.IsEquivalence] [StrongEpiCategory C] : StrongEpiCategory D where
  strongEpi_of_epi {X Y} f _ := by
    have : Epi (F.inv.map f) := F.inv.map_epi f
    have : StrongEpi (F.inv.map f) := strongEpi_of_epi _
    exact (F.inv.strongEpi_map_iff_strongEpi_of_isEquivalence f).mp inferInstance

end CategoryTheory.Functor
