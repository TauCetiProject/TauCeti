/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Functor.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone

/-!
# Additive functors and the mixed complex of a cyclic object

An additive functor `F : C ⥤ D` commutes with every operator on a cyclic object `X` of `C`: the
Hochschild differential `b`, the signed cyclic operator `T`, the norm `N` and the extra degeneracy
`s`. Hence it sends the mixed complex of `X` to the mixed complex of `X.map F`.

## Main definitions

* `TauCeti.CyclicObject.mapHochschildComplexIso`: `F` commutes with the Hochschild complex.
* `TauCeti.CyclicObject.mapMixedComplexIso`: `F` commutes with the mixed complex, naturally in `X`
  (`TauCeti.CyclicObject.mapMixedComplexIso_hom_naturality`).
-/

public section

open CategoryTheory Limits HomologicalComplex Simplicial
open ComplexShape (embeddingDownNatDownInt_f)

local notation "e" => ComplexShape.embeddingDownNatDownInt

namespace TauCeti.CyclicObject

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (X : CyclicObject C) (F : C ⥤ D) [F.Additive]

/-- An additive functor commutes with the signed cyclic operator. -/
lemma map_cyclicOperator_asHom (n : ℕ) : ((X.map F).toPrecyclic.cyclicOperator n).asHom =
    F.map (X.toPrecyclic.cyclicOperator n).asHom := by
  rw [PrecyclicObject.cyclicOperator_asHom, PrecyclicObject.cyclicOperator_asHom, F.map_zsmul]
  -- The rotation of `X.map F` is the image of that of `X` by definition (`map_t`).
  rfl

/-- An additive functor commutes with the cyclic norm. -/
lemma map_cyclicNorm_asHom (n : ℕ) : ((X.map F).toPrecyclic.cyclicNorm n).asHom =
    F.map (X.toPrecyclic.cyclicNorm n).asHom := by
  have h (i : ℕ) : ((X.map F).toPrecyclic.cyclicOperator n ^ i).asHom =
      F.map (X.toPrecyclic.cyclicOperator n ^ i).asHom := by
    induction i with
    | zero => exact (F.map_id _).symm
    | succ i ih =>
      rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, F.map_comp, ih,
        map_cyclicOperator_asHom]
      -- The terms of `X.map F` are the images of those of `X` by definition.
      rfl
  simp only [PrecyclicObject.cyclicNorm_def, End.sum_asHom, F.map_sum, h]
  -- as above
  rfl

/-- An additive functor commutes with the Hochschild differential. -/
lemma map_hochschildBoundary (n : ℕ) : (X.map F).toPrecyclic.hochschildBoundary n =
    F.map (X.toPrecyclic.hochschildBoundary n) := by
  simp only [PrecyclicObject.hochschildBoundary_def, F.map_sum, F.map_zsmul]
  -- The faces of `X.map F` are the images of those of `X` by definition.
  rfl

/-- An additive functor commutes with Connes' operator `(1 - T) s N`. -/
lemma map_connesOperator (n : ℕ) :
    ((X.map F).toPrecyclic.cyclicNorm n).asHom ≫ (X.map F).extraDegeneracy n ≫
        (1 - (X.map F).toPrecyclic.cyclicOperator (n + 1)).asHom =
      F.map ((X.toPrecyclic.cyclicNorm n).asHom ≫ X.extraDegeneracy n ≫
        (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom) := by
  rw [map_cyclicNorm_asHom, map_extraDegeneracy, End.sub_asHom, map_cyclicOperator_asHom,
    End.sub_asHom, F.map_comp, F.map_comp, F.map_sub, End.one_asHom, End.one_asHom, F.map_id]
  -- The terms of `X.map F` are the images of those of `X` by definition.
  rfl

/-- An additive functor sends the Hochschild complex of `X` to that of `X.map F`. -/
def mapHochschildComplexIso :
    (F.mapHomologicalComplex _).obj X.toPrecyclic.hochschildComplex ≅
      (X.map F).toPrecyclic.hochschildComplex :=
  Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    rintro _ n rfl
    refine (Category.id_comp _).trans (.trans ?_ (Category.comp_id _).symm)
    rw [PrecyclicObject.hochschildComplex_d, map_hochschildBoundary,
      Functor.mapHomologicalComplex_obj_d, PrecyclicObject.hochschildComplex_d])

@[simp]
lemma mapHochschildComplexIso_hom_f (n : ℕ) : (X.mapHochschildComplexIso F).hom.f n = 𝟙 _ := (rfl)

@[simp]
lemma mapHochschildComplexIso_inv_f (n : ℕ) : (X.mapHochschildComplexIso F).inv.f n = 𝟙 _ := (rfl)

variable [HasZeroObject C] [HasZeroObject D]

/-- **Additive functors commute with the mixed complex of a cyclic object.** -/
noncomputable def mapMixedComplexIso :
    F.mapMixedComplex.obj X.mixedComplex ≅ (X.map F).mixedComplex :=
  MixedComplex.isoMk
    (mapExtendIso F X.toPrecyclic.hochschildComplex e ≪≫
      (ComplexShape.Embedding.extendFunctor e D).mapIso (X.mapHochschildComplexIso F)) fun i j ↦ by
    by_cases hij : i + 1 = j
    · obtain ⟨n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
      · obtain rfl : j = (n + 1 : ℕ) := hij.symm
        rw [mixedComplex_B, map_connesOperator, Functor.mapMixedComplex_obj_B, mixedComplex_B]
        -- The complexes underlying the two mixed complexes are the extensions of the Hochschild
        -- complexes by definition, and `mapHochschildComplexIso` is the identity in every degree.
        exact mapExtendIso_hom_comp_extendMap_f_comp F e (X.mapHochschildComplexIso F).hom
          (embeddingDownNatDownInt_f n) (embeddingDownNatDownInt_f (n + 1))
          ((Category.id_comp _).trans (Category.comp_id _).symm)
      · exact (F.map_isZero (isZero_extend_embeddingDownNatDownInt_X _ hi)).eq_of_src _ _
    · rw [MixedComplex.shape_B _ i j hij, MixedComplex.shape_B _ i j hij, zero_comp, comp_zero]

/-- The chain map underlying `mapMixedComplexIso` is the identification of the Hochschild
complexes, extended by zero to negative degrees. -/
@[simp]
lemma mapMixedComplexIso_hom_hom : (X.mapMixedComplexIso F).hom.hom =
    (mapExtendIso F X.toPrecyclic.hochschildComplex e).hom ≫
      extendMap (X.mapHochschildComplexIso F).hom e := (rfl)

/-- In natural degrees, the inverse of `mapMixedComplexIso` is the identity of the terms of
`X.map F`, up to the identifications `HomologicalComplex.extendXIso`. -/
lemma mapMixedComplexIso_inv_hom_f (n : ℕ) : (X.mapMixedComplexIso F).inv.hom.f n =
    ((X.map F).toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).hom ≫
      F.map (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv := by
  have h : (X.mapMixedComplexIso F).inv.hom =
      extendMap (X.mapHochschildComplexIso F).inv e ≫
        (mapExtendIso F X.toPrecyclic.hochschildComplex e).inv := rfl
  rw [h, comp_f, extendMap_f _ e (embeddingDownNatDownInt_f n),
    mapExtendIso_inv_f F _ e (embeddingDownNatDownInt_f n), mapHochschildComplexIso_inv_f]
  simp

/-- The isomorphism `mapMixedComplexIso` is natural in the cyclic object. -/
@[reassoc]
lemma mapMixedComplexIso_hom_naturality {X Y : CyclicObject C} (f : X ⟶ Y) :
    F.mapMixedComplex.map (mixedComplexMap f) ≫ (Y.mapMixedComplexIso F).hom =
      (X.mapMixedComplexIso F).hom ≫
        mixedComplexMap (X := X.map F) (Y := Y.map F) (((whiskering C D).obj F).map f) := by
  have h : (F.mapHomologicalComplex _).map
        (PrecyclicObject.hochschildComplexMap (toPrecyclicMap f)) ≫
          (Y.mapHochschildComplexIso F).hom =
      (X.mapHochschildComplexIso F).hom ≫
        PrecyclicObject.hochschildComplexMap (toPrecyclicMap (((whiskering C D).obj F).map f)) := by
    ext n
    have h : F.map ((PrecyclicObject.hochschildComplexMap (toPrecyclicMap f)).f n) =
        (PrecyclicObject.hochschildComplexMap
          (toPrecyclicMap (((whiskering C D).obj F).map f))).f n := by
      rw [PrecyclicObject.hochschildComplexMap_f, PrecyclicObject.hochschildComplexMap_f,
        toPrecyclicMap_app, toPrecyclicMap_app]
      -- The components of the whiskered morphism are the images of those of `f` by definition.
      rfl
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)
  apply MixedComplex.hom_ext
  -- The complexes underlying the mixed complexes are the extensions of the Hochschild complexes by
  -- definition, so the identities are composed as terms.
  refine .trans ?_ (congrArg ((X.mapMixedComplexIso F).hom.hom ≫ ·) (mixedComplexMap_hom
    (X := X.map F) (Y := Y.map F) (((whiskering C D).obj F).map f)).symm)
  refine (congrArg (fun g ↦ (F.mapHomologicalComplex _).map g ≫ (Y.mapMixedComplexIso F).hom.hom)
    (mixedComplexMap_hom f)).trans ?_
  exact (mapExtendIso_hom_naturality_assoc F e _ _).trans <|
    (congrArg (_ ≫ ·) ((extendMap_comp _ _ e).symm.trans
      ((congrArg (extendMap · e) h).trans (extendMap_comp _ _ e)))).trans
        (Category.assoc _ _ _).symm

/-- The inverse of `mapMixedComplexIso` is natural in the cyclic object. -/
@[reassoc]
lemma mapMixedComplexIso_inv_naturality {X Y : CyclicObject C} (f : X ⟶ Y) :
    mixedComplexMap (X := X.map F) (Y := Y.map F) (((whiskering C D).obj F).map f) ≫
        (Y.mapMixedComplexIso F).inv =
      (X.mapMixedComplexIso F).inv ≫ F.mapMixedComplex.map (mixedComplexMap f) := by
  rw [Iso.comp_inv_eq, Category.assoc, mapMixedComplexIso_hom_naturality, Iso.inv_hom_id_assoc]

end TauCeti.CyclicObject
