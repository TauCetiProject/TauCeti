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

* `TauCeti.CyclicObject.mapHochschildComplexIso`: `F` commutes with the Hochschild complex,
  naturally in `X` (`TauCeti.CyclicObject.mapHochschildComplexIso_hom_naturality`).
* `TauCeti.CyclicObject.mapMixedComplexIso`: `F` commutes with the mixed complex, naturally in `X`
  (`TauCeti.CyclicObject.mapMixedComplexIso_hom_naturality`).
-/

public section

open CategoryTheory Limits HomologicalComplex Simplicial AlgebraicTopology
open ComplexShape (embeddingDownNatDownInt_f)

local notation "e" => ComplexShape.embeddingDownNatDownInt

namespace TauCeti.CyclicObject

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (X : CyclicObject C) (F : C ⥤ D) [F.Additive]

-- The terms, faces and rotations of `X.map F` are the images of those of `X` by definition.
attribute [local implicit_reducible] CyclicObject.map whiskering Functor.mapMixedComplex

/-- An additive functor commutes with the signed cyclic operator. -/
@[simp]
lemma map_cyclicOperator_asHom (n : ℕ) : ((X.map F).toPrecyclic.cyclicOperator n).asHom =
    F.map (X.toPrecyclic.cyclicOperator n).asHom := by
  simp [PrecyclicObject.cyclicOperator_asHom, F.map_zsmul]

/-- An additive functor commutes with the cyclic norm. -/
@[simp]
lemma map_cyclicNorm_asHom (n : ℕ) : ((X.map F).toPrecyclic.cyclicNorm n).asHom =
    F.map (X.toPrecyclic.cyclicNorm n).asHom := by
  have h (i : ℕ) : ((X.map F).toPrecyclic.cyclicOperator n ^ i).asHom =
      F.map (X.toPrecyclic.cyclicOperator n ^ i).asHom := by
    induction i with
    | zero => simp
    | succ i ih => simp [pow_succ, ih]
  simp [PrecyclicObject.cyclicNorm_def, h, F.map_sum]

/-- An additive functor sends the Hochschild complex of `X` to that of `X.map F`. It is Mathlib's
comparison of alternating face map complexes. -/
def mapHochschildComplexIso :
    (F.mapHomologicalComplex _).obj X.toPrecyclic.hochschildComplex ≅
      (X.map F).toPrecyclic.hochschildComplex :=
  (F.mapHomologicalComplex _).mapIso X.hochschildComplexIso ≪≫
    (alternatingFaceMapComplexCompMapHomologicalComplexIso F).app X.toSimplicial ≪≫
      (X.map F).hochschildComplexIso.symm

@[simp]
lemma mapHochschildComplexIso_hom_f (n : ℕ) : (X.mapHochschildComplexIso F).hom.f n = 𝟙 _ := by
  simp [mapHochschildComplexIso]

@[simp]
lemma mapHochschildComplexIso_inv_f (n : ℕ) : (X.mapHochschildComplexIso F).inv.f n = 𝟙 _ := by
  simp [mapHochschildComplexIso]

/-- The isomorphism `mapHochschildComplexIso` is natural in the cyclic object. -/
@[reassoc]
lemma mapHochschildComplexIso_hom_naturality {X Y : CyclicObject C} (f : X ⟶ Y) :
    (F.mapHomologicalComplex _).map (PrecyclicObject.hochschildComplexMap (toPrecyclicMap f)) ≫
        (Y.mapHochschildComplexIso F).hom =
      (X.mapHochschildComplexIso F).hom ≫
        PrecyclicObject.hochschildComplexMap (X := (X.map F).toPrecyclic)
          (Y := (Y.map F).toPrecyclic) (toPrecyclicMap (((whiskering C D).obj F).map f)) := by
  have h := (alternatingFaceMapComplexCompMapHomologicalComplexIso F).hom.naturality_assoc
    f.toSimplicial (Y.map F).hochschildComplexIso.inv
  have h' := hochschildComplexIso_hom_naturality (X := X.map F) (Y := Y.map F)
    (((whiskering C D).obj F).map f)
  rw [← Iso.eq_comp_inv] at h'
  simp only [mapHochschildComplexIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, hochschildComplexIso_hom_naturality, Functor.map_comp_assoc, h']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [Functor.comp_map] at h
  rw [h]
  simp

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
        have h : ((X.map F).toPrecyclic.cyclicNorm n).asHom ≫ (X.map F).extraDegeneracy n ≫
              (1 - (X.map F).toPrecyclic.cyclicOperator (n + 1)).asHom =
            F.map ((X.toPrecyclic.cyclicNorm n).asHom ≫ X.extraDegeneracy n ≫
              (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom) := by
          simp [End.sub_asHom]
        rw [mixedComplex_B, h, Functor.mapMixedComplex_obj_B, mixedComplex_B]
        -- The complexes underlying the two mixed complexes are the extensions of the Hochschild
        -- complexes by definition, and `mapHochschildComplexIso` is the identity in every degree.
        exact mapExtendIso_hom_comp_extendMap_f_comp F e (X.mapHochschildComplexIso F).hom
          (embeddingDownNatDownInt_f n) (embeddingDownNatDownInt_f (n + 1))
          (by simp)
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
  -- The inverse of the composite isomorphism is by definition the composite of the inverses.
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
  apply MixedComplex.hom_ext
  rw [MixedComplex.comp_hom, MixedComplex.comp_hom, Functor.mapMixedComplex_map_hom,
    mixedComplexMap_hom, mixedComplexMap_hom, mapMixedComplexIso_hom_hom,
    mapMixedComplexIso_hom_hom, mapExtendIso_hom_naturality_assoc, ← extendMap_comp,
    mapHochschildComplexIso_hom_naturality, extendMap_comp, Category.assoc]

/-- The inverse of `mapMixedComplexIso` is natural in the cyclic object. -/
@[reassoc]
lemma mapMixedComplexIso_inv_naturality {X Y : CyclicObject C} (f : X ⟶ Y) :
    mixedComplexMap (X := X.map F) (Y := Y.map F) (((whiskering C D).obj F).map f) ≫
        (Y.mapMixedComplexIso F).inv =
      (X.mapMixedComplexIso F).inv ≫ F.mapMixedComplex.map (mixedComplexMap f) := by
  rw [Iso.comp_inv_eq, Category.assoc, mapMixedComplexIso_hom_naturality, Iso.inv_hom_id_assoc]

end TauCeti.CyclicObject
