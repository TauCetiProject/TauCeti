/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.CategoryTheory.GradedObject.Monoidal

/-!
# Bifunctors applied to the homology of a single complex

The homology of the single complex `M[0]` on an object `M` is `M` in degree `0` and zero in every
other degree. So for a bifunctor `F` which vanishes when its first argument does, the coproduct
`⨁_{p + q = n} F(Hᵖ(M[0]), Y^q)` defining `CategoryTheory.GradedObject.mapBifunctorMapObj` reduces
to its single summand `F(M, Yⁿ)` with `p = 0`
(`HomologicalComplex.mapBifunctorMapObjSingleHomologyIso`). In the same way, for a bifunctor which
vanishes when its second argument does, `⨁_{p + q = n} F(Xᵖ, H^q(M[0]))` reduces to `F(Xⁿ, M)`
(`HomologicalComplex.mapBifunctorMapObjHomologySingleIso`), naturally in `X` and `M`
(`HomologicalComplex.mapBifunctorMapObjHomologySingleIso_hom_naturality`). For instance, the first
and third terms of the Künneth sequence of `M[0]` and a complex `L`, built from the tensor product
and from `Tor₁` of the homology of `M[0]` and of `L`, are the tensor product and `Tor₁` of `M` and
the homology of `L`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [HasZeroObject C₁] [HasZeroMorphisms D]
  {I : Type*} [AddMonoid I] [DecidableEq I] (c : ComplexShape I) (M : C₁)
  (Y : GradedObject I C₂) (F : C₁ ⥤ C₂ ⥤ D)
  (hF : ∀ Z : C₁, IsZero Z → ∀ Y, IsZero ((F.obj Z).obj Y))
  [GradedObject.HasMap (((GradedObject.mapBifunctor F I I).obj
    (fun p ↦ ((single C₁ c 0).obj M).homology p)).obj Y) (fun x ↦ x.1 + x.2)]

/-- The coproduct over `p + q = n` of the terms `F(Hᵖ(M[0]), Y^q)`, for a bifunctor `F` which
vanishes when its first argument does, is the single summand `F(M, Yⁿ)` with `p = 0`. -/
def mapBifunctorMapObjSingleHomologyIso (n : I) :
    GradedObject.mapBifunctorMapObj F (fun x ↦ x.1 + x.2)
        (fun p ↦ ((single C₁ c 0).obj M).homology p) Y n ≅ (F.obj M).obj (Y n) :=
  haveI := GradedObject.isIso_ιMapBifunctorMapObj_of_isZero F (fun x : I × I ↦ x.1 + x.2)
    (fun p ↦ ((single C₁ c 0).obj M).homology p) Y (zero_add n)
      fun p q hpq hne ↦ hF _ (isZero_single_obj_homology _ _ _ _ fun hp ↦ hne (by simp_all)) _
  (asIso (GradedObject.ιMapBifunctorMapObj F (fun x : I × I ↦ x.1 + x.2)
    (fun p ↦ ((single C₁ c 0).obj M).homology p) Y 0 n n (zero_add n))).symm ≪≫
    (F.mapIso (singleObjHomologySelfIso c 0 M)).app (Y n)

/-- On the summand with `p = 0`, the identification
`HomologicalComplex.mapBifunctorMapObjSingleHomologyIso` is induced by the identification of
`H⁰(M[0])` with `M`. -/
@[reassoc (attr := simp)]
lemma ι_mapBifunctorMapObjSingleHomologyIso_hom (n : I) :
    GradedObject.ιMapBifunctorMapObj F (fun x : I × I ↦ x.1 + x.2)
        (fun p ↦ ((single C₁ c 0).obj M).homology p) Y 0 n n (zero_add n) ≫
      (mapBifunctorMapObjSingleHomologyIso c M Y F hF n).hom =
    (F.map (singleObjHomologySelfIso c 0 M).hom).app (Y n) := by
  simp [mapBifunctorMapObjSingleHomologyIso]

/-- The inverse of `HomologicalComplex.mapBifunctorMapObjSingleHomologyIso` is the inclusion of the
summand with `p = 0`. -/
lemma mapBifunctorMapObjSingleHomologyIso_inv (n : I) :
    (mapBifunctorMapObjSingleHomologyIso c M Y F hF n).inv =
      (F.map (singleObjHomologySelfIso c 0 M).inv).app (Y n) ≫
        GradedObject.ιMapBifunctorMapObj F (fun x : I × I ↦ x.1 + x.2)
          (fun p ↦ ((single C₁ c 0).obj M).homology p) Y 0 n n (zero_add n) := by
  simp [mapBifunctorMapObjSingleHomologyIso]

section Right

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₂] [HasZeroObject C₂] [HasZeroMorphisms D]
  {I : Type*} [AddMonoid I] [DecidableEq I] (c : ComplexShape I) (X : GradedObject I C₁) (M : C₂)
  (F : C₁ ⥤ C₂ ⥤ D) (hF : ∀ X : C₁, ∀ Z : C₂, IsZero Z → IsZero ((F.obj X).obj Z))
  [GradedObject.HasMap (((GradedObject.mapBifunctor F I I).obj X).obj
    (fun q ↦ ((single C₂ c 0).obj M).homology q)) (fun x ↦ x.1 + x.2)]

/-- The coproduct over `p + q = n` of the terms `F(Xᵖ, H^q(M[0]))`, for a bifunctor `F` which
vanishes when its second argument does, is the single summand `F(Xⁿ, M)` with `q = 0`. -/
def mapBifunctorMapObjHomologySingleIso (n : I) :
    GradedObject.mapBifunctorMapObj F (fun x ↦ x.1 + x.2) X
        (fun q ↦ ((single C₂ c 0).obj M).homology q) n ≅ (F.obj (X n)).obj M :=
  haveI := GradedObject.isIso_ιMapBifunctorMapObj_of_isZero F (fun x : I × I ↦ x.1 + x.2)
    X (fun q ↦ ((single C₂ c 0).obj M).homology q) (add_zero n)
      fun p q hpq hne ↦ hF _ _ (isZero_single_obj_homology _ _ _ _ fun hq ↦ hne (by simp_all))
  (asIso (GradedObject.ιMapBifunctorMapObj F (fun x : I × I ↦ x.1 + x.2)
    X (fun q ↦ ((single C₂ c 0).obj M).homology q) n 0 n (add_zero n))).symm ≪≫
    (F.obj (X n)).mapIso (singleObjHomologySelfIso c 0 M)

/-- On the summand with `q = 0`, the identification
`HomologicalComplex.mapBifunctorMapObjHomologySingleIso` is induced by the identification of
`H⁰(M[0])` with `M`. -/
@[reassoc (attr := simp)]
lemma ι_mapBifunctorMapObjHomologySingleIso_hom (n : I) :
    GradedObject.ιMapBifunctorMapObj F (fun x : I × I ↦ x.1 + x.2)
        X (fun q ↦ ((single C₂ c 0).obj M).homology q) n 0 n (add_zero n) ≫
      (mapBifunctorMapObjHomologySingleIso c X M F hF n).hom =
    (F.obj (X n)).map (singleObjHomologySelfIso c 0 M).hom := by
  simp [mapBifunctorMapObjHomologySingleIso]

/-- The inverse of `HomologicalComplex.mapBifunctorMapObjHomologySingleIso` is the inclusion of the
summand with `q = 0`. -/
lemma mapBifunctorMapObjHomologySingleIso_inv (n : I) :
    (mapBifunctorMapObjHomologySingleIso c X M F hF n).inv =
      (F.obj (X n)).map (singleObjHomologySelfIso c 0 M).inv ≫
        GradedObject.ιMapBifunctorMapObj F (fun x : I × I ↦ x.1 + x.2)
          X (fun q ↦ ((single C₂ c 0).obj M).homology q) n 0 n (add_zero n) := by
  simp [mapBifunctorMapObjHomologySingleIso]

variable {X M} in
/-- `HomologicalComplex.mapBifunctorMapObjHomologySingleIso` is natural in `X` and in `M`. -/
@[reassoc]
lemma mapBifunctorMapObjHomologySingleIso_hom_naturality {X' : GradedObject I C₁} {M' : C₂}
    [GradedObject.HasMap (((GradedObject.mapBifunctor F I I).obj X').obj
      (fun q ↦ ((single C₂ c 0).obj M').homology q)) (fun x ↦ x.1 + x.2)]
    (φ : X ⟶ X') (f : M ⟶ M') (n : I) :
    GradedObject.mapBifunctorMapMap F (fun x : I × I ↦ x.1 + x.2) φ
        (fun q ↦ homologyMap ((single C₂ c 0).map f) q) n ≫
      (mapBifunctorMapObjHomologySingleIso c X' M' F hF n).hom =
    (mapBifunctorMapObjHomologySingleIso c X M F hF n).hom ≫
      (F.map (φ n)).app M ≫ (F.obj (X' n)).map f := by
  rw [← cancel_epi (mapBifunctorMapObjHomologySingleIso c X M F hF n).inv, Iso.inv_hom_id_assoc,
    mapBifunctorMapObjHomologySingleIso_inv]
  simp only [Category.assoc, GradedObject.ι_mapBifunctorMapMap_assoc,
    ι_mapBifunctorMapObjHomologySingleIso_hom, ← Functor.map_comp,
    singleObjHomologySelfIso_hom_naturality, NatTrans.naturality_assoc, Iso.inv_hom_id_assoc]

end Right

end HomologicalComplex
