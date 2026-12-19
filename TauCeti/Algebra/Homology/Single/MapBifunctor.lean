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
(`HomologicalComplex.mapBifunctorMapObjSingleHomologyIso`). For instance, the first and third
terms of the Künneth sequence of `M[0]` and a complex `L`, built from the tensor product and from
`Tor₁` of the homology of `M[0]` and of `L`, are the tensor product and `Tor₁` of `M` and the
homology of `L`.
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

end HomologicalComplex
