/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive

/-!
# Comparing composite functors on homological complexes

A natural isomorphism between two composite functors preserving zero morphisms
induces a comparison between their successive actions on homological complexes.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Iso

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms C'] [HasZeroMorphisms D']
  {F : C ⥤ D} {G : D ⥤ D'} {H : C ⥤ C'} {K : C' ⥤ D'}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [H.PreservesZeroMorphisms] [K.PreservesZeroMorphisms]
  {ι : Type*} (e : F ⋙ G ≅ H ⋙ K) (c : ComplexShape ι)

/-- An isomorphism of composites induces an isomorphism of the composites of the associated
functors on complexes. -/
def mapHomologicalComplexCompCompIso :
    F.mapHomologicalComplex c ⋙ G.mapHomologicalComplex c ≅
      H.mapHomologicalComplex c ⋙ K.mapHomologicalComplex c :=
  Functor.mapHomologicalComplexCompIso e c ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ K)) c).symm

/-- Factor the comparison through the functor on complexes induced by `H ⋙ K`. -/
theorem mapHomologicalComplexCompCompIso_def :
    mapHomologicalComplexCompCompIso e c = Functor.mapHomologicalComplexCompIso e c ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ K)) c).symm :=
  (rfl)

/-- The comparison in degree `i` is the original isomorphism at the object in degree `i`. -/
@[simp]
theorem mapHomologicalComplexCompCompIso_hom_app_f (L : HomologicalComplex C c) (i : ι) :
    ((mapHomologicalComplexCompCompIso e c).hom.app L).f i = e.hom.app (L.X i) := by
  simp [mapHomologicalComplexCompCompIso]

/-- The inverse comparison in degree `i` is the inverse isomorphism at that object. -/
@[simp]
theorem mapHomologicalComplexCompCompIso_inv_app_f (L : HomologicalComplex C c) (i : ι) :
    ((mapHomologicalComplexCompCompIso e c).inv.app L).f i = e.inv.app (L.X i) := by
  simp [mapHomologicalComplexCompCompIso]

end CategoryTheory.Iso
