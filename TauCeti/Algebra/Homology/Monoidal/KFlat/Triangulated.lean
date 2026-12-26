/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Shift
import TauCeti.Algebra.Homology.Bifunctor.Cone
import TauCeti.Algebra.Homology.DerivedCategory.MappingCone

/-!
# Exactness of tensoring with a K-flat complex

In an abelian monoidal preadditive category with total tensor products of cochain complexes,
tensoring with a fixed K-flat complex is triangulated on the derived category.
The signed comparison `Functor.mapBifunctorTriangle₂Iso` identifies the image of each
mapping cone triangle with the cone triangle of the image, including the connecting map.
-/

open CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasDerivedCategory C] [∀ K L : CochainComplex C ℤ, HomologicalComplex.HasTensor K L]

/-- Tensoring on the left with a K-flat complex induces an exact functor on the derived
category with the signed shift comparison. -/
public instance CochainComplex.kFlatTensor_isTriangulated (P : CochainComplex C ℤ) [P.IsKFlat] :
    P.kFlatTensor.IsTriangulated :=
  P.kFlatTensor.isTriangulated_of_mapTriangle_mappingCone_triangle
    ((MonoidalCategory.curriedTensor C).map₂CochainComplex.obj P) P.kFlatTensorModelIso fun f ↦ by
      simpa only [Functor.map₂HomologicalComplex_obj_map] using
        ((MonoidalCategory.curriedTensor C).mapBifunctorTriangle₂Iso P f).symm
