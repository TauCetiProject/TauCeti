/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.Equivalence
public import TauCeti.AlgebraicTopology.DGNerve.Zero
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic

/-!
# Special cases of mapping cones and cocones in the dg nerve

The cone and cocone of an identity are zero vertices of the dg nerve of cochain complexes.
For a map with zero source or zero target, the corresponding edge equivalence identifies
the cone with the target complex or with the shift of the source complex, respectively.
These cases describe the cone and cocone diagrams at zero objects.
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits CochainComplex HomologicalComplex

namespace TauCeti.dgNerve

variable {R : Type v} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

variable (R) in
/-- The mapping cone of an identity is a zero vertex of the dg nerve of complexes. -/
theorem isZeroVertex_mappingCone_id (K : CochainComplex C ℤ) [HasHomotopyCofiber (𝟙 K)] :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm (mappingCone (𝟙 K))) :=
  isZeroVertex_cochainComplex_of_homotopy_id_zero R
    (homotopyCofiber.homotopyToZeroOfId K fun j ↦ ⟨j - 1, by simp⟩)

variable (R) in
/-- The mapping cocone of an identity is a zero vertex of the dg nerve of complexes. -/
theorem isZeroVertex_mappingCocone_id (K : CochainComplex C ℤ) [HasHomotopyCofiber (𝟙 K)] :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm (mappingCocone (𝟙 K))) :=
  -- The shifted homotopy is typed on the shifted cone `(mappingCone (𝟙 K))⟦-1⟧`, which is
  -- `mappingCocone (𝟙 K)` only up to unfolding.
  isZeroVertex_cochainComplex_of_homotopy_id_zero R
    (((Homotopy.ofEq (CategoryTheory.Functor.map_id _ _).symm).trans
      (Homotopy.shift (K := mappingCone (𝟙 K)) (L := mappingCone (𝟙 K))
        (homotopyCofiber.homotopyToZeroOfId K fun j ↦ ⟨j - 1, by simp⟩) (-1))).trans
        (Homotopy.ofEq (Functor.map_zero _ _ _)))

/-- If `K` is zero, the edge from `L` to the mapping cone of `g : K ⟶ L` in the cone triangle is an
equivalence. -/
theorem isEquivalence_edgeMk_inr_of_isZero {K L : CochainComplex C ℤ} (hK : IsZero K) (g : K ⟶ L)
    [HasHomotopyCofiber g] :
    (edgeMk R (CochainComplex C ℤ)
      (cochainHomLinearEquivDGCycles R _ _ (mappingCone.inr g))).IsEquivalence := by
  have := mappingCone.isIso_inr_of_isZero g hK
  rw [isEquivalence_edgeMk_cochainComplex_iff]
  infer_instance

variable [HasBinaryBiproducts C]

/-- If `L` is zero, the third morphism of the mapping cone triangle of `g : K ⟶ L` is an equivalence
from the mapping cone to the cochain shift `K⟦1⟧`. -/
theorem isEquivalence_edgeMk_triangle_mor₃_of_isZero {K L : CochainComplex C ℤ} (hL : IsZero L)
    (g : K ⟶ L) :
    (edgeMk R (CochainComplex C ℤ) (cochainHomLinearEquivDGCycles R _ _
      (mappingCone.triangle g).mor₃)).IsEquivalence := by
  have := mappingCone.isIso_triangle_mor₃_of_isZero g hL
  rw [isEquivalence_edgeMk_cochainComplex_iff]
  infer_instance

end TauCeti.dgNerve
