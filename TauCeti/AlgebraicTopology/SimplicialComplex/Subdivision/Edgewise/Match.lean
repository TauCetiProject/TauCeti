/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Subcomplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph

/-!
# Matching maps on edgewise subdivisions
-/

section

public section

open Set Function AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TauCeti

variable {α ι X : Type*} [LinearOrder α] [LinearOrder ι] {B : AbstractSimplicialComplex α}
  {K : AbstractSimplicialComplex ι} {i : α ↪o ι} {k : ℕ} [DecidableEq (K.EdgewiseVertex k)]

/-- Refining the ambient complex and the matching subcomplex at the same positive depth
does not change the image of the matching domain in the original realization. -/
theorem range_comp_edgewiseSubdivisionRealizationMap_ofMapLE
    (hi : B.toPreAbstractSimplicialComplex.map i ≤ K.toPreAbstractSimplicialComplex)
    (hk : k ≠ 0) (f : Realization K → X) :
    range (f ∘ edgewiseSubdivisionRealizationMap K k ∘
      (SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) hi)).realizationMap) =
    range (f ∘ (SimplicialMap.ofMapLE i hi).realizationMap) := by
  have hcom :
      f ∘ edgewiseSubdivisionRealizationMap K k ∘
          (SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) hi)).realizationMap =
        (f ∘ (SimplicialMap.ofMapLE i hi).realizationMap) ∘
          edgewiseSubdivisionRealizationMap B k := by
    funext x
    simp only [comp_apply, edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE]
  rw [hcom, (edgewiseSubdivisionRealizationMap_surjective (K := B) hk).range_comp]

end TauCeti

end

end
