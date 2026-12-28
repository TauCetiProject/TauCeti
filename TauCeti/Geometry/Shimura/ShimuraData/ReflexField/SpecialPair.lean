/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.ReflexField.Torus
public import TauCeti.Geometry.Shimura.ShimuraData.SpecialPair

/-!
# Reflex fields and special pairs

The reflex field `E(T, h)` of a special pair of a pure Shimura datum `(G, X)` contains the reflex
field `E(G, X)`. It is the field over which the reciprocity law at the special point is stated.

The field `E(T, h)` is the field of definition of the individual cocharacter `μ_h` of `G_ℂ`, so it
depends only on `h` and not on the torus `T` through which `h` factors. If a morphism of data
`(G, X) → (G', X')` sends `h` to `h'`, then `E(T', h') ⊆ E(T, h)` for all special pairs `(T, h)` and
`(T', h')` over the two points.

See J. S. Milne, *Introduction to Shimura varieties*, §12, Definition 12.5 and Remark 12.3.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Shimura.PureDatum

variable {D D' : PureDatum}

/-- The reflex field of a pure Shimura datum is contained in that of each of its special pairs. -/
theorem SpecialPair.reflexField_le (P : D.SpecialPair) : D.reflexField ≤ P.datum.reflexField :=
  P.inclusion.reflexField_le

/-- The cocharacter `μ_h` of a special pair `(T, h)` is the cocharacter of the torus datum followed
by the inclusion of the torus. -/
theorem SpecialPair.cocharacter_point (P : D.SpecialPair) :
    cocharacter P.point = baseChangeMap (K := ℂ) P.inclusion.comap ≫
      cocharacter (ofTorus.point P.torus P.lift) := by
  rw [← P.inclusion_mapPoint (ofTorus.point P.torus P.lift), cocharacter_mapPoint]

/-- The automorphisms of `ℂ` fixing the reflex field `E(T, h)` of a special pair are exactly those
fixing the cocharacter `μ_h` of `G_ℂ`. -/
theorem SpecialPair.mem_fixingSubgroup_reflexField_iff (P : D.SpecialPair) (σ : Gal(ℂ/ℚ)) :
    σ ∈ P.datum.reflexField.fixingSubgroup ↔
      CocharacterClass.scalarConjCocharacter σ (cocharacter P.point) = cocharacter P.point := by
  have hs : Function.Surjective P.inclusion.comap.hom := by
    rw [inclusion_comap]
    exact CommHopfAlgCat.mkQuotient_surjective _ _
  have : Epi (baseChangeMap (K := ℂ) P.inclusion.comap) :=
    ConcreteCategory.epi_of_surjective _ (baseChangeMap_surjective _ hs)
  rw [mem_fixingSubgroup_reflexField_ofTorus_iff, cocharacter_point,
    CocharacterClass.scalarConjCocharacter_baseChangeMap_comp, cancel_epi]

/-- **Reflex fields of special pairs under a morphism of data.** If a morphism
`f : (G, X) → (G', X')` sends the point of a special pair `P` to the point of a special pair `Q`,
then the reflex field of `Q` is contained in that of `P`. No relation between the tori is needed. -/
theorem SpecialPair.reflexField_le_of_mapPoint_eq {P : D.SpecialPair} {Q : D'.SpecialPair}
    (f : D ⟶ D') (hf : f.mapPoint P.point = Q.point) :
    Q.datum.reflexField ≤ P.datum.reflexField := by
  rw [reflexField_le_iff, ← fixingSubgroup_reflexField]
  intro σ hσ
  rw [mem_fixingSubgroup_reflexField_iff] at hσ ⊢
  rw [← hf, cocharacter_mapPoint, CocharacterClass.scalarConjCocharacter_baseChangeMap_comp, hσ]

/-- **The reflex field `E(T, h)` depends only on `h`**, and not on the torus `T`. -/
theorem SpecialPair.reflexField_eq_of_point_eq {P Q : D.SpecialPair} (h : P.point = Q.point) :
    P.datum.reflexField = Q.datum.reflexField :=
  le_antisymm (reflexField_le_of_mapPoint_eq (𝟙 D) (by simp [h]))
    (reflexField_le_of_mapPoint_eq (𝟙 D) (by simp [h]))

end TauCeti.Shimura.PureDatum
