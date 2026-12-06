/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization

/-!
# Relative normalization and integral changes of ambient scheme

For a quasi-compact quasi-separated morphism `f : X ⟶ Y` and an integral morphism
`g : Y ⟶ Z`, the relative normalizations of `Y` and `Z` in `X` are canonically isomorphic.
The isomorphism respects the maps from `X` and the projections to `Z`.

In particular, a finite change of ambient scheme does not change a normalized closure,
provided the morphism from the original source is retained. This applies even when the
ambient map identifies points or has nilpotents: no birationality, reducedness or normality
assumption on the ambient schemes is needed.

The construction uses the universal property of relative normalization, in both directions.
The integral projection to `Z` factors canonically through `Y`; that factor is integral as
well, so the two universal properties give inverse morphisms.

## References

* The Stacks Project, Tag 035I, the universal property of relative normalization.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  (g : Y ⟶ Z) [IsIntegralHom g]

/-- The forward comparison of relative normalizations for an integral change of ambient scheme. -/
noncomputable def normalizationCompIntegralHom : f.normalization ⟶ (f ≫ g).normalization :=
  f.normalizationDesc (f ≫ g).toNormalization ((f ≫ g).normalizationDesc f g rfl) (by simp)

/-- The inverse comparison is the descent to the original relative normalization. -/
noncomputable def normalizationCompIntegralInv : (f ≫ g).normalization ⟶ f.normalization :=
  (f ≫ g).normalizationDesc f.toNormalization (f.fromNormalization ≫ g) (by simp)

/-- The forward comparison carries the canonical map from the source to the new normalization. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationCompIntegralHom :
    f.toNormalization ≫ f.normalizationCompIntegralHom g = (f ≫ g).toNormalization := by
  simp [normalizationCompIntegralHom]

/-- The inverse comparison carries the canonical map from the source to the original
normalization. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationCompIntegralInv :
    (f ≫ g).toNormalization ≫ f.normalizationCompIntegralInv g = f.toNormalization := by
  simp [normalizationCompIntegralInv]

/-- The inverse comparison lies over the original ambient scheme, using its canonical
integral projection from the normalization of the composite. -/
@[reassoc (attr := simp)]
theorem normalizationCompIntegralInv_fromNormalization :
    f.normalizationCompIntegralInv g ≫ f.fromNormalization =
      (f ≫ g).normalizationDesc f g rfl := by
  apply normalization.hom_ext (f ≫ g) _ _ g
  · simp
  · simp [normalizationCompIntegralInv]
  · simp

/-- The forward comparison lies over the original ambient scheme through the canonical descent. -/
@[reassoc (attr := simp)]
theorem normalizationCompIntegralHom_normalizationDesc :
    f.normalizationCompIntegralHom g ≫ (f ≫ g).normalizationDesc f g rfl =
      f.fromNormalization := by
  simp [normalizationCompIntegralHom]

/-- The forward comparison lies over the new ambient scheme. -/
@[reassoc (attr := simp)]
theorem normalizationCompIntegralHom_fromNormalization :
    f.normalizationCompIntegralHom g ≫ (f ≫ g).fromNormalization =
      f.fromNormalization ≫ g := by
  rw [← (f ≫ g).normalizationDesc_comp f g rfl, ← Category.assoc]
  simp

/-- Composing with an integral morphism of ambient schemes preserves relative normalization.
The maps are the canonical descents in each direction. -/
noncomputable def normalizationCompIntegralIso : f.normalization ≅ (f ≫ g).normalization where
  hom := f.normalizationCompIntegralHom g
  inv := f.normalizationCompIntegralInv g
  hom_inv_id := by
    apply normalization.hom_ext f _ _ f.fromNormalization
    · simp
    · simp
    · simp
  inv_hom_id := by
    apply normalization.hom_ext (f ≫ g) _ _ (f ≫ g).fromNormalization
    · simp
    · simp
    · simp

/-- The forward map of the comparison is the canonical forward descent. -/
theorem normalizationCompIntegralIso_hom :
    (f.normalizationCompIntegralIso g).hom = f.normalizationCompIntegralHom g :=
  (rfl)

/-- The inverse map of the comparison is the canonical inverse descent. -/
theorem normalizationCompIntegralIso_inv :
    (f.normalizationCompIntegralIso g).inv = f.normalizationCompIntegralInv g :=
  (rfl)

/-- The comparison carries the canonical map from the source to the new normalization. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationCompIntegralIso_hom :
    f.toNormalization ≫ (f.normalizationCompIntegralIso g).hom = (f ≫ g).toNormalization := by
  simp only [normalizationCompIntegralIso_hom, toNormalization_normalizationCompIntegralHom]

/-- The inverse comparison carries the canonical map from the source to the original
normalization. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationCompIntegralIso_inv :
    (f ≫ g).toNormalization ≫ (f.normalizationCompIntegralIso g).inv = f.toNormalization := by
  simp only [normalizationCompIntegralIso_inv, toNormalization_normalizationCompIntegralInv]

/-- The inverse comparison lies over the original ambient scheme, using its canonical
integral projection from the normalization of the composite. -/
@[reassoc (attr := simp)]
theorem normalizationCompIntegralIso_inv_fromNormalization :
    (f.normalizationCompIntegralIso g).inv ≫ f.fromNormalization =
      (f ≫ g).normalizationDesc f g rfl := by
  simp only [normalizationCompIntegralIso_inv, normalizationCompIntegralInv_fromNormalization]

/-- The comparison lies over the new ambient scheme. -/
@[reassoc (attr := simp)]
theorem normalizationCompIntegralIso_hom_fromNormalization :
    (f.normalizationCompIntegralIso g).hom ≫ (f ≫ g).fromNormalization =
      f.fromNormalization ≫ g := by
  simp only [normalizationCompIntegralIso_hom, normalizationCompIntegralHom_fromNormalization]

end AlgebraicGeometry.Scheme.Hom
