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

/-- Composing with an integral morphism of ambient schemes preserves relative normalization.
The inverse is the descent of `f.toNormalization` along the normalization of `f ≫ g`. -/
noncomputable def normalizationCompIntegralIso : f.normalization ≅ (f ≫ g).normalization := by
  let p := (f ≫ g).normalizationDesc f g rfl
  let a := f.normalizationDesc (f ≫ g).toNormalization p (by simp [p])
  let b := (f ≫ g).normalizationDesc f.toNormalization (f.fromNormalization ≫ g) (by simp)
  have hb : b ≫ f.fromNormalization = p := by
    apply normalization.hom_ext (f ≫ g) _ _ g
    · simp [b, p]
    · simp [b]
    · simp [p]
  refine ⟨a, b, ?_, ?_⟩
  · apply normalization.hom_ext f _ _ f.fromNormalization
    · simp [a, b]
    · simp [Category.assoc, hb, a]
    · simp
  · apply normalization.hom_ext (f ≫ g) _ _ (f ≫ g).fromNormalization
    · simp [a, b]
    · have ha : a ≫ (f ≫ g).fromNormalization = f.fromNormalization ≫ g := by
        rw [← (f ≫ g).normalizationDesc_comp f g rfl, ← Category.assoc]
        simp [a, p]
      rw [Category.assoc, ha]
      simp [b]
    · simp

/-- The inverse comparison is the canonical descent to the original relative normalization. -/
theorem normalizationCompIntegralIso_inv :
    (f.normalizationCompIntegralIso g).inv =
      (f ≫ g).normalizationDesc f.toNormalization (f.fromNormalization ≫ g) (by simp) :=
  (rfl)

/-- The comparison carries the canonical map from the source to the new normalization. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationCompIntegralIso_hom :
    f.toNormalization ≫ (f.normalizationCompIntegralIso g).hom = (f ≫ g).toNormalization := by
  simp [normalizationCompIntegralIso]

/-- The inverse comparison carries the canonical map from the source to the original
normalization. -/
@[reassoc (attr := simp)]
theorem toNormalization_normalizationCompIntegralIso_inv :
    (f ≫ g).toNormalization ≫ (f.normalizationCompIntegralIso g).inv = f.toNormalization := by
  rw [normalizationCompIntegralIso_inv]
  simp

/-- The inverse comparison lies over the original ambient scheme, using its canonical
integral projection from the normalization of the composite. -/
@[reassoc (attr := simp)]
theorem normalizationCompIntegralIso_inv_fromNormalization :
    (f.normalizationCompIntegralIso g).inv ≫ f.fromNormalization =
      (f ≫ g).normalizationDesc f g rfl := by
  apply normalization.hom_ext (f ≫ g) _ _ g
  · simp
  · simp [normalizationCompIntegralIso_inv]
  · simp

/-- The comparison lies over the new ambient scheme. -/
@[reassoc (attr := simp)]
theorem normalizationCompIntegralIso_hom_fromNormalization :
    (f.normalizationCompIntegralIso g).hom ≫ (f ≫ g).fromNormalization =
      f.fromNormalization ≫ g := by
  rw [← Iso.eq_inv_comp]
  simp

end AlgebraicGeometry.Scheme.Hom
