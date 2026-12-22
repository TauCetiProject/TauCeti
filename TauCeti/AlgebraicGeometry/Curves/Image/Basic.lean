/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Scheme-theoretic images of proper integral curves

When a map from a proper integral curve to a separated scheme locally of finite type over the
ground field is nonconstant, meaning that its scheme-theoretic image has more than one point,
that image is again a proper integral curve.

## References

* Adapted from QPainleve (Apache-2.0),
  [Curves/Image](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Curves/Image.lean).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {k : Type u} [Field k] {C Y : Scheme.{u}}
  [C.Over (Spec (.of k))] [C.IsCurveOver k] [Y.Over (Spec (.of k))]

/-- The nonconstant scheme-theoretic image of a proper integral curve over a field in a
separated, locally finite type scheme over that field is again a proper integral curve. -/
theorem isCurveOver_image_of_not_subsingleton [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] (i : C ⟶ Y) [i.IsOver (Spec (.of k))]
    (hi : ¬ Subsingleton i.image) : i.image.IsCurveOver k := by
  have : IsProper (i ≫ Y ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have : IsProper i := .of_comp i (Y ↘ Spec (.of k))
  have : IsProper (i.toImage ≫ i.imageι) := by rw [i.toImage_imageι]; infer_instance
  have : IsProper i.toImage := .of_comp i.toImage i.imageι
  have : IsProper (i.toImage ≫ i.imageι ≫ Y ↘ Spec (.of k)) := by
    rwa [i.toImage_imageι_assoc]
  have hproper : IsProper (i.image ↘ Spec (.of k)) :=
    IsProper.of_comp_surjective i.toImage (i.imageι ≫ Y ↘ Spec (.of k))
  have hle : topologicalKrullDim i.image ≤ 1 :=
    (i.toImage.isClosedMap.specializingMap.topologicalKrullDim_le_of_surjective
      i.toImage.surjective).trans_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  have hpos : 0 < topologicalKrullDim i.image :=
    lt_of_le_of_ne
      ((WithBot.coe_le_coe.mpr (zero_le : (0 : ℕ∞) ≤ _)).trans
        (TauCeti.coheight_le_topologicalKrullDim (i.toImage (genericPoint C))))
      (fun h ↦ hi (TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp h.symm))
  refine Scheme.isCurveOver_iff.mpr ⟨inferInstance, hproper, hle.antisymm ?_⟩
  exact le_of_not_gt fun h ↦ hpos.not_ge
    ((ENat.WithBot.lt_add_one_iff (m := 0)).mp (by simpa using h))

end AlgebraicGeometry.Scheme.Hom
