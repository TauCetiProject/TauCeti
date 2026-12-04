/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
import TauCeti.AlgebraicGeometry.Curves.Lift
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.AlgebraicGeometry.IntersectionNumber.ProjectionFormula

/-!
# Pullback of nef line-bundle classes

On a proper scheme over a field, nefness can be tested using morphisms from proper integral
curves. The degree on such a curve is zero when it is contracted and otherwise a multiple of
the degree on its image. This proves that nefness on a separated scheme locally of finite type
pulls back to nefness on any proper scheme mapping to it. For surjective morphisms of proper
schemes, a closed point of the generic fibre lifts each test curve to a curve of positive degree,
so the pullback also detects nefness. Applying these results on the fibres gives the
corresponding relative statements.

## References

* Adapted from QPainleve (Apache-2.0),
  [IntersectionNumber/Nef/Pullback](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/Nef/Pullback.lean).
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

section Absolute

variable {k : Type u} [Field k] {C X Y : Scheme.{u}} {y : Y ⟶ Spec (.of k)}
  {a : LineBundleClass Y}

/-- An integral closed curve in a proper scheme over a field is a proper integral curve over the
field. -/
private theorem isCurveOver_of_isClosedImmersion [IsProper y] [IsIntegral C]
    [C.Over (Spec (.of k))] (i : C ⟶ Y) [IsClosedImmersion i] (hi : C ↘ Spec (.of k) = i ≫ y)
    (hC : topologicalKrullDim C = 1) : C.IsCurveOver k :=
  have : IsProper (C ↘ Spec (.of k)) := hi ▸ inferInstance
  Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hC⟩

/-- A nef class has nonnegative degree along every morphism over the field from a proper
integral curve. -/
theorem IsNef.intersectionNumber_nonneg_of_isCurveOver [IsSeparated y] [LocallyOfFiniteType y]
    (ha : IsNef k y a) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ Y)
    (hi : C ↘ Spec (.of k) = i ≫ y) : 0 ≤ intersectionNumber k i a := by
  let : Y.Over (Spec (.of k)) := ⟨y⟩
  have : IsSeparated (Y ↘ Spec (.of k)) := ‹IsSeparated y›
  have : LocallyOfFiniteType (Y ↘ Spec (.of k)) := ‹LocallyOfFiniteType y›
  have : i.IsOver (Spec (.of k)) := ⟨hi.symm⟩
  by_cases hsub : Subsingleton i.image
  · rw [intersectionNumber_eq_zero_of_subsingleton_image k i hsub]
  have := i.isCurveOver_image_of_not_subsingleton (k := k) hsub
  rw [intersectionNumber_eq_finrank_mul_of_not_subsingleton_image k i hsub]
  exact mul_nonneg (Int.natCast_nonneg _) (ha.intersectionNumber_nonneg i.imageι
    (comp_over _ _).symm (Scheme.IsCurveOver.topologicalKrullDim_eq_one k))

/-- Nefness on a proper scheme can be tested on all morphisms over the field from proper
integral curves. -/
theorem isNef_iff_intersectionNumber_nonneg [IsProper y] :
    IsNef k y a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ Y),
        C ↘ Spec (.of k) = i ≫ y → 0 ≤ intersectionNumber k i a := by
  refine ⟨fun h _ _ _ i hi ↦ h.intersectionNumber_nonneg_of_isCurveOver i hi, fun h ↦ ?_⟩
  refine (isNef_iff k _ _).mpr fun C _ _ i _ hi hC ↦ ?_
  have := isCurveOver_of_isClosedImmersion i hi hC
  exact h C i hi

/-- A nef class on a separated scheme locally of finite type over the field has nef pullback
along a morphism from a proper scheme over the field. -/
theorem IsNef.pullback [IsSeparated y] [LocallyOfFiniteType y] (ha : IsNef k y a) (f : X ⟶ Y)
    [IsProper (f ≫ y)] : IsNef k (f ≫ y) (pullback f a) :=
  isNef_iff_intersectionNumber_nonneg.mpr fun _ _ _ i hi ↦ by
    rw [intersectionNumber_pullback]
    exact ha.intersectionNumber_nonneg_of_isCurveOver (i ≫ f) (hi.trans (Category.assoc _ _ _).symm)

/-- Pullback along a surjective morphism of proper schemes over a field detects nefness. -/
theorem isNef_pullback_iff_of_surjective [IsProper y] (f : X ⟶ Y) [IsProper (f ≫ y)]
    [Surjective f] : IsNef k (f ≫ y) (pullback f a) ↔ IsNef k y a := by
  refine ⟨fun h ↦ (isNef_iff k _ _).mpr ?_, fun h ↦ h.pullback f⟩
  intro C _ _ i _ hi hdim
  have := isCurveOver_of_isClosedImmersion i hi hdim
  let T := Limits.pullback f i
  let r : T ⟶ C := pullback.snd f i
  let l : T ⟶ X := pullback.fst f i
  let : T.Over (Spec (.of k)) := ⟨r ≫ C ↘ Spec (.of k)⟩
  have : r.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsProper f := .of_comp f y
  have : IsProper r := inferInstanceAs (IsProper (pullback.snd f i))
  have : Surjective r := inferInstanceAs (Surjective (pullback.snd f i))
  have hl : l ≫ f = r ≫ i := pullback.condition
  obtain ⟨I, hI, hdom⟩ := r.exists_isCurveOver_subscheme_of_surjective (k := k)
  let p := I.subschemeι ≫ r
  have : IsFinite p := p.isFinite_of_isDominant_of_isCurveOver (k := k)
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim.le
  have hdeg : 0 < p.toRationalMap.topologicalDegree :=
    (Scheme.RationalMap.topologicalDegree_pos_iff k p.toRationalMap).2
      ((Scheme.IsCurveOver.topologicalKrullDim_eq_one k).trans hdim.symm)
  rw [Scheme.Hom.topologicalDegree_toRationalMap] at hdeg
  have hover : I.subscheme ↘ Spec (.of k) = (I.subschemeι ≫ l) ≫ f ≫ y := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp]
    change I.subschemeι ≫ r ≫ C ↘ Spec (.of k) = _
    rw [hi, Category.assoc, reassoc_of% hl]
  have hpos := h.intersectionNumber_nonneg_of_isCurveOver (I.subschemeι ≫ l) hover
  rw [intersectionNumber_pullback_of_isDominant k p i f
    (by simpa only [p, Category.assoc] using congrArg (I.subschemeι ≫ ·) hl) a] at hpos
  exact nonneg_of_mul_nonneg_right hpos (by exact_mod_cast hdeg)

end Absolute

section Relative

variable {X Y S : Scheme.{u}}

/-- Relative nefness of a pullback class, tested fibrewise along the induced morphisms of fibres
`g.fiberCompMap f s` over the fibres of `f`. -/
private theorem isRelNef_comp_pullback_iff (g : X ⟶ Y) (f : Y ⟶ S) (a : LineBundleClass Y) :
    IsRelNef (g ≫ f) (pullback g a) ↔ ∀ s : S, IsNef (S.residueField s)
      (g.fiberCompMap f s ≫ f.fiberToSpecResidueField s)
      (pullback (g.fiberCompMap f s) (pullback (f.fiberι s) a)) := by
  refine (isRelNef_iff _ _).trans (forall_congr' fun s ↦ ?_)
  rw [pullback_comp, ← Scheme.Hom.fiberCompMap_fiberι, ← pullback_comp,
    Scheme.Hom.fiberCompMap_fiberToSpecResidueField]

/-- A relatively nef class for a separated morphism `f` locally of finite type pulls back to a
relatively nef class along a morphism `g` with `g ≫ f` proper. -/
theorem IsRelNef.pullback {f : Y ⟶ S} [IsSeparated f] [LocallyOfFiniteType f] (g : X ⟶ Y)
    [IsProper (g ≫ f)] {a : LineBundleClass Y} (ha : IsRelNef f a) :
    IsRelNef (g ≫ f) (pullback g a) := by
  refine (isRelNef_comp_pullback_iff g f a).mpr fun s ↦ ?_
  have hs := (isRelNef_iff f a).mp ha s
  have : IsSeparated (f.fiberToSpecResidueField s) :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd f (S.fromSpecResidueField s)))
  have : LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField s)))
  have : IsProper (g.fiberCompMap f s ≫ f.fiberToSpecResidueField s) := by
    rw [Scheme.Hom.fiberCompMap_fiberToSpecResidueField]; infer_instance
  exact hs.pullback (g.fiberCompMap f s)

/-- Relative nefness is detected by pullback along a surjective morphism of proper schemes over
the same base. -/
theorem isRelNef_pullback_iff_of_surjective {f : Y ⟶ S} [IsProper f] (g : X ⟶ Y)
    [IsProper (g ≫ f)] [Surjective g] {a : LineBundleClass Y} :
    IsRelNef (g ≫ f) (pullback g a) ↔ IsRelNef f a := by
  refine ⟨fun h ↦ (isRelNef_iff f a).mpr fun s ↦ ?_, fun h ↦ h.pullback g⟩
  have : IsProper (g.fiberCompMap f s ≫ f.fiberToSpecResidueField s) := by
    rw [Scheme.Hom.fiberCompMap_fiberToSpecResidueField]; infer_instance
  have : Surjective (g.fiberCompMap f s) :=
    MorphismProperty.of_isPullback (g.isPullback_fiberCompMap f s).flip inferInstance
  exact (isNef_pullback_iff_of_surjective _).mp ((isRelNef_comp_pullback_iff g f a).mp h s)

end Relative

end TauCeti.AlgebraicGeometry.LineBundleClass
