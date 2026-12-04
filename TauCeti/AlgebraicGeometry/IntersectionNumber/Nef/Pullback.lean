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
the degree on its image. This proves that pullback along a morphism of proper schemes preserves
nefness. For surjective morphisms, a closed point of the generic fibre lifts each test curve to a
curve of positive degree, so the pullback also detects nefness. Applying these results on the
fibres gives the corresponding relative statements.

## References

* Adapted from QPainleve (Apache-2.0),
  [IntersectionNumber/Nef/Pullback](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/Nef/Pullback.lean).
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {k : Type u} [Field k] {C X Y : Scheme.{u}} [C.Over (Spec (.of k))]
  [C.IsCurveOver k] [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] {a : LineBundleClass Y}

/-- A nef class has nonnegative degree along every morphism over the field from a proper
integral curve. -/
theorem IsNef.intersectionNumber_nonneg_of_isOver
    (ha : IsNef k (Y ↘ Spec (.of k)) a) (i : C ⟶ Y) [i.IsOver (Spec (.of k))] :
    0 ≤ intersectionNumber k i a := by
  by_cases hi : Subsingleton i.image
  · rw [intersectionNumber_eq_zero_of_subsingleton_image k i hi]
  have := i.isCurveOver_image_of_not_subsingleton (k := k) hi
  rw [intersectionNumber_eq_finrank_mul_of_not_subsingleton_image k i hi]
  exact mul_nonneg (Int.natCast_nonneg _) (ha.intersectionNumber_nonneg i.imageι
    (comp_over _ _).symm (Scheme.IsCurveOver.topologicalKrullDim_eq_one k))

omit [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsSeparated (Y ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] in
/-- Nefness on a proper scheme can be tested on all morphisms over the field from proper
integral curves. -/
theorem isNef_iff_intersectionNumber_nonneg [IsProper (Y ↘ Spec (.of k))] :
    IsNef k (Y ↘ Spec (.of k)) a ↔
      ∀ (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] (i : C ⟶ Y)
        [i.IsOver (Spec (.of k))], 0 ≤ intersectionNumber k i a := by
  refine ⟨fun h _ _ _ i _ ↦ h.intersectionNumber_nonneg_of_isOver i, ?_⟩
  intro h
  apply (isNef_iff k _ _).mpr
  intro C _ _ i _ hi hdim
  have : IsProper (C ↘ Spec (.of k)) :=
    hi.symm ▸ inferInstanceAs (IsProper (i ≫ Y ↘ Spec (.of k)))
  have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hdim⟩
  have : i.IsOver (Spec (.of k)) := ⟨hi.symm⟩
  exact h C i

omit [C.Over (Spec (.of k))] [C.IsCurveOver k] in
/-- An invertible sheaf of nef class on a separated scheme locally of finite type over the
field has nef pullback along a morphism from a proper scheme over the field. -/
theorem IsNef.pullback [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (ha : IsNef k (Y ↘ Spec (.of k)) a) (f : X ⟶ Y) [f.IsOver (Spec (.of k))] :
    IsNef k (X ↘ Spec (.of k)) (pullback f a) := by
  apply isNef_iff_intersectionNumber_nonneg.mpr
  intro C _ _ i _
  rw [intersectionNumber_pullback]
  exact ha.intersectionNumber_nonneg_of_isOver (i ≫ f)

omit [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsSeparated (Y ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] in
/-- Pullback along a surjective morphism of proper schemes over a field detects nefness. -/
theorem isNef_pullback_iff_of_surjective [IsProper (Y ↘ Spec (.of k))]
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Surjective f] :
    IsNef k (X ↘ Spec (.of k)) (pullback f a) ↔ IsNef k (Y ↘ Spec (.of k)) a := by
  refine ⟨fun h ↦ (isNef_iff k _ _).mpr ?_, fun h ↦ h.pullback f⟩
  intro C _ _ i _ hi hdim
  have : IsProper (C ↘ Spec (.of k)) :=
    hi.symm ▸ inferInstanceAs (IsProper (i ≫ Y ↘ Spec (.of k)))
  have : C.IsCurveOver k := Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hdim⟩
  let T := Limits.pullback f i
  let r : T ⟶ C := pullback.snd f i
  let l : T ⟶ X := pullback.fst f i
  let : T.Over (Spec (.of k)) := ⟨r ≫ C ↘ Spec (.of k)⟩
  have : r.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsProper (f ≫ Y ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have : IsProper f := .of_comp f (Y ↘ Spec (.of k))
  have : IsProper r := inferInstanceAs (IsProper (pullback.snd f i))
  have : Surjective r := inferInstanceAs (Surjective (pullback.snd f i))
  have hl : l ≫ f = r ≫ i := pullback.condition
  have : l.IsOver (Spec (.of k)) := ⟨by
    rw [← comp_over f (Spec (.of k)), ← Category.assoc, hl, Category.assoc, ← hi]
    rfl⟩
  obtain ⟨I, hI, hdom⟩ := r.exists_isCurveOver_subscheme_of_surjective (k := k)
  let p := I.subschemeι ≫ r
  have : IsFinite p := p.isFinite_of_isDominant_of_isCurveOver (k := k)
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim.le
  have hdeg : 0 < p.toRationalMap.topologicalDegree :=
    (Scheme.RationalMap.topologicalDegree_pos_iff k p.toRationalMap).2
      ((Scheme.IsCurveOver.topologicalKrullDim_eq_one k).trans hdim.symm)
  rw [Scheme.Hom.topologicalDegree_toRationalMap] at hdeg
  have hpos := h.intersectionNumber_nonneg_of_isOver (I.subschemeι ≫ l)
  rw [intersectionNumber_pullback_of_isDominant k p i f
    (by simpa only [p, Category.assoc] using congrArg (I.subschemeι ≫ ·) hl) a] at hpos
  exact nonneg_of_mul_nonneg_right hpos (by exact_mod_cast hdeg)

/-- A relatively nef class pulls back to a relatively nef class along a morphism of
proper schemes over the same base. -/
theorem IsRelNef.pullback {X Y S : Scheme.{u}} {f : Y ⟶ S} [IsProper f] (g : X ⟶ Y)
    [IsProper (g ≫ f)] {a : LineBundleClass Y} (ha : IsRelNef f a) :
    IsRelNef (g ≫ f) (pullback g a) := by
  apply (isRelNef_iff _ _).mpr
  intro s
  let := f.fiberOverSpecResidueField s
  let := (g ≫ f).fiberOverSpecResidueField s
  have : IsProper (f.fiber s ↘ Spec (S.residueField s)) :=
    inferInstanceAs (IsProper (f.fiberToSpecResidueField s))
  have : IsProper ((g ≫ f).fiber s ↘ Spec (S.residueField s)) :=
    inferInstanceAs (IsProper ((g ≫ f).fiberToSpecResidueField s))
  have : (g.fiberCompMap f s).IsOver (Spec (S.residueField s)) :=
    ⟨g.fiberCompMap_fiberToSpecResidueField f s⟩
  -- The absolute pullback lemma presents the residue field as a field carrier.
  have hbase : ((g ≫ f).fiber s ↘ Spec (.of (S.residueField s : Type u))) =
      (g ≫ f).fiberToSpecResidueField s := rfl
  rw [← hbase]
  simpa only [pullback_comp, Scheme.Hom.fiberCompMap_fiberι] using
    ((isRelNef_iff _ _).mp ha s).pullback (g.fiberCompMap f s)

/-- Relative nefness is detected by pullback along a surjective morphism of proper schemes over
the same base. -/
theorem isRelNef_pullback_iff_of_surjective {X Y S : Scheme.{u}} {f : Y ⟶ S} [IsProper f]
    (g : X ⟶ Y) [IsProper (g ≫ f)] [Surjective g] {a : LineBundleClass Y} :
    IsRelNef (g ≫ f) (pullback g a) ↔ IsRelNef f a := by
  refine ⟨fun h ↦ (isRelNef_iff _ _).mpr ?_, fun h ↦ h.pullback g⟩
  intro s
  let := f.fiberOverSpecResidueField s
  let := (g ≫ f).fiberOverSpecResidueField s
  have : IsProper (f.fiber s ↘ Spec (S.residueField s)) :=
    inferInstanceAs (IsProper (f.fiberToSpecResidueField s))
  have : IsProper ((g ≫ f).fiber s ↘ Spec (S.residueField s)) :=
    inferInstanceAs (IsProper ((g ≫ f).fiberToSpecResidueField s))
  have : (g.fiberCompMap f s).IsOver (Spec (S.residueField s)) :=
    ⟨g.fiberCompMap_fiberToSpecResidueField f s⟩
  have : Surjective (g.fiberCompMap f s) :=
    MorphismProperty.of_isPullback (g.isPullback_fiberCompMap f s).flip inferInstance
  have hs : ((g ≫ f).fiber s ↘ Spec (.of (S.residueField s : Type u))) =
      (g ≫ f).fiberToSpecResidueField s := rfl
  have ht : (f.fiber s ↘ Spec (.of (S.residueField s : Type u))) =
      f.fiberToSpecResidueField s := rfl
  rw [← ht]
  apply (isNef_pullback_iff_of_surjective (g.fiberCompMap f s)).mp
  rw [hs]
  simpa only [pullback_comp, Scheme.Hom.fiberCompMap_fiberι] using (isRelNef_iff _ _).mp h s

end TauCeti.AlgebraicGeometry.LineBundleClass
