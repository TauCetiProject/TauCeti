/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Picard.Thickening
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.FormallySmooth
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.AtPoint
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Curves.SeparablePoint
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.ComponentBaseChange

/-!
# Infinitesimal lifting for the Picard scheme of a curve

Over a field, a line-bundle class on a proper integral curve with discrete valuation
rings at the codimension-one points lifts along a nilpotent thickening of affine
parameter schemes. A rational point and rigidity
identify the relative Picard sheaf with the quotient of the actual line-bundle classes.
This gives formal smoothness of every representative and smoothness when locally of
finite presentation. Lifting preserves the pointwise degree because the thickening is
surjective on points, so each separately represented degree component is formally smooth.
For a geometrically connected curve without a rational point, the degree-zero component is still
smooth, since smoothness descends from a finite separable extension over which the curve has one.

## Main declarations

* `relativePicardFppfSheaf_map_surjective_of_curve`: lift sections of the Picard sheaf
  along affine nilpotent thickenings.
* `formallySmooth_of_relativePicardFppfSheaf_representableBy`: formal smoothness of a
  representative of the relative Picard sheaf.
* `smooth_picardScheme_of_curve`: smoothness of a locally finitely presented Picard scheme.
* `smooth_picardComponent_of_curve`: smoothness of a locally finitely presented degree
  component, including degree zero, independently of the rest of the Picard scheme.
* `smooth_picardComponent_zero_of_geometricallyConnected`: smoothness of a locally finite type
  degree-zero component of a smooth proper geometrically connected curve, with no rational
  point assumed; the curve has one over a finite separable extension, and smoothness descends.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry

noncomputable section

section Curve

variable {k : Type u} [Field k] (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

local notation "f" => (C ↘ Spec (CommRingCat.of k))

variable {s : Spec (.of k) ⟶ C}

/-- Sections of the Picard sheaf of a pointed proper integral curve with codimension-one DVRs
lift along nilpotent thickenings of affine test schemes. -/
theorem relativePicardFppfSheaf_map_surjective_of_curve
    (hs : s ≫ f = 𝟙 _)
    {T T' : Over (Spec (.of k))} [IsAffine T'.left]
    (i : T ⟶ T') [IsClosedImmersion i.left] (h : IsNilpotent i.left.ker) :
    Function.Surjective ((relativePicardFppfSheaf f).obj.map i.op) := by
  have := isIso_relativePicardToFppfSheaf_of_hasTrivialRigidifiedAutomorphisms f s hs
    (hasTrivialRigidifiedAutomorphisms_of_universallyClosed f s hs)
  intro x
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((relativePicardToFppfSheaf f).app (op T))).surjective x
  obtain ⟨a, rfl⟩ := relativePicardAddPresheafMk_surjective f (op T) a
  obtain ⟨A, hA⟩ := LineBundleClass.pullback_surjective_over_of_curve C i h a
  refine ⟨(relativePicardToFppfSheaf f).app (op T') (relativePicardAddPresheafMk f (op T') A), ?_⟩
  rw [relativePicardFppfSheaf_map_toFppfSheaf_mk, hA]

/-- Restriction along an affine nilpotent thickening is surjective on degree-`d` Picard sections.
Any lift of a section has the same degree because the thickening is surjective on points. -/
theorem relativePicardDegreeFppfSheaf_map_surjective_of_curve (hs : s ≫ f = 𝟙 _) (d : ℤ)
    {T T' : Over (Spec (.of k))} [IsAffine T'.left]
    (i : T ⟶ T') [IsClosedImmersion i.left] (h : IsNilpotent i.left.ker) :
    Function.Surjective ((relativePicardDegreeFppfSheaf f d).obj.map i.op) := by
  rw [relativePicardDegreeFppfSheaf_obj]
  have := isThickening_of_isNilpotent_ker i.left h
  intro σ
  obtain ⟨τ, hτ⟩ := relativePicardFppfSheaf_map_surjective_of_curve C hs i h σ.val
  have hdeg : τ ∈ (relativePicardDegreeFppfSubfunctor f d).obj (op T') := by
    rw [mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq]
    intro t
    obtain ⟨x, rfl⟩ := i.left.surjective t
    calc
      _ = relativePicardFppfSheafDegree f ((relativePicardFppfSheaf f).obj.map i.op τ) x :=
        (relativePicardFppfSheafDegree_map f i.op τ x).symm
      _ = d := by
        rw [hτ]
        exact (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f σ.val).mp σ.property x
  exact ⟨⟨τ, hdeg⟩, Subtype.ext hτ⟩

end Curve

section Curve

variable {k : Type u} [Field k] (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

local notation "f" => (C ↘ Spec (CommRingCat.of k))

variable {s : Spec (.of k) ⟶ C} (hs : s ≫ (C ↘ Spec (.of k)) = 𝟙 _)

include hs

/-- A representative of the relative Picard sheaf of a pointed proper integral curve with
codimension-one DVRs is formally smooth over the ground field. -/
theorem formallySmooth_of_relativePicardFppfSheaf_representableBy {P : Over (Spec (.of k))}
    (r : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy P) :
    FormallySmooth P.hom :=
  FormallySmooth.of_representableBy r fun i ↦
    relativePicardFppfSheaf_map_surjective_of_curve C hs i
      (IsFirstOrderThickening.isNilpotent_ker i.left)

/-- A locally finitely presented Picard scheme of a pointed proper integral curve with
codimension-one DVRs is smooth over the ground field. -/
theorem smooth_picardScheme_of_curve [HasPicardScheme f]
    [LocallyOfFinitePresentation (picardScheme f).hom] : Smooth (picardScheme f).hom := by
  have := formallySmooth_of_relativePicardFppfSheaf_representableBy C hs
    (picardSchemeRepresentableBy f)
  exact smooth_of_formallySmooth _

/-- A represented degree component for a pointed proper integral curve with
codimension-one DVRs is formally smooth over the ground field. -/
theorem formallySmooth_picardComponent_of_curve (d : ℤ) [HasPicardComponent f d] :
    FormallySmooth (picardComponent f d).hom :=
  FormallySmooth.of_representableBy (picardComponentRepresentableBy f d) (by
    intro T T' hAffine i hi
    rw [← relativePicardDegreeFppfSheaf_obj f d]
    exact relativePicardDegreeFppfSheaf_map_surjective_of_curve C hs d i
      (IsFirstOrderThickening.isNilpotent_ker i.left))

/-- A locally finitely presented degree component for a pointed proper integral curve with
codimension-one DVRs is smooth over the ground field. -/
theorem smooth_picardComponent_of_curve (d : ℤ) [HasPicardComponent f d]
    [LocallyOfFinitePresentation (picardComponent f d).hom] :
    Smooth (picardComponent f d).hom := by
  have := formallySmooth_picardComponent_of_curve C hs d
  exact smooth_of_formallySmooth _

end Curve

variable {k : Type u} [Field k] {C : Scheme.{u}} (f : C ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [ConnectedSpace C] {s : Spec (.of k) ⟶ C}

/-- The Picard sheaf of a pointed smooth proper connected curve lifts along
nilpotent thickenings of affine test schemes. -/
theorem relativePicardFppfSheaf_map_surjective_of_smooth_curve
    (hs : s ≫ f = 𝟙 _)
    {T T' : Over (Spec (.of k))} [IsAffine T'.left]
    (i : T ⟶ T') [IsClosedImmersion i.left] (h : IsNilpotent i.left.ker) :
    Function.Surjective ((relativePicardFppfSheaf f).obj.map i.op) := by
  let : C.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 f›
  have := Scheme.IsCurveOver.of_smooth_of_connected k C
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 f
  have := isDiscreteValuationRing_stalk_of_smooth k (X := C)
  exact relativePicardFppfSheaf_map_surjective_of_curve C hs i h

/-- A locally finitely presented Picard scheme of a pointed smooth proper
connected curve over a field is smooth. -/
theorem smooth_picardScheme_of_smooth_curve (hs : s ≫ f = 𝟙 _) [HasPicardScheme f]
    [LocallyOfFinitePresentation (picardScheme f).hom] : Smooth (picardScheme f).hom := by
  let : C.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 f›
  have := Scheme.IsCurveOver.of_smooth_of_connected k C
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 f
  have := isDiscreteValuationRing_stalk_of_smooth k (X := C)
  have : HasPicardScheme (C ↘ Spec (.of k)) := ‹HasPicardScheme f›
  have : LocallyOfFinitePresentation (picardScheme (C ↘ Spec (.of k))).hom :=
    ‹LocallyOfFinitePresentation (picardScheme f).hom›
  exact smooth_picardScheme_of_curve C hs

/-- A locally finitely presented degree component for a pointed smooth proper
connected curve over a field is smooth. -/
theorem smooth_picardComponent_of_smooth_curve (hs : s ≫ f = 𝟙 _) (d : ℤ)
    [HasPicardComponent f d] [LocallyOfFinitePresentation (picardComponent f d).hom] :
    Smooth (picardComponent f d).hom := by
  let : C.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 f›
  have := Scheme.IsCurveOver.of_smooth_of_connected k C
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 f
  have := isDiscreteValuationRing_stalk_of_smooth k (X := C)
  have : HasPicardComponent (C ↘ Spec (.of k)) d := ‹HasPicardComponent f d›
  have : LocallyOfFinitePresentation (picardComponent (C ↘ Spec (.of k)) d).hom :=
    ‹LocallyOfFinitePresentation (picardComponent f d).hom›
  exact smooth_picardComponent_of_curve C hs d

omit [ConnectedSpace C] in
/-- **`Pic⁰` of a smooth proper geometrically connected curve over a field is smooth.** If the
degree-zero Picard component of a smooth proper geometrically connected curve `f : C ⟶ Spec k` is
represented by a scheme locally of finite type over `k`, that scheme is smooth over `k`. Unlike
`smooth_picardComponent_of_smooth_curve`, no rational point of the curve is assumed. -/
theorem smooth_picardComponent_zero_of_geometricallyConnected [GeometricallyConnected f]
    [HasPicardComponent f 0] [LocallyOfFiniteType (picardComponent f 0).hom] :
    Smooth (picardComponent f 0).hom := by
  let : C.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 f›
  have : GeometricallyConnected (C ↘ Spec (.of k)) := ‹GeometricallyConnected f›
  have := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of k))
  -- The curve acquires a rational point over a finite separable extension `K / k`. Over `K` the
  -- base change of `Pic⁰` is `Pic⁰` of the pointed curve `C_K`, hence smooth, and smoothness
  -- descends along `Spec K ⟶ Spec k`.
  obtain ⟨K, _, _, _, -, σ, hσ⟩ := C.exists_finiteDimensional_and_isSeparable_and_section (k := k)
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  -- `C ↘ Spec k` is `f` by the choice of `C.Over (Spec k)` above.
  let σ' : Spec (.of K) ⟶ pullback f g := σ
  have hs : (σ' ≫ (pullbackSymmetry f g).hom) ≫ pullback.fst g f = 𝟙 _ := by
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact hσ
  have : ConnectedSpace ↥(pullback g f) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.fst g f)
  -- The degree-zero component of the base change is the base change of `Pic⁰`. Mathlib has no
  -- lemma for the structure morphism of `(Over.pullback g).obj P`, which is by definition
  -- `pullback.snd P.hom g`; the `inferInstanceAs` and the descent step below use this unfolding.
  let e := picardComponentZeroBaseChangeIso f g
  have : LocallyOfFinitePresentation (picardComponent (pullback.fst g f) 0).hom := by
    rw [← Over.w e.hom]
    exact inferInstanceAs
      (LocallyOfFinitePresentation (e.hom.left ≫ pullback.snd (picardComponent f 0).hom g))
  have := smooth_picardComponent_of_smooth_curve (pullback.fst g f) hs 0
  have hsmooth : Smooth ((Over.pullback g).obj (picardComponent f 0)).hom := by
    rw [← Over.w e.inv]
    infer_instance
  -- Smoothness descends along the faithfully flat quasi-compact `Spec K ⟶ Spec k`.
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    hsmooth

end

end TauCeti.AlgebraicGeometry
