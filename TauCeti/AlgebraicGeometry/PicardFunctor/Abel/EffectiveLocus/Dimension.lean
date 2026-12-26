/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.EffectiveLocus
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Representability
import TauCeti.AlgebraicGeometry.Hilbert.Curve.Geometry
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Addition
import TauCeti.AlgebraicGeometry.PicardFunctor.FinitePresentation
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian
import TauCeti.Topology.KrullDimension.Basic

/-!
# The dimension of the locus of effective classes

Let `X` be a smooth proper geometrically connected curve of genus `g` over a field `k`, with or
without a rational point, and let `W_d ⊆ Picᵈ_{X/k}` be the locus of effective classes. This file
proves that `W_d` has dimension `min d g`.

The upper bounds hold because `W_d` is an image of the `d`-dimensional scheme of effective divisors
of degree `d` and lies in the `g`-dimensional scheme `Picᵈ_{X/k}`. For the lower bound, every
effective divisor of degree `d + 1` is, over an extension of the field, the sum of one of degree `d`
and a point. So `W_{d+1}` lies in the image of `W_d ×_k X` under addition, and
`dim W_{d+1} ≤ dim W_d + 1`. Since `W_g` is all of `Pic^g_{X/k}`, which has dimension `g`,
descending from `g` to `d` gives `dim W_d ≥ d` for `d ≤ g`. The argument does not use that the Abel
morphism is birational onto `W_d`.

## Main declarations

* `TauCeti.AlgebraicGeometry.topologicalKrullDim_effectivePicardLocus_succ_le`:
  `dim W_{d+1} ≤ dim W_d + 1`;
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_effectivePicardLocus_of_le_genus`: `W_d` has
  dimension `d` for `d ≤ g`;
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_effectivePicardLocus`: `W_d` has dimension
  `min d g`.

## References

* J. S. Milne, *Abelian varieties* (2008), Part III, *Jacobian varieties*, Section 6.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

section Step

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] (d : ℕ)

attribute [local instance] isRepresentableHilbertFunctorCurve

/-- The addition `W_d ×_k X ⟶ Picᵈ⁺¹_{X/k}` of the class of a point of the curve to an effective
class of degree `d`. -/
private def effectivePicardLocusAddPoint :
    effectivePicardLocus f d ⊗ Over.mk f ⟶ picardComponent f ((d + 1 : ℕ) : ℤ) :=
  (effectivePicardLocusι f d ⊗ₘ abelMorphismOfDegree f (curveDegreeOneRepresentableBy f)
      (picardComponentRepresentableBy f (1 : ℕ))) ≫
    picardComponentAdd f d (1 : ℕ) ((d + 1 : ℕ) : ℤ) (Nat.cast_add d 1).symm

/-- Adding a point to a divisor of degree `d` and taking classes is the addition of the class of
the point on `W_d`. -/
private theorem toEffectivePicardLocus_comp_effectivePicardLocusAddPoint :
    (toEffectivePicardLocus f d ▷ Over.mk f) ≫ effectivePicardLocusAddPoint f d =
      (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f d).effectiveCartierAddition
          (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f (d + 1)) ≫
        hilbertAbelMorphism f (d + 1) := by
  rw [hilbertAbelMorphism_def, effectiveCartierAddition_comp_abelMorphismOfDegree,
    effectivePicardLocusAddPoint, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    toEffectivePicardLocus_comp_effectivePicardLocusι, Category.id_comp, hilbertAbelMorphism_def]

/-- `W_{d+1}` lies in the image of `W_d ×_k X` under addition. -/
private theorem range_effectivePicardLocusι_succ_subset :
    Set.range (effectivePicardLocusι f (d + 1)).left ⊆
      Set.range (effectivePicardLocusAddPoint f d).left := by
  let s := (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f
    d).effectiveCartierAddition
      (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f (d + 1))
  have hs : Function.Surjective s.left := s.left.surjective
  rw [range_effectivePicardLocusι, ← hs.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
    ← Over.comp_left, ← toEffectivePicardLocus_comp_effectivePicardLocusAddPoint, Over.comp_left,
    Scheme.Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

private theorem isProper_effectivePicardLocus_tensor_hom :
    IsProper (effectivePicardLocus f d ⊗ Over.mk f).hom := by
  simp only [Over.tensorObj_hom, Over.mk_hom]
  infer_instance

private theorem isProper_effectivePicardLocusAddPoint :
    IsProper (effectivePicardLocusAddPoint f d).left := by
  have := isProper_picardComponent_of_field f ((d + 1 : ℕ) : ℤ)
  have : IsProper ((effectivePicardLocusAddPoint f d).left ≫
      (picardComponent f ((d + 1 : ℕ) : ℤ)).hom) := by
    rw [Over.w]
    exact isProper_effectivePicardLocus_tensor_hom f d
  exact .of_comp _ (picardComponent f ((d + 1 : ℕ) : ℤ)).hom

/-- The product `W_d ×_k X` has dimension at most `dim W_d + 1`. -/
private theorem topologicalKrullDim_effectivePicardLocus_tensor_le :
    topologicalKrullDim (effectivePicardLocus f d ⊗ Over.mk f).left ≤
      topologicalKrullDim (effectivePicardLocus f d).left + (1 : ℕ) := by
  have := isProper_effectivePicardLocus_tensor_hom f d
  have : IsNoetherian (effectivePicardLocus f d ⊗ Over.mk f).left :=
    isNoetherian_of_finiteType (effectivePicardLocus f d ⊗ Over.mk f).hom
  have : RelativeDimensionLE 1 (fst (effectivePicardLocus f d) (Over.mk f)).left := by
    simp only [Over.fst_left, Over.mk_hom]
    infer_instance
  exact topologicalKrullDim_le_add_of_relativeDimensionLE
    (fst (effectivePicardLocus f d) (Over.mk f)).left

/-- **Adding a point raises the dimension of the locus of effective classes by at most one**:
`dim W_{d+1} ≤ dim W_d + 1`. -/
theorem topologicalKrullDim_effectivePicardLocus_succ_le :
    topologicalKrullDim (effectivePicardLocus f (d + 1)).left ≤
      topologicalKrullDim (effectivePicardLocus f d).left + (1 : ℕ) := by
  let a := (effectivePicardLocusAddPoint f d).left
  let i := (effectivePicardLocusι f (d + 1)).left
  have : IsProper a := isProper_effectivePicardLocusAddPoint f d
  have hsub : Set.range i ⊆ Set.range a := range_effectivePicardLocusι_succ_subset f d
  have hcl : IsClosed (Set.range a) := a.isClosedMap.isClosed_range
  -- The image of the addition map is a closed subset, and it contains a copy of `W_{d+1}`.
  have hi : Topology.IsInducing fun x ↦ (⟨i x, hsub ⟨x, rfl⟩⟩ : Set.range a) :=
    .of_comp (i.continuous.subtype_mk _) continuous_subtypeVal i.isEmbedding.isInducing
  have ha : IsClosedMap (Set.rangeFactorization a) := fun F hF ↦ by
    rw [hcl.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed, ← Set.image_comp]
    exact a.isClosedMap F hF
  have := hcl.isClosedEmbedding_subtypeVal.quasiSober
  exact hi.topologicalKrullDim_le.trans
    ((ha.specializingMap.topologicalKrullDim_le_of_surjective
      Set.rangeFactorization_surjective).trans
        (topologicalKrullDim_effectivePicardLocus_tensor_le f d))

/-- Raising the degree by `n` raises the dimension of the locus of effective classes by at most
`n`. -/
theorem topologicalKrullDim_effectivePicardLocus_add_le (n : ℕ) :
    topologicalKrullDim (effectivePicardLocus f (d + n)).left ≤
      topologicalKrullDim (effectivePicardLocus f d).left + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (topologicalKrullDim_effectivePicardLocus_succ_le f (d + n)).trans ?_
    rw [Nat.cast_add n 1, ← add_assoc]
    gcongr

end Step

section Genus

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))] (d : ℕ)

variable {d} in
/-- In degrees at least the genus `g`, the locus of effective classes has dimension `g`, since it is
the whole Picard component. -/
theorem topologicalKrullDim_effectivePicardLocus_of_genus_le (hd : X.genus k ≤ d) :
    topologicalKrullDim (effectivePicardLocus (X ↘ Spec (.of k)) d).left = X.genus k := by
  have := (isIso_effectivePicardLocusι_iff k X d).mpr hd
  rw [← topologicalKrullDim_picardComponent_of_field k X d]
  exact (effectivePicardLocusι (X ↘ Spec (.of k)) d).left.homeomorph.isHomeomorph
    |>.topologicalKrullDim_eq

variable {d} in
/-- **In degrees `d` at most the genus, the locus `W_d` of effective classes has
dimension `d`.** -/
theorem topologicalKrullDim_effectivePicardLocus_of_le_genus (hd : d ≤ X.genus k) :
    topologicalKrullDim (effectivePicardLocus (X ↘ Spec (.of k)) d).left = d := by
  refine (topologicalKrullDim_effectivePicardLocus_le (X ↘ Spec (.of k)) d).antisymm ?_
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hd
  have h := topologicalKrullDim_effectivePicardLocus_add_le (X ↘ Spec (.of k)) d n
  rw [topologicalKrullDim_effectivePicardLocus_of_genus_le k X hn.le, hn, Nat.cast_add] at h
  exact ENat.WithBot.add_le_add_natCast_right_iff.mp h

/-- **The dimension of the locus of effective classes.** On a curve of genus `g`, the locus `W_d` of
effective classes of degree `d` has dimension `min d g`. -/
theorem topologicalKrullDim_effectivePicardLocus :
    topologicalKrullDim (effectivePicardLocus (X ↘ Spec (.of k)) d).left =
      (min d (X.genus k) : ℕ) := by
  rcases le_total d (X.genus k) with hd | hd
  · rw [min_eq_left hd, topologicalKrullDim_effectivePicardLocus_of_le_genus k X hd]
  · rw [min_eq_right hd, topologicalKrullDim_effectivePicardLocus_of_genus_le k X hd]

end Genus

end

end TauCeti.AlgebraicGeometry
