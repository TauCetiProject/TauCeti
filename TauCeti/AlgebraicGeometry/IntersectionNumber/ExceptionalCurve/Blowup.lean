/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre

import TauCeti.AlgebraicGeometry.Blowup.Ample
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Contractions of exceptional curves factor through blowups

Let `f : X ⟶ Y` be a proper morphism and `I` an ideal sheaf on `Y` whose inverse image
`E = f⁻¹(I)` is an exceptional curve of the first kind on `X`, with `f` an isomorphism over the
complement of `V(I)`. Since `E` is an effective Cartier divisor, the universal property of the
blowup lifts `f` to a morphism `g : X ⟶ Bl_I Y` over `Y`
(`AlgebraicGeometry.Scheme.IdealSheafData.blowupLift`). This file shows that `g` is finite
(`IsExceptionalCurveOfFirstKind.isFinite_blowupLift`), and that it is an isomorphism when `f` is a
modification of a locally Noetherian integral scheme `Y` by a reduced scheme `X` and `Bl_I Y` is
normal (`IsExceptionalCurveOfFirstKind.isIso_blowupLift`): under these hypotheses, `X` is the
blowup `Bl_I Y` along `I`. When `Y` is affine and locally Noetherian, the exceptional ideal of
`Bl_I Y` is ample and pulls back along the finite morphism `g` to the ideal of `E`, so the ideal
sheaf `𝒪_X(-E)` is ample (`IsExceptionalCurveOfFirstKind.isAmple_of_support_compl_le_isoLocus`).

The finiteness is the heart of the argument. Over the complement of `V(I)` the lift is injective.
Over `V(I)` its fibres lie in `E`, and `g` cannot contract `E` to a point: the exceptional divisor
of the blowup pulls back along `g` to `E`, so its line bundle `𝒪(1)` pulls back to the conormal
bundle of `E`, which has degree one on `E ≅ ℙ¹_κ`, whereas a line bundle pulled back from a point
has degree zero. Hence the fibre of `g` over a closed point is a proper closed subset of the curve
`E`, which is finite. The fibre over a point that is not closed contains at most the generic point
of `E`, because `g` is a closed map. A proper morphism with finite fibres is finite.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.isFinite_blowupLift`:
  the lift of a proper morphism contracting an exceptional curve to the blowup is finite.
* `IsExceptionalCurveOfFirstKind.isAmple_of_support_compl_le_isoLocus`: over an affine locally
  Noetherian base, the ideal of a contracted exceptional curve is ample.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind.isIso_blowupLift`: the
  lift of a modification contracting an exceptional curve to a normal blowup is an isomorphism.

## References

* [The Stacks Project, Lemma 54.16.4](https://stacks.math.columbia.edu/tag/0C2L) (identification
  step; normality of the blowup is assumed).
* This file adapts `QPainleve/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Blowup.lean`
  of [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

open LineBundleClass

variable {X Y : Scheme.{u}} {E : X.IdealSheafData} {I : Y.IdealSheafData}

/-- The lift to the blowup does not contract an exceptional curve of the first kind to a point:
the exceptional divisor of the blowup pulls back to the curve, so `𝒪(1)` pulls back to its
conormal bundle, which has degree one. -/
private theorem not_subsingleton_range_blowupLift (hE : E.IsExceptionalCurveOfFirstKind)
    (f : X ⟶ Y) (hI : I.comap f = E) (H : (I.comap f).IsEffectiveCartier)
    [IsProper (I.blowupLift f H)] :
    ¬ (Set.range (E.subschemeι ≫ I.blowupLift f H)).Subsingleton := by
  let g := I.blowupLift f H
  let r := E.subschemeι ≫ g
  have : IsProper r := inferInstanceAs (IsProper (E.subschemeι ≫ g))
  intro hr
  have := hE.isIntegral_subscheme
  -- A proper morphism with a single point as image factors through a scheme with one point.
  let z := r.toImage (genericPoint E.subscheme)
  have himage : Set.range r.imageι = Set.range r :=
    r.range_imageι.trans r.isClosedMap.isClosed_range.closure_eq
  have hspec (x : r.image) : x ⤳ z := by
    have hxz : x = z :=
      r.imageι.injective (hr (himage ▸ Set.mem_range_self x) (himage ▸ Set.mem_range_self z))
    rw [hxz]
  let F := I.comap I.blowupToBase
  let hF := I.isEffectiveCartier_comap_blowupToBase
  have hc : F.comap g = E := by
    rw [← comap_comp, blowupLift_blowupToBase, hI]
  let L := LineBundleClass.mk hF.toInvertibleSheaf
  have hp : pullback g L = LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf :=
    (hF.pullback_mk_toInvertibleSheaf (hc.symm ▸ hE.isEffectiveCartier)).trans
      (mk_toInvertibleSheaf_congr _ _ hc)
  obtain ⟨κ, _, e, he⟩ := hE.exists_iso
  have hd : intersectionNumber κ (e.hom ≫ E.subschemeι) (pullback g L) = 1 := by
    rw [hp, intersectionNumber_mk]
    exact (projectiveLine.nonempty_iso_twistingSheaf_iff κ _ 1).mp he
  have h0 : intersectionNumber κ (e.hom ≫ E.subschemeι) (pullback g L) = 0 := by
    rw [intersectionNumber_pullback]
    exact intersectionNumber_eq_zero_of_eq_comp κ _ (e.hom ≫ r.toImage) r.imageι
      (by rw [Category.assoc, Category.assoc, r.toImage_imageι]) hspec L
  exact zero_ne_one (h0.symm.trans hd)

/-- The lift of `f` to the blowup has finite fibres inside an exceptional curve `E = f⁻¹(I)`:
the fibre over a closed point misses the generic point of `E`, since otherwise the whole curve
would be contracted, so it is a proper closed subset of the curve `E`; a closed point of `E` maps
to a closed point of the blowup, so the fibre over a non-closed point contains at most the generic
point of `E`. -/
private theorem finite_preimage_singleton_blowupLift (hE : E.IsExceptionalCurveOfFirstKind)
    (f : X ⟶ Y) (hI : I.comap f = E) (H : (I.comap f).IsEffectiveCartier)
    [IsProper (I.blowupLift f H)] (y : I.blowup) :
    ((E.subschemeι ≫ I.blowupLift f H) ⁻¹' {y}).Finite := by
  let r := E.subschemeι ≫ I.blowupLift f H
  have : IsProper r := inferInstanceAs (IsProper (E.subschemeι ≫ _))
  have := hE.isIntegral_subscheme
  have := hE.isNoetherian_subscheme
  have hdim := hE.topologicalKrullDim_subscheme.le
  by_cases hy : IsClosed ({y} : Set I.blowup)
  · refine Scheme.finite_of_isClosed_of_genericPoint_notMem hdim (hy.preimage r.continuous) ?_
    intro hη
    have hall : Set.univ ⊆ r ⁻¹' {y} := by
      rw [← genericPoint_spec E.subscheme]
      exact closure_minimal (Set.singleton_subset_iff.mpr hη) (hy.preimage r.continuous)
    exact hE.not_subsingleton_range_blowupLift f hI H
      (Set.subsingleton_singleton.anti (Set.range_subset_iff.mpr fun x ↦ hall (Set.mem_univ x)))
  · refine (Set.finite_singleton (genericPoint E.subscheme)).subset fun z hz ↦ ?_
    by_contra hzη
    refine hy ?_
    rw [← Set.mem_singleton_iff.mp hz, ← Set.image_singleton]
    exact r.isClosedMap _ (Scheme.isClosed_singleton_of_ne_genericPoint hdim hzη)

/-- **Contractions of an exceptional curve lift finitely to the blowup.** Let `f : X ⟶ Y` be a
proper morphism and `I` an ideal sheaf on `Y` whose inverse image is an exceptional curve of the
first kind `E` on `X`. If `f` is an isomorphism over the complement of `V(I)`, the lift of `f` to
the blowup `Bl_I Y` is finite. -/
theorem isFinite_blowupLift (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Y) [IsProper f]
    (hI : I.comap f = E) (hU : I.support.compl ≤ f.isoLocus) :
    IsFinite (I.blowupLift f (hI.symm ▸ hE.isEffectiveCartier)) := by
  let H : (I.comap f).IsEffectiveCartier := hI.symm ▸ hE.isEffectiveCartier
  let g := I.blowupLift f H
  have hcomp : g ≫ I.blowupToBase = f := I.blowupLift_blowupToBase f H
  have : IsProper (g ≫ I.blowupToBase) := hcomp.symm ▸ ‹IsProper f›
  have : IsProper g := IsProper.of_comp g I.blowupToBase
  have hpoint (x : X) : I.blowupToBase (g x) = f x := by
    rw [← Scheme.Hom.comp_apply, hcomp]
  -- Every fibre of `g` is finite, by injectivity off `V(I)` and the degree argument on `E`.
  have hfib (y : I.blowup) : (g ⁻¹' {y}).Finite := by
    by_cases hyI : I.blowupToBase y ∈ I.support.compl
    · -- Over the complement of the centre, `f` is injective.
      refine Set.Subsingleton.finite fun x hx x' hx' ↦ ?_
      have hbase (a : X) (ha : a ∈ g ⁻¹' {y}) : f a = I.blowupToBase y := by
        rw [← hpoint, Set.mem_singleton_iff.mp ha]
      exact f.injOn_preimage_isoLocus (hU (hbase x hx ▸ hyI)) (hU (hbase x' hx' ▸ hyI))
        ((hbase x hx).trans (hbase x' hx').symm)
    · -- Over the centre, the fibre lies in `E`.
      refine ((hE.finite_preimage_singleton_blowupLift f hI H y).image E.subschemeι).subset
        fun x hx ↦ ?_
      have hxE : x ∈ (E.support : Set X) := by
        rw [← hI, support_comap, Closeds.coe_preimage, Set.mem_preimage, ← hpoint,
          Set.mem_singleton_iff.mp hx]
        exact not_not.mp hyI
      obtain ⟨z, rfl⟩ := E.range_subschemeι.symm ▸ hxE
      exact ⟨z, hx, rfl⟩
  have : LocallyQuasiFinite g := .of_finite_preimage_singleton g hfib
  exact .of_isProper_of_locallyQuasiFinite g

/-- **The ideal of a contracted exceptional curve is ample.** Let `f : X ⟶ Y` be a proper
morphism to an affine locally Noetherian scheme which is an isomorphism off `V(I)`, and such that
the inverse image of `I` is an exceptional curve of the first kind `E`. Then the ideal sheaf
`𝒪_X(-E)` is ample on `X`. -/
theorem isAmple_of_support_compl_le_isoLocus [IsAffine Y] [IsLocallyNoetherian Y]
    (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Y) [IsProper f] (hI : I.comap f = E)
    (hU : I.support.compl ≤ f.isoLocus) :
    (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf).IsAmple := by
  let H : (I.comap f).IsEffectiveCartier := hI.symm ▸ hE.isEffectiveCartier
  let g := I.blowupLift f H
  have : IsFinite g := hE.isFinite_blowupLift f hI hU
  -- The exceptional ideal of the blowup of the affine scheme `Y` is ample.
  have hA : (LineBundleClass.mk
      I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf).IsAmple :=
    (LineBundleClass.isRelativelyAmple_iff_isAmple I.blowupToBase _).mp
      (I.isRelativelyAmple_comap_blowupToBase_iff.mpr inferInstance)
  have hcomap : (I.comap I.blowupToBase).comap g = E := by
    rw [← comap_comp, I.blowupLift_blowupToBase, hI]
  have hg := I.isEffectiveCartier_comap_blowupToBase.pullback_mk_toInvertibleSheaf
    (hcomap.symm ▸ hE.isEffectiveCartier)
  rw [LineBundleClass.mk_toInvertibleSheaf_congr _ hE.isEffectiveCartier hcomap] at hg
  exact hg ▸ hA.pullback g

/-- **A contraction of an exceptional curve is the blowup along `I` when that blowup is normal.**
Let `f : X ⟶ Y` be a modification of a locally Noetherian integral scheme `Y` by a reduced scheme
`X`, and `I` an ideal sheaf on `Y` whose inverse image is an exceptional curve of the first kind
`E` on `X`, with `f` an isomorphism over the complement of `V(I)`. If the blowup `Bl_I Y` is
normal, the lift of `f` to it is an isomorphism: `X` is the blowup of `Y` along `I` (cf. Stacks,
Lemma 54.16.4, identification step; normality of the blowup is assumed). -/
theorem isIso_blowupLift [IsReduced X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormalScheme I.blowup] (hE : E.IsExceptionalCurveOfFirstKind) (f : X ⟶ Y)
    [IsModification f] (hI : I.comap f = E) (hU : I.support.compl ≤ f.isoLocus) :
    IsIso (I.blowupLift f (hI.symm ▸ hE.isEffectiveCartier)) := by
  let H : (I.comap f).IsEffectiveCartier := hI.symm ▸ hE.isEffectiveCartier
  let g := I.blowupLift f H
  -- The centre `V(I)` is not everything, since its inverse image `E` is not.
  have hne : I.support ≠ ⊤ := by
    have := hE.isIntegral_subscheme
    have : Nonempty X := ⟨E.subschemeι (Classical.arbitrary _)⟩
    obtain ⟨x, hx⟩ := hE.isEffectiveCartier.dense_support_compl.nonempty
    rintro hI'
    refine hx ?_
    rw [← hI, support_comap, hI']
    trivial
  have : IsIntegral I.blowup := I.isIntegral_blowup hne
  have : IsModification I.blowupToBase := I.isModification_blowupToBase_of_irreducibleSpace hne
  have : IsModification (g ≫ I.blowupToBase) :=
    (I.blowupLift_blowupToBase f H).symm ▸ inferInstanceAs (IsModification f)
  have : IsModification g := IsModification.of_comp g I.blowupToBase
  have : IsFinite g := hE.isFinite_blowupLift f hI hU
  exact IsModification.isIso_of_isFinite g

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
