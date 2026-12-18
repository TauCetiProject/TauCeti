/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.RegularContraction
public import TauCeti.AlgebraicGeometry.Blowup.Point.Ramification
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Blowup
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.NumericallyTrivial
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Castelnuovo
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Numerical.Projective
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Ramification
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Section
public import TauCeti.AlgebraicGeometry.RationalPoint.Fibre

import TauCeti.AlgebraicGeometry.Blowup.Ample
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Isomorphism
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.GeometricallyIntegral

/-!
# Contraction of exceptional curves on smooth projective surfaces

Let `Y` be a smooth projective integral surface over a field `k`, and let `C ⊆ Y` be a
`(-1)`-curve over `k`, that is, an effective Cartier divisor isomorphic to `ℙ¹_k` over `k` with
self-intersection `C · C = -1`. Then `C` is an exceptional curve of the first kind
(`isExceptionalCurveOfFirstKind_iff_selfIntersection_eq_neg_one`), whereas a
smooth rational curve with self-intersection `-2` is not
(`not_isExceptionalCurveOfFirstKind_of_iso_projectiveLine_of_selfIntersection_eq_neg_two`).

Castelnuovo's theorem contracts `C` to a point `x` on a projective scheme `Y'`, which is uniquely
determined by `Scheme.IdealSheafData.existsUnique_iso_blowupToBase_of_isContraction`. Over an
arbitrary field `k`, this file establishes regularity,
smoothness of dimension two, and `k`-rationality of the centre
(`isRegular_of_isContraction_exceptionalCurve`,
`isIso_blowupLift_of_isContraction_exceptionalCurve`,
`Scheme.Hom.residueDegree_eq_one_of_fibre_iso_projectiveLine`,
`Scheme.Hom.exists_section_of_fibre_iso_projectiveLine`,
`smoothOfRelativeDimension_two_of_isContraction_minusOneCurve`), decompositions of `Pic`, `Num`,
and `K_Y` (`picardContractionEquiv`, `numContractionEquiv`,
`mk_canonicalBundle_of_isContraction_exceptionalCurve`,
`classIntersectionNumber_canonical_of_isContraction_minusOneCurve`), structure sheaf cohomology
preservation (`cohomologyPullbackLinearEquivOfIsContraction`,
`cohomologyTrivialLinearEquivOfIsContraction`), and the combined existence
statement `exists_contraction_of_minusOneCurve`.

The Picard and numerical group formulas also apply to regular integral sources without
a rationality assumption on the centre. The second coordinate times the residue degree
is minus the intersection number with the contracted curve.

## References

* The Stacks Project, [Lemma 54.16.4](https://stacks.math.columbia.edu/tag/0C2L),
  [Lemma 54.16.8](https://stacks.math.columbia.edu/tag/0C2M),
  [Lemma 54.16.9](https://stacks.math.columbia.edu/tag/0C2N), and
  [Tag 0AGS](https://stacks.math.columbia.edu/tag/0AGS).
* R. Hartshorne, *Algebraic Geometry*, Chapter V, §§3, 5.
* C. Liedtke, *Algebraic surfaces in positive characteristic*, Theorem 4.2.
-/

public section

open CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

section ContractionProperties

variable (k : Type u) [Field k] {Y Y' : Scheme.{u}} [hOverY : Y.Over (Spec (.of k))]
  [hOverY' : Y'.Over (Spec (.of k))] [IsIntegral Y] [hSmY : Smooth (Y ↘ Spec (.of k))]
  {I : Y.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
  (b : Y ⟶ Y') [hOverB : b.IsOver (Spec (.of k))] [IsContraction b]
  {x : Y'} (hc : b.centre = {x}) (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)

include hSmY hOverB hE hc hfib in
/-- A contraction of an exceptional curve on a smooth integral scheme is smooth of relative
dimension two when the contracted point has a rational section and the target is locally of
finite type. -/
theorem smoothOfRelativeDimension_two_of_isContraction_exceptionalCurve
    [LocallyOfFiniteType (Y' ↘ Spec (.of k))]
    {σ : Spec (.of k) ⟶ Y'} (hσ : σ ≫ (Y' ↘ Spec (.of k)) = 𝟙 _)
    (hσx : σ (IsLocalRing.closedPoint k) = x) :
    SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k)) := by
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  have : IsRegular Y := IsRegular.of_smooth (Y ↘ Spec (.of k))
  obtain ⟨_, _, hdim⟩ := hE.isRegular_of_isContraction_exceptionalCurve b hc hfib
  have hx : IsClosed ({x} : Set Y') := hc ▸ b.isClosed_centre
  have : IsLocallyNoetherian (Spec (.of k)) := inferInstance
  have : IsRegularLocalRing ((Spec (.of k)).presheaf.stalk (IsLocalRing.closedPoint k)) :=
    isRegularLocalRing_stalk_Spec (.of k) _
  have hxsm : x ∈ (Y' ↘ Spec (.of k)).smoothLocus :=
    hσx ▸ (Y' ↘ Spec (.of k)).mem_smoothLocus_of_isRegularLocalRing hσ (IsLocalRing.closedPoint k)
  have hisosm : b.isoLocus ≤ (Y' ↘ Spec (.of k)).smoothLocus := by
    rw [← Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus]
    have hcomp : (b ∣_ b.isoLocus) ≫ b.isoLocus.ι ≫ (Y' ↘ Spec (.of k)) =
        (b ⁻¹ᵁ b.isoLocus).ι ≫ (Y ↘ Spec (.of k)) := by
      rw [morphismRestrict_ι_assoc, HomIsOver.comp_over]
    have : Smooth ((b ∣_ b.isoLocus) ≫ b.isoLocus.ι ≫ (Y' ↘ Spec (.of k))) :=
      hcomp ▸ inferInstance
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) (b ∣_ b.isoLocus) _).mp this
  have hsm : Smooth (Y' ↘ Spec (.of k)) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, eq_top_iff]
    intro y _
    by_cases hy : y = x
    · exact hy ▸ hxsm
    · exact hisosm (by rw [← SetLike.mem_coe, ← b.compl_centre, hc]; exact hy)
  have hdimY' : topologicalKrullDim Y' = 2 :=
    (ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed (Y' ↘ Spec (.of k)) hx).symm.trans hdim
  exact smoothOfRelativeDimension_of_topologicalKrullDim_eq (Y' ↘ Spec (.of k)) hdimY'

include hSmY hOverB hE hc hfib in
/-- Contracting an exceptional curve isomorphic to `ℙ¹_k` over `k` gives a smooth surface over
`k` when the target is locally of finite type. -/
theorem smoothOfRelativeDimension_two_of_isContraction_minusOneCurve
    [LocallyOfFiniteType (Y' ↘ Spec (.of k))]
    (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))] :
    SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k)) := by
  obtain ⟨σ, hσ, hσx⟩ :=
    Scheme.Hom.exists_section_of_fibre_iso_projectiveLine b (hc ▸ b.isClosed_centre) hfib e
  exact smoothOfRelativeDimension_two_of_isContraction_exceptionalCurve k hE b hc hfib hσ hσx

omit hSmY in
include hOverB hE hc hfib in
/-- A regular source of a contraction to a projective target is projective. -/
theorem isProjectiveOver_of_isContraction [IsRegular Y] [Y'.IsProjectiveOver k] :
    Y.IsProjectiveOver k := by
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  let J := (Y'.fromSpecResidueField x).ker
  let : J.blowup.Over (Spec (.of k)) := ⟨J.blowupToBase ≫ (Y' ↘ Spec (.of k))⟩
  have : J.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : J.blowup.IsProjectiveOver k := J.isProjectiveOver_blowup k
  have := isoBlowupOfIsContraction_hom_isOver k hE b hc hfib
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k (isoBlowupOfIsContraction hE b hc hfib).hom

omit hSmY in
include hOverB hc hfib in
/-- **Intersection pairing in contraction coordinates.**
`(b^* a₁ + m₁ C) · (b^* a₂ + m₂ C) = a₁ · a₂ - m₁ m₂ [κ(x) : k]`. -/
theorem classIntersectionNumber_contraction [IsRegular Y] [Y'.IsProjectiveOver k]
    (a₁ a₂ : LineBundleClass Y') (m₁ m₂ : ℤ) :
    Chow.classIntersectionNumber k Y
        (LineBundleClass.pullback b a₁ *
          (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ m₁)
        (LineBundleClass.pullback b a₂ *
          (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ m₂) =
      Chow.classIntersectionNumber k Y' a₁ a₂ -
        m₁ * m₂ * ((Y' ↘ Spec (.of k)).residueDegree x : ℤ) := by
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  obtain ⟨_, _, hdim⟩ := hE.isRegular_of_isContraction_exceptionalCurve b hc hfib
  have hx : IsClosed ({x} : Set Y') := hc ▸ b.isClosed_centre
  let I_x := (Y'.fromSpecResidueField x).ker
  let φ := isoBlowupOfIsContraction hE b hc hfib
  have hφ := isoBlowupOfIsContraction_hom_comp hE b hc hfib
  let : I_x.blowup.Over (Spec (.of k)) := ⟨I_x.blowupToBase ≫ (Y' ↘ Spec (.of k))⟩
  have : I_x.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := isoBlowupOfIsContraction_hom_isOver k hE b hc hfib
  have hmul := pullback_isoBlowupOfIsContraction_exceptionalClass hE b hc hfib
  have hpull (a : LineBundleClass Y') (m : ℤ) :
      LineBundleClass.pullback b a *
          (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ m =
        LineBundleClass.pullback φ.hom (LineBundleClass.pullback I_x.blowupToBase a *
          I_x.blowupExceptionalClass ^ m) := by
    rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_zpow,
      LineBundleClass.pullback_comp, hφ, hmul]
  rw [hpull, hpull, Chow.classIntersectionNumber_pullback_of_isIso k φ.hom,
    Chow.classIntersectionNumber_pointBlowup k hx hdim]

omit hSmY in
include hOverB hc hfib in
/-- The exceptional coefficient of a Picard class weighted by the residue degree
is minus the degree of its restriction to the contracted curve. -/
theorem picardContractionEquiv_symm_snd_mul_residueDegree_eq_neg_intersectionNumber
    [IsRegular Y] [Y'.IsProjectiveOver k]
    (a : Additive (LineBundleClass Y)) :
    haveI : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
    haveI : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace (Y' ↘ Spec (.of k))
    ((picardContractionEquiv hE b hc hfib).symm a).2 *
        ((Y' ↘ Spec (.of k)).residueDegree x : ℤ) =
      -LineBundleClass.intersectionNumber k I.subschemeι a.toMul := by
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace (Y' ↘ Spec (.of k))
  have := isProjectiveOver_of_isContraction k hE b hc hfib
  have := hE.isIntegral_subscheme
  obtain ⟨⟨c, m⟩, rfl⟩ := (picardContractionEquiv hE b hc hfib).surjective a
  rw [AddEquiv.symm_apply_apply, ← Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf
    k I hE.isEffectiveCartier hE.topologicalKrullDim_subscheme.le,
    picardContractionEquiv_apply_toMul]
  have h := classIntersectionNumber_contraction k hE b hc hfib 1 c.toMul 1 m
  simpa only [LineBundleClass.pullback_one, zpow_one, one_mul,
    Chow.classIntersectionNumber_one_left, zero_sub, neg_neg]
    using congrArg Neg.neg h.symm

omit hSmY in
include hOverB hc hfib in
/-- The exceptional coefficient of a Picard class under a contraction to a rational point
is minus the degree of its restriction to the contracted curve. -/
theorem picardContractionEquiv_symm_snd_eq_neg_intersectionNumber
    [IsRegular Y] [Y'.IsProjectiveOver k]
    (hd : (Y' ↘ Spec (.of k)).residueDegree x = 1) (a : Additive (LineBundleClass Y)) :
    haveI : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
    haveI : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace (Y' ↘ Spec (.of k))
    ((picardContractionEquiv hE b hc hfib).symm a).2 =
      -LineBundleClass.intersectionNumber k I.subschemeι a.toMul := by
  simpa only [hd, Nat.cast_one, mul_one] using
    picardContractionEquiv_symm_snd_mul_residueDegree_eq_neg_intersectionNumber k hE b hc hfib a

end ContractionProperties

section Ramification

variable (R : Type u) [CommRing R] {Y Y' : Scheme.{u}} [hOverY : Y.Over (Spec (.of R))]
  [hOverY' : Y'.Over (Spec (.of R))] [IsIntegral Y]
  {I : Y.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
  (b : Y ⟶ Y') [hOverB : b.IsOver (Spec (.of R))] [IsContraction b]
  {x : Y'} (hc : b.centre = {x}) (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)

include hOverB hE hc hfib in
/-- The ramification ideal of a contraction of an exceptional curve over `R` is the ideal of the
contracted curve. -/
theorem ramificationIdealSheaf_of_isContraction_exceptionalCurve
    [IsRegular Y] [IsLocallyNoetherian Y'] :
    ramificationIdealSheaf R b = I := by
  obtain ⟨_, _, hdim⟩ := hE.isRegular_of_isContraction_exceptionalCurve b hc hfib
  have hx : IsClosed ({x} : Set Y') := hc ▸ b.isClosed_centre
  let I_x := (Y'.fromSpecResidueField x).ker
  let φ := isoBlowupOfIsContraction hE b hc hfib
  have hφ := isoBlowupOfIsContraction_hom_comp hE b hc hfib
  let : I_x.blowup.Over (Spec (.of R)) := ⟨I_x.blowupToBase ≫ (Y' ↘ Spec (.of R))⟩
  have : I_x.blowupToBase.IsOver (Spec (.of R)) := ⟨rfl⟩
  have hφ_over := isoBlowupOfIsContraction_hom_isOver R hE b hc hfib
  have hram_eq : ∀ (J : Y'.IdealSheafData)
      (_ : J = vanishingIdeal ⟨closure {x}, isClosed_closure⟩)
      [J.blowup.Over (Spec (.of R))] [J.blowupToBase.IsOver (Spec (.of R))],
      ramificationIdealSheaf R J.blowupToBase = J.comap J.blowupToBase := by
    rintro J rfl _ _
    exact ramificationIdealSheaf_blowupToBase_vanishingIdeal_closure_singleton R hx hdim
  have hram := hram_eq I_x (Scheme.ker_fromSpecResidueField_eq_vanishingIdeal x)
  have hbc := comap_ramificationIdealSheaf_of_comp_eq (R := R) φ.hom I_x.blowupToBase b hφ
  rw [← hbc, hram, ← comap_comp, hφ, hfib]

end Ramification

section SurfaceContractionProperties

variable (k : Type u) [Field k] {Y Y' : Scheme.{u}} [hOverY : Y.Over (Spec (.of k))]
  [hOverY' : Y'.Over (Spec (.of k))] [IsIntegral Y]
  [hSmY : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))]
  {I : Y.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
  (b : Y ⟶ Y') [hOverB : b.IsOver (Spec (.of k))] [IsContraction b]
  {x : Y'} (hc : b.centre = {x}) (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)

include hOverY hOverY' hSmY hE hOverB hc hfib in
/-- **Canonical bundle of a contracted surface.** `ω_Y ≅ b^* ω_{Y'} ⊗ 𝒪_Y(C)`. -/
noncomputable def canonicalBundleIsoPullbackTensorDualOfIsContraction
    [SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k))] :
    (Y.canonicalBundle k 2).obj ≅
      (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback b).obj (Y'.canonicalBundle k 2))
        hE.isEffectiveCartier.toInvertibleSheaf.dual).obj := by
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  have : IsRegular Y := IsRegular.of_smooth (Y ↘ Spec (.of k))
  have : Smooth (Y' ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y' ↘ Spec (.of k))
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have hram := ramificationIdealSheaf_of_isContraction_exceptionalCurve k hE b hc hfib
  exact canonicalBundleIsoPullbackTensorDualRamificationIdeal k b 2
    (hram.symm ▸ hE.isEffectiveCartier) ≪≫
      eqToIso (by
        have hI : (hram.symm ▸ hE.isEffectiveCartier).toInvertibleSheaf =
            hE.isEffectiveCartier.toInvertibleSheaf := by
          apply ObjectProperty.FullSubcategory.ext
          simp only [IsEffectiveCartier.toInvertibleSheaf_obj, hram]
        rw [hI])

include hOverY hOverY' hSmY hE hOverB hc hfib in
/-- In the Picard group, `K_Y = b^* K_{Y'} + C`. -/
theorem mk_canonicalBundle_of_isContraction_exceptionalCurve
    [SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k))] :
    LineBundleClass.mk (Y.canonicalBundle k 2) =
      LineBundleClass.pullback b (LineBundleClass.mk (Y'.canonicalBundle k 2)) *
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  have : IsRegular Y := IsRegular.of_smooth (Y ↘ Spec (.of k))
  have : Smooth (Y' ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y' ↘ Spec (.of k))
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have hram := ramificationIdealSheaf_of_isContraction_exceptionalCurve k hE b hc hfib
  have h := mk_canonicalBundle_eq_pullback_mul_inv_ramification k b 2
  rw [hram] at h
  exact h hE.isEffectiveCartier

include hSmY hOverB hE hc hfib in
/-- The increase in the canonical self-intersection is the residue degree of the contracted
point. -/
theorem classIntersectionNumber_canonical_of_isContraction_exceptionalCurve
    [Y'.IsProjectiveOver k] [SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k))] :
    Chow.classIntersectionNumber k Y (LineBundleClass.mk (Y.canonicalBundle k 2))
        (LineBundleClass.mk (Y.canonicalBundle k 2)) +
          ((Y' ↘ Spec (.of k)).residueDegree x : ℤ) =
      Chow.classIntersectionNumber k Y' (LineBundleClass.mk (Y'.canonicalBundle k 2))
        (LineBundleClass.mk (Y'.canonicalBundle k 2)) := by
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  have : IsRegular Y := IsRegular.of_smooth (Y ↘ Spec (.of k))
  rw [mk_canonicalBundle_of_isContraction_exceptionalCurve k hE b hc hfib]
  have h := classIntersectionNumber_contraction k hE b hc hfib
    (LineBundleClass.mk (Y'.canonicalBundle k 2)) (LineBundleClass.mk (Y'.canonicalBundle k 2)) 1 1
  simp only [zpow_one, one_mul] at h
  omega

variable (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))]

include hOverY hOverY' hSmY hE hOverB hc hfib e in
/-- Contracting a `(-1)`-curve raises `K²` by one: `K_Y² + 1 = K_{Y'}²`. -/
theorem classIntersectionNumber_canonical_of_isContraction_minusOneCurve
    [Y'.IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k))] :
    Chow.classIntersectionNumber k Y (LineBundleClass.mk (Y.canonicalBundle k 2))
        (LineBundleClass.mk (Y.canonicalBundle k 2)) + 1 =
      Chow.classIntersectionNumber k Y' (LineBundleClass.mk (Y'.canonicalBundle k 2))
        (LineBundleClass.mk (Y'.canonicalBundle k 2)) := by
  simpa only [Scheme.Hom.residueDegree_eq_one_of_fibre_iso_projectiveLine b
    (hc ▸ b.isClosed_centre) hfib e, Nat.cast_one] using
    classIntersectionNumber_canonical_of_isContraction_exceptionalCurve k hE b hc hfib

end SurfaceContractionProperties

section Numerical

variable (k : Type u) [Field k] {Y Y' : Scheme.{u}} [hOverY : Y.Over (Spec (.of k))]
  [hOverY' : Y'.Over (Spec (.of k))] [IsIntegral Y] [IsRegular Y]
  {I : Y.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
  (b : Y ⟶ Y') [hOverB : b.IsOver (Spec (.of k))] [IsContraction b]
  {x : Y'} (hc : b.centre = {x}) (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)

private noncomputable def picardContractionMulEquiv [Y'.IsProjectiveOver k] :
    LineBundleClass Y' × Multiplicative ℤ ≃* LineBundleClass Y :=
  haveI : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  haveI : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace (Y' ↘ Spec (.of k))
  ((MulEquiv.prodMultiplicative (Additive (LineBundleClass Y')) ℤ).trans
    (MulEquiv.prodCongr (MulEquiv.multiplicativeAdditive (LineBundleClass Y'))
      (MulEquiv.refl _))).symm.trans
    (AddEquiv.toMultiplicativeLeft (picardContractionEquiv hE b hc hfib))

omit hOverB hOverY in
private theorem picardContractionMulEquiv_apply [Y'.IsProjectiveOver k]
    (a : LineBundleClass Y') (m : ℤ) :
    picardContractionMulEquiv k hE b hc hfib (a, Multiplicative.ofAdd m) =
      LineBundleClass.pullback b a *
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ m := by
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace (Y' ↘ Spec (.of k))
  rw [picardContractionMulEquiv, MulEquiv.trans_apply, AddEquiv.toMultiplicativeLeft_apply_apply]
  -- The product equivalences here only retag the point and the integer.
  exact picardContractionEquiv_apply_toMul hE b hc hfib (Additive.ofMul a, m)

include hOverY hOverY' hE hOverB hc hfib in
private theorem mem_numericallyTrivialClasses_picardContractionEquiv_iff
    [Y'.IsProjectiveOver k]
    (a : Additive (LineBundleClass Y') × ℤ) :
    haveI : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
    haveI : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace (Y' ↘ Spec (.of k))
    haveI := isProjectiveOver_of_isContraction k hE b hc hfib
    (picardContractionEquiv hE b hc hfib a).toMul ∈
        LineBundleClass.numericallyTrivialClasses k (Y ↘ Spec (.of k)) ↔
      a.1.toMul ∈ LineBundleClass.numericallyTrivialClasses k (Y' ↘ Spec (.of k)) ∧ a.2 = 0 := by
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace (Y' ↘ Spec (.of k))
  have := isProjectiveOver_of_isContraction k hE b hc hfib
  have := hE.isIntegral_subscheme
  have hp : IsProper (b ≫ (Y' ↘ Spec (.of k))) := inferInstance
  have hpb (c : LineBundleClass Y') :
      LineBundleClass.NumericallyTrivial k (Y ↘ Spec (.of k)) (LineBundleClass.pullback b c) ↔
        LineBundleClass.NumericallyTrivial k (Y' ↘ Spec (.of k)) c := by
    have h := LineBundleClass.relNumericallyTrivial_pullback_iff_of_surjective
      (f := Y' ↘ Spec (.of k)) b (a := c)
    rwa [LineBundleClass.relNumericallyTrivial_iff_numericallyTrivial,
      LineBundleClass.relNumericallyTrivial_iff_numericallyTrivial, hOverB.comp_over] at h
  simp only [LineBundleClass.mem_numericallyTrivialClasses]
  constructor
  · intro h
    have hz := h.intersectionNumber_eq_zero I.subschemeι
      (HomIsOver.comp_over (f := I.subschemeι)).symm
      hE.topologicalKrullDim_subscheme
    have hm := picardContractionEquiv_symm_snd_mul_residueDegree_eq_neg_intersectionNumber
      k hE b hc hfib (picardContractionEquiv hE b hc hfib a)
    rw [AddEquiv.symm_apply_apply, hz, neg_zero] at hm
    have hd := (Y' ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed (hc ▸ b.isClosed_centre)
    have hzero := (mul_eq_zero.mp hm).resolve_right (Int.natCast_ne_zero.mpr hd)
    rw [picardContractionEquiv_apply_toMul, hzero, zpow_zero, mul_one] at h
    exact ⟨(hpb _).mp h, hzero⟩
  · rintro ⟨ha, hm⟩
    rw [picardContractionEquiv_apply_toMul, hm, zpow_zero, mul_one]
    exact (hpb _).mpr ha

include hOverY hOverY' hE hOverB hc hfib in
private theorem map_numericallyTrivialClasses_prod_bot
    [Y'.IsProjectiveOver k] :
    haveI := isProjectiveOver_of_isContraction k hE b hc hfib
    ((LineBundleClass.numericallyTrivialClasses k (Y' ↘ Spec (.of k))).prod
        (⊥ : Subgroup (Multiplicative ℤ))).map
      (picardContractionMulEquiv k hE b hc hfib : _ →* _) =
      LineBundleClass.numericallyTrivialClasses k (Y ↘ Spec (.of k)) := by
  have := isProjectiveOver_of_isContraction k hE b hc hfib
  ext c
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv]
  obtain ⟨⟨a, m⟩, rfl⟩ := (picardContractionMulEquiv k hE b hc hfib).surjective c
  induction m using Multiplicative.rec with | ofAdd m =>
  rw [MulEquiv.symm_apply_apply, picardContractionMulEquiv_apply, Subgroup.mem_prod,
    Subgroup.mem_bot]
  have hmem := mem_numericallyTrivialClasses_picardContractionEquiv_iff k hE b hc hfib
    (Additive.ofMul a, m)
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace (Y' ↘ Spec (.of k))
  simp only [picardContractionEquiv_apply_toMul, toMul_ofMul] at hmem
  rw [hmem]
  simp

include hOverY hOverY' hE hOverB hc hfib in
/-- **Numerical group of a contracted surface.**
`Num(Y/k) ≃+ Num(Y'/k) × ℤ` via pullback and the class of the contracted curve. -/
noncomputable def numContractionEquiv [Y'.IsProjectiveOver k] :
    haveI := isProjectiveOver_of_isContraction k hE b hc hfib
    Additive (LineBundleClass Y' ⧸
        LineBundleClass.numericallyTrivialClasses k (Y' ↘ Spec (.of k))) × ℤ ≃+
      Additive (LineBundleClass Y ⧸
        LineBundleClass.numericallyTrivialClasses k (Y ↘ Spec (.of k))) :=
  have := isProjectiveOver_of_isContraction k hE b hc hfib
  ((AddEquiv.prodCongr (AddEquiv.refl _) (AddEquiv.additiveMultiplicative ℤ).symm).trans
    (AddEquiv.prodAdditive _ _).symm).trans
    ((((MulEquiv.prodCongr (MulEquiv.refl _) QuotientGroup.quotientBot.symm).trans
      (QuotientGroup.prodMulEquiv _ _).symm).trans
      (QuotientGroup.congr _ _ (picardContractionMulEquiv k hE b hc hfib)
        (map_numericallyTrivialClasses_prod_bot k hE b hc hfib))).toAdditive)

include hOverY hOverY' hE hOverB hc hfib in
/-- The numerical group isomorphism decomposes a numerical class as `b^* a + m [C]`. -/
@[simp]
theorem numContractionEquiv_apply_toMul [Y'.IsProjectiveOver k]
    (a : LineBundleClass Y') (m : ℤ) :
    haveI := isProjectiveOver_of_isContraction k hE b hc hfib
    (numContractionEquiv k hE b hc hfib
        (Additive.ofMul (QuotientGroup.mk a), m)).toMul =
      QuotientGroup.mk (LineBundleClass.pullback b a *
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ m) := by
  have := isProjectiveOver_of_isContraction k hE b hc hfib
  have hq := QuotientGroup.congr_mk _ _ (picardContractionMulEquiv k hE b hc hfib)
    (map_numericallyTrivialClasses_prod_bot k hE b hc hfib) (a, Multiplicative.ofAdd m)
  rw [picardContractionMulEquiv_apply] at hq
  rw [numContractionEquiv, AddEquiv.trans_apply, MulEquiv.toAdditive_apply_apply, toMul_ofMul,
    MulEquiv.trans_apply, MulEquiv.trans_apply]
  -- The type-tag and product maps combine the two representatives into a pair.
  refine Eq.trans (congrArg _ ?_) hq
  apply (QuotientGroup.prodMulEquiv _ _).injective
  rw [MulEquiv.apply_symm_apply, QuotientGroup.prodMulEquiv_apply]
  simp

include hOverB hE hc hfib in
/-- For a numerical class represented by a line bundle, its exceptional coefficient weighted by the
residue degree is minus
the degree of that line bundle on the contracted curve. -/
theorem numContractionEquiv_symm_snd_mul_residueDegree_eq_neg_intersectionNumber
    [Y'.IsProjectiveOver k] (a : LineBundleClass Y) :
    haveI := isProjectiveOver_of_isContraction k hE b hc hfib
    ((numContractionEquiv k hE b hc hfib).symm (Additive.ofMul (QuotientGroup.mk a))).2 *
        ((Y' ↘ Spec (.of k)).residueDegree x : ℤ) =
      -LineBundleClass.intersectionNumber k I.subschemeι a := by
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace (Y' ↘ Spec (.of k))
  have := isProjectiveOver_of_isContraction k hE b hc hfib
  obtain ⟨⟨c, m⟩, hcma⟩ := (picardContractionEquiv hE b hc hfib).surjective (Additive.ofMul a)
  have heval := picardContractionEquiv_apply_toMul hE b hc hfib (c, m)
  rw [hcma, toMul_ofMul] at heval
  have hnum := numContractionEquiv_apply_toMul k hE b hc hfib c.toMul m
  rw [← heval] at hnum
  have hnum' := congrArg Additive.ofMul hnum
  rw [ofMul_toMul] at hnum'
  rw [← hnum', AddEquiv.symm_apply_apply]
  have hpic := picardContractionEquiv_symm_snd_mul_residueDegree_eq_neg_intersectionNumber
    k hE b hc hfib (Additive.ofMul a)
  rwa [← hcma, AddEquiv.symm_apply_apply, hcma] at hpic


include hOverB hE hc hfib in
/-- Over a rational point the exceptional coefficient is minus the degree on the curve. -/
theorem numContractionEquiv_symm_snd_eq_neg_intersectionNumber [Y'.IsProjectiveOver k]
    (hd : (Y' ↘ Spec (.of k)).residueDegree x = 1) (a : LineBundleClass Y) :
    haveI := isProjectiveOver_of_isContraction k hE b hc hfib
    ((numContractionEquiv k hE b hc hfib).symm (Additive.ofMul (QuotientGroup.mk a))).2 =
      -LineBundleClass.intersectionNumber k I.subschemeι a := by
  simpa only [hd, Nat.cast_one, mul_one] using
    numContractionEquiv_symm_snd_mul_residueDegree_eq_neg_intersectionNumber k hE b hc hfib a

end Numerical


section Existence

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k]
  [IsIntegral Y] [SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))]
  {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
  (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))]

include e in
/-- **Castelnuovo's contraction of a `(-1)`-curve on a smooth projective surface.**
Let `Y` be a smooth projective integral surface over an arbitrary field `k`, and let `C ⊆ Y` be
a `(-1)`-curve over `k` (`C ≅ ℙ¹_k` with `C · C = -1`). Then there exists a contraction
`b : Y ⟶ Y'` over `k` onto a smooth projective integral surface `Y'` over `k`, contracting `C` to
a `k`-rational point `x : Y'`, such that `b` is the blow-up of `Y'` at `x`,
`Pic(Y) ≃+ Pic(Y') × ℤ`, `Num(Y/k) ≃+ Num(Y'/k) × ℤ`, `K_Y = b^* K_{Y'} + C`,
`K_Y² + 1 = K_{Y'}²`, and `Hⁱ(Y', 𝒪_{Y'}) ≃ₗ[k] Hⁱ(Y, 𝒪_Y)` in every degree `i`. -/
theorem exists_contraction_of_minusOneCurve
    (hself : Chow.classIntersectionNumber k Y (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = -1) :
    ∃ (Y' : Scheme.{u}) (b : Y ⟶ Y') (g : Y' ⟶ Spec (.of k)) (x : Y'),
      IsContraction b ∧ b ≫ g = Y ↘ Spec (.of k) ∧ IsClosed ({x} : Set Y') ∧ b.centre = {x} ∧
      ∃ (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)
        (hInt : IsIntegral Y')
        (hProj : letI : Y'.Over (Spec (.of k)) := ⟨g⟩; Y'.IsProjectiveOver k)
        (hSm : SmoothOfRelativeDimension 2 g),
      (letI : Y'.Over (Spec (.of k)) := ⟨g⟩;
        haveI : IsIntegral Y' := hInt;
        haveI : Y'.IsProjectiveOver k := hProj;
        haveI : SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k)) := hSm;
        IsIso ((Y'.fromSpecResidueField x).ker.blowupLift b (hfib.symm ▸ hI)) ∧
        (GeometricallyIntegral (Y ↘ Spec (.of k)) → GeometricallyIntegral g) ∧
        g.residueDegree x = 1 ∧
        (∃ σ : Spec (.of k) ⟶ Y', σ ≫ g = 𝟙 (Spec (.of k)) ∧ σ (IsLocalRing.closedPoint k) = x) ∧
        Nonempty (Additive (LineBundleClass Y') × ℤ ≃+ Additive (LineBundleClass Y)) ∧
        LineBundleClass.mk (Y.canonicalBundle k 2) =
          LineBundleClass.pullback b (LineBundleClass.mk (Y'.canonicalBundle k 2)) *
            (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ ∧
        Chow.classIntersectionNumber k Y (LineBundleClass.mk (Y.canonicalBundle k 2))
            (LineBundleClass.mk (Y.canonicalBundle k 2)) + 1 =
          Chow.classIntersectionNumber k Y' (LineBundleClass.mk (Y'.canonicalBundle k 2))
            (LineBundleClass.mk (Y'.canonicalBundle k 2)) ∧
        (∀ i, Nonempty (Cohomology (InvertibleSheaf.trivial Y').obj i ≃ₗ[k]
          Cohomology (InvertibleSheaf.trivial Y).obj i)) ∧
        Nonempty (Additive (LineBundleClass Y' ⧸
            LineBundleClass.numericallyTrivialClasses k (Y' ↘ Spec (.of k))) × ℤ ≃+
          Additive (LineBundleClass Y ⧸
            LineBundleClass.numericallyTrivialClasses k (Y ↘ Spec (.of k))))) := by
  have hE := (isExceptionalCurveOfFirstKind_iff_selfIntersection_eq_neg_one hI e).mpr hself
  obtain ⟨L, hL⟩ := Scheme.IsProjectiveOver.exists_isAmple k Y
  obtain ⟨Y', b, g, x, hcon, hproj, hcomp, hx, hc, hfib, -, -⟩ :=
    hE.exists_contraction_of_isAmple (Y ↘ Spec (.of k)) hL
  let : Y'.Over (Spec (.of k)) := ⟨g⟩
  have : b.IsOver (Spec (.of k)) := ⟨hcomp⟩
  have : Y'.IsProjectiveOver k := hproj
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace (Y' ↘ Spec (.of k))
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  have : IsRegular Y := IsRegular.of_smooth (Y ↘ Spec (.of k))
  have : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  have : SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_two_of_isContraction_minusOneCurve k hE b hc hfib e
  refine ⟨Y', b, g, x, hcon, hcomp, hx, hc, hfib, ‹_›, hproj, ‹_›,
    isIso_blowupLift_of_isContraction_exceptionalCurve hE b hc hfib,
    fun hgi ↦
      have : GeometricallyIntegral (b ≫ g) := hcomp.symm ▸ hgi
      b.geometricallyIntegral_of_isSchemeTheoreticallyDominant_comp g,
    Scheme.Hom.residueDegree_eq_one_of_fibre_iso_projectiveLine b hx hfib e,
    Scheme.Hom.exists_section_of_fibre_iso_projectiveLine b hx hfib e,
    ⟨picardContractionEquiv hE b hc hfib⟩,
    mk_canonicalBundle_of_isContraction_exceptionalCurve k hE b hc hfib,
    classIntersectionNumber_canonical_of_isContraction_minusOneCurve k hE b hc hfib e,
    fun i ↦ ⟨cohomologyTrivialLinearEquivOfIsContraction k hE b hc hfib i⟩,
    ⟨numContractionEquiv k hE b hc hfib⟩⟩

end Existence

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
