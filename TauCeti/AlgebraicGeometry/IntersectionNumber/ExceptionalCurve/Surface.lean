/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Picard
public import TauCeti.AlgebraicGeometry.Blowup.Point.Ramification
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Blowup
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.NumericallyTrivial
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Pullback
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Castelnuovo
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Ramification
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Section
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic
public import TauCeti.AlgebraicGeometry.ResidueField

import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.AlgebraicGeometry.Blowup.Cohomology
import TauCeti.AlgebraicGeometry.Blowup.IsoLocus
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Isomorphism
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Blowup
import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Centre
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular.IsoLocus
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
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

Castelnuovo's theorem contracts `C` to a point `x` on a projective scheme `Y'`. Over an arbitrary
field `k`, this file establishes uniqueness of point blow-up contractions
(`IsExceptionalCurveOfFirstKind.existsUnique_iso_blowupToBase_of_isContraction`, from
`Scheme.Hom.existsUnique_iso_of_isContraction`), regularity,
smoothness of dimension two, and `k`-rationality of the centre
(`isRegular_of_isContraction_exceptionalCurve`,
`isIso_blowupLift_of_isContraction_exceptionalCurve`,
`residueDegree_eq_one_of_isContraction_minusOneCurve`,
`exists_section_of_isContraction_minusOneCurve`,
`smoothOfRelativeDimension_two_of_isContraction_minusOneCurve`), decompositions of `Pic`, `Num`,
and `K_Y` (`picardContractionEquiv`, `numContractionEquiv`,
`mk_canonicalBundle_of_isContraction_exceptionalCurve`,
`classIntersectionNumber_canonical_of_isContraction_minusOneCurve`), structure sheaf cohomology
preservation (`cohomologyPullbackLinearEquivOfIsContraction`,
`cohomologyTrivialLinearEquivOfIsContraction`), and the combined existence
statement `exists_contraction_of_minusOneCurve`.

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
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

open TauCeti.AlgebraicGeometry

section Uniqueness

/-- When the contracted curve is nonempty, any isomorphism identifying the two contractions sends
the first contracted point to the second. -/
theorem iso_hom_apply_eq_of_comp_eq {X Y₁ Y₂ : Scheme.{u}} {E : X.IdealSheafData}
    (hE : E.IsExceptionalCurveOfFirstKind) (c₁ : X ⟶ Y₁) (c₂ : X ⟶ Y₂)
    {q₁ : Y₁} {q₂ : Y₂} (hq₁ : IsClosed ({q₁} : Set Y₁)) (hq₂ : IsClosed ({q₂} : Set Y₂))
    (hfib₁ : (Y₁.fromSpecResidueField q₁).ker.comap c₁ = E)
    (hfib₂ : (Y₂.fromSpecResidueField q₂).ker.comap c₂ = E)
    (e : Y₁ ≅ Y₂) (he : c₁ ≫ e.hom = c₂) : e.hom q₁ = q₂ := by
  have := hE.isIntegral_subscheme
  obtain ⟨z⟩ := (inferInstance : Nonempty E.subscheme)
  let y : X := E.subschemeι z
  have hy : y ∈ (E.support : Set X) := E.range_subschemeι ▸ Set.mem_range_self z
  have hz₁ : c₁ y = q₁ := by
    have h := hy
    rw [← hfib₁, c₁.coe_support_comap_ker_fromSpecResidueField hq₁] at h
    exact h
  have hz₂ : c₂ y = q₂ := by
    have h := hy
    rw [← hfib₂, c₂.coe_support_comap_ker_fromSpecResidueField hq₂] at h
    exact h
  rw [← hz₁, ← Scheme.Hom.comp_apply, he, hz₂]

/-- **Contracting the exceptional curve of a point blow-up recovers the point.** For a regular
closed point `p` of local dimension two on a locally Noetherian scheme `Y`, any contraction of the
exceptional curve of `Bl_p Y` is uniquely isomorphic to `Bl_p Y ⟶ Y`, sending the contracted point
to `p`. -/
theorem existsUnique_iso_blowupToBase_of_isContraction {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y]
    {p : Y} (hp : IsClosed ({p} : Set Y)) [IsRegularLocalRing (Y.presheaf.stalk p)]
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2)
    (c : (Y.fromSpecResidueField p).ker.blowup ⟶ Y') [IsContraction c]
    {q : Y'} (hq : IsClosed ({q} : Set Y')) (hc : c.centre = {q})
    (hfib : (Y'.fromSpecResidueField q).ker.comap c =
      (Y.fromSpecResidueField p).ker.comap (Y.fromSpecResidueField p).ker.blowupToBase) :
    ∃! e : Y' ≅ Y, c ≫ e.hom = (Y.fromSpecResidueField p).ker.blowupToBase := by
  have := isContraction_blowupToBase_ker_fromSpecResidueField hp hdim
  exact c.existsUnique_iso_of_isContraction (Y.fromSpecResidueField p).ker.blowupToBase hq hp hc
    (centre_blowupToBase_ker_fromSpecResidueField hp hdim) hfib rfl

end Uniqueness

section MinusOneCurve

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k]
  {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
  (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))]

include e in
/-- A curve `C ≅ ℙ¹_k` on a projective scheme over `k` is an exceptional curve of the first kind
if and only if `C · C = -1`. -/
theorem isExceptionalCurveOfFirstKind_iff_selfIntersection_eq_neg_one :
    I.IsExceptionalCurveOfFirstKind ↔
      Chow.classIntersectionNumber k Y (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = -1 := by
  have : IsIntegral I.subscheme := .of_isIso e.hom
  have hdim : topologicalKrullDim I.subscheme = 1 :=
    e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans
      (projectiveLine.isCurveOver k).topologicalKrullDim_eq_one
  constructor
  · intro hE
    rw [Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hdim.le,
      hE.intersectionNumber_self k, ← Scheme.Hom.finrank_cohomology_trivial_of_isIso e.hom k 0,
      projectiveLine.finrank_cohomology_zero_trivial]
    norm_num
  · intro hself
    rw [Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hdim.le] at hself
    refine isExceptionalCurveOfFirstKind_iff_intersectionNumber.mpr ⟨hI, k, inferInstance, e, ?_⟩
    rwa [LineBundleClass.intersectionNumber_comp_of_isIso e.hom HomIsOver.comp_over]

include e in
/-- A smooth rational curve `C ≅ ℙ¹_k` on a projective scheme over `k` with `C · C = -2` is not an
exceptional curve of the first kind. -/
theorem not_isExceptionalCurveOfFirstKind_of_iso_projectiveLine_of_selfIntersection_eq_neg_two
    (hself : Chow.classIntersectionNumber k Y (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = -2) :
    ¬ I.IsExceptionalCurveOfFirstKind := by
  rw [isExceptionalCurveOfFirstKind_iff_selfIntersection_eq_neg_one hI e, hself]
  decide

end MinusOneCurve

section ContractionProperties

variable (k : Type u) [Field k] {Y Y' : Scheme.{u}} [hOverY : Y.Over (Spec (.of k))]
  [hOverY' : Y'.Over (Spec (.of k))] [IsIntegral Y]
  [hSmY : Smooth (Y ↘ Spec (.of k))]
  {I : Y.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
  (b : Y ⟶ Y') [hOverB : b.IsOver (Spec (.of k))] [IsContraction b]
  [hPropY' : IsProper (Y' ↘ Spec (.of k))] {x : Y'} (hx : IsClosed ({x} : Set Y'))
  (hc : b.centre = {x}) (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)

include k hOverY hOverY' hSmY hE hPropY' hx hc hfib in
omit [IsIntegral Y] hOverB in
/-- The target of a contraction of an exceptional curve on a smooth scheme over `k` is regular,
with local ring at the contracted point regular of dimension two. -/
theorem isRegular_of_isContraction_exceptionalCurve :
    IsRegular Y' ∧ IsRegularLocalRing (Y'.presheaf.stalk x) ∧
      ringKrullDim (Y'.presheaf.stalk x) = 2 := by
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have : IsRegular Y := IsRegular.of_smooth (Y ↘ Spec (.of k))
  have hU : (Y'.fromSpecResidueField x).ker.support.compl ≤ b.isoLocus := by
    rw [← SetLike.coe_subset_coe, Closeds.coe_compl, ← b.compl_centre, hc,
      Scheme.support_ker_fromSpecResidueField_of_isClosed hx]
  obtain ⟨hregx, hdim⟩ := hE.isRegularLocalRing_stalk_and_ringKrullDim_eq_two b hx hfib hU
  refine ⟨b.isRegular_of_isRegularLocalRing_of_mem_centre fun y hy ↦ ?_, hregx, hdim⟩
  rw [hc, Set.mem_singleton_iff] at hy
  exact hy ▸ hregx

include k hOverY hOverY' hSmY hE hPropY' hx hc hfib in
omit hOverB in
/-- A contraction of an exceptional curve on a smooth scheme over `k` identifies with the
blow-up of the target at the contracted point. -/
theorem isIso_blowupLift_of_isContraction_exceptionalCurve :
    IsIso ((Y'.fromSpecResidueField x).ker.blowupLift b (hfib.symm ▸ hE.isEffectiveCartier)) := by
  have : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  obtain ⟨_, _, hdim⟩ := isRegular_of_isContraction_exceptionalCurve k hE b hx hc hfib
  have : IsRegular (Y'.fromSpecResidueField x).ker.blowup :=
    Y'.isRegular_blowup_ker_fromSpecResidueField hx hdim
  have : IsNormalScheme (Y'.fromSpecResidueField x).ker.blowup := IsRegular.isNormal
  have hU : (Y'.fromSpecResidueField x).ker.support.compl ≤ b.isoLocus := by
    rw [← SetLike.coe_subset_coe, Closeds.coe_compl, ← b.compl_centre, hc,
      Scheme.support_ker_fromSpecResidueField_of_isClosed hx]
  have hmod : IsModification b := by
    refine IsModification.of_witness b (U := b.isoLocus) ⟨?_, ?_, inferInstance⟩
    · have : (b.isoLocus : Set Y') = ({x} : Set Y')ᶜ := by rw [← b.compl_centre, hc]
      rw [this]
      refine hx.isOpen_compl.dense (Set.ne_empty_iff_nonempty.mp fun hne ↦ ?_)
      have hdim2 : topologicalKrullDim Y' = 2 :=
        (ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed (Y' ↘ Spec (.of k)) hx).symm.trans
          hdim
      have hsub : Subsingleton Y' := ⟨fun a c ↦
        (by_contra fun ha ↦ hne.subset (Set.mem_compl ha) : a ∈ ({x} : Set Y')).trans
          (by_contra fun hc' ↦ hne.subset (Set.mem_compl hc') : c ∈ ({x} : Set Y')).symm⟩
      rw [TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr hsub] at hdim2
      exact absurd hdim2 (by decide)
    · refine hE.isEffectiveCartier.dense_support_compl.mono fun y hy ↦ ?_
      rw [Closeds.coe_compl, Set.mem_compl_iff, ← hfib,
        b.coe_support_comap_ker_fromSpecResidueField hx, Set.mem_preimage,
        Set.mem_singleton_iff] at hy
      rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← SetLike.mem_coe, ← b.compl_centre, hc]
      exact hy
  exact hE.isIso_blowupLift b hfib hU

omit hOverB in
private noncomputable def isoBlowupOfIsContraction :
    Y ≅ (Y'.fromSpecResidueField x).ker.blowup :=
  have := isIso_blowupLift_of_isContraction_exceptionalCurve k hE b hx hc hfib
  asIso ((Y'.fromSpecResidueField x).ker.blowupLift b (hfib.symm ▸ hE.isEffectiveCartier))

omit hOverB in
private theorem isoBlowupOfIsContraction_hom_comp :
    (isoBlowupOfIsContraction k hE b hx hc hfib).hom ≫
        (Y'.fromSpecResidueField x).ker.blowupToBase = b :=
  blowupLift_blowupToBase _ _ _

omit hOverB in
private theorem pullback_isoBlowupOfIsContraction_exceptionalClass :
    LineBundleClass.pullback (isoBlowupOfIsContraction k hE b hx hc hfib).hom
        (Y'.fromSpecResidueField x).ker.blowupExceptionalClass =
      (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
  let : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  let : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have hφ := isoBlowupOfIsContraction_hom_comp k hE b hx hc hfib
  have hcomap : ((Y'.fromSpecResidueField x).ker.comap
      (Y'.fromSpecResidueField x).ker.blowupToBase).comap
        (isoBlowupOfIsContraction k hE b hx hc hfib).hom = I := by
    rw [← comap_comp, hφ, hfib]
  rw [blowupExceptionalClass_def, LineBundleClass.pullback_inv, inv_inj]
  have hcart := (Y'.fromSpecResidueField x).ker.isEffectiveCartier_comap_blowupToBase
  exact (hcart.pullback_mk_toInvertibleSheaf (hcomap.symm ▸ hE.isEffectiveCartier)).trans
    (LineBundleClass.mk_toInvertibleSheaf_congr _ hE.isEffectiveCartier hcomap)

private noncomputable def subschemeCongr {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    I.subscheme ≅ J.subscheme := h ▸ Iso.refl _

@[reassoc]
private theorem subschemeCongr_hom_comp_subschemeι {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I = J) : (subschemeCongr h).hom ≫ J.subschemeι = I.subschemeι := by
  subst h; simp [subschemeCongr]

private theorem eqToHom_blowup_comp {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    eqToHom (congrArg IdealSheafData.blowup h) ≫ J.blowupToBase = I.blowupToBase := by
  subst h; simp

variable (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))]

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib e in
/-- The contracted point of a `(-1)`-curve isomorphic to `ℙ¹_k` over `k` has residue degree one
over `k`. -/
theorem residueDegree_eq_one_of_isContraction_minusOneCurve :
    (Y' ↘ Spec (.of k)).residueDegree x = 1 := by
  let I_x := (Y'.fromSpecResidueField x).ker
  let E_x := I_x.comap I_x.blowupToBase
  let φ := isoBlowupOfIsContraction k hE b hx hc hfib
  have hφ := isoBlowupOfIsContraction_hom_comp k hE b hx hc hfib
  let : I_x.blowup.Over (Spec (.of k)) := ⟨I_x.blowupToBase ≫ (Y' ↘ Spec (.of k))⟩
  have : I_x.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hφ_over : φ.hom.IsOver (Spec (.of k)) :=
    ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Y' ↘ Spec (.of k))) hφ).trans
      HomIsOver.comp_over)⟩
  have hEeq : I = E_x.comap φ.hom := by rw [← comap_comp, hφ, hfib]
  have := (E_x.isPullback_comap_subschemeι φ.hom).flip.isIso_fst_of_isIso
    (inferInstance : IsIso φ.hom)
  let e_sub : I.subscheme ≅ E_x.subscheme :=
    subschemeCongr hEeq ≪≫ asIso (subschemeMap (E_x.comap φ.hom) E_x φ.hom (E_x.le_map_comap _))
  have he_sub_over : e_sub.hom.IsOver (Spec (.of k)) := ⟨by
    simp only [e_sub, Iso.trans_hom, asIso_hom, Category.assoc]
    rw [over_eq_subschemeι_comp E_x,
      subschemeMap_subschemeι_assoc (E_x.comap φ.hom) E_x φ.hom (E_x.le_map_comap _),
      hφ_over.comp_over, subschemeCongr_hom_comp_subschemeι_assoc hEeq,
      ← over_eq_subschemeι_comp]⟩
  let e' : projectiveLine k ≅ E_x.subscheme := e ≪≫ e_sub
  have : e'.hom.IsOver (Spec (.of k)) :=
    ⟨by simp only [e', Iso.trans_hom, HomIsOver.comp_over]⟩
  obtain ⟨_, _, hdim⟩ := isRegular_of_isContraction_exceptionalCurve k hE b hx hc hfib
  rw [← finrank_cohomology_zero_trivial_comap_blowupToBase_eq_residueDegree k x hx hdim,
    ← Scheme.Hom.finrank_cohomology_trivial_of_isIso e'.hom k 0,
    projectiveLine.finrank_cohomology_zero_trivial]

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib e in
/-- The contracted point of a `(-1)`-curve isomorphic to `ℙ¹_k` over `k` is a `k`-rational
point of the target surface. -/
theorem exists_section_of_isContraction_minusOneCurve :
    ∃ σ : Spec (.of k) ⟶ Y',
      σ ≫ (Y' ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) ∧ σ (IsLocalRing.closedPoint k) = x :=
  exists_section_of_residueDegree_eq_one
    (residueDegree_eq_one_of_isContraction_minusOneCurve k hE b hx hc hfib e)

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib e in
/-- **Smoothness of the contracted surface over an arbitrary field.** Contracting a `(-1)`-curve
over `k` on a smooth projective integral scheme over `k` gives a surface smooth of relative
dimension two over `k`. -/
theorem smoothOfRelativeDimension_two_of_isContraction_minusOneCurve :
    SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k)) := by
  have : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  obtain ⟨_, _, hdim⟩ := isRegular_of_isContraction_exceptionalCurve k hE b hx hc hfib
  obtain ⟨σ, hσ, hσx⟩ := exists_section_of_isContraction_minusOneCurve k hE b hx hc hfib e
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

include k hOverY hOverY' hSmY hE hPropY' hx hc hfib in
omit hOverB in
/-- **Picard group of a contracted scheme.** `Pic(Y) ≃+ Pic(Y') × ℤ` via pullback and the class
of the contracted curve. -/
noncomputable def picardContractionEquiv :
    Additive (LineBundleClass Y') × ℤ ≃+ Additive (LineBundleClass Y) :=
  letI : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  letI : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  letI : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace (Y' ↘ Spec (.of k))
  letI : IsNoetherian Y' := ⟨⟩
  let hreg := isRegular_of_isContraction_exceptionalCurve k hE b hx hc hfib
  letI : IsRegular Y' := hreg.1
  let φ := isoBlowupOfIsContraction k hE b hx hc hfib
  (Y'.picardPointBlowupEquiv hx hreg.2.2).trans (LineBundleClass.pullbackEquiv φ).toAdditive

omit hOverB in
/-- The Picard group isomorphism decomposes a class as `b^* a + m [C]`. -/
@[simp]
theorem picardContractionEquiv_apply_toMul (a : Additive (LineBundleClass Y') × ℤ) :
    (picardContractionEquiv k hE b hx hc hfib a).toMul =
      LineBundleClass.pullback b a.1.toMul *
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ a.2 := by
  let : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  let : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  have hφ := isoBlowupOfIsContraction_hom_comp k hE b hx hc hfib
  have hmul := pullback_isoBlowupOfIsContraction_exceptionalClass k hE b hx hc hfib
  have hpull_eq (z) :
      ((LineBundleClass.pullbackEquiv (isoBlowupOfIsContraction k hE b hx hc hfib)).toAdditive
        z).toMul =
        LineBundleClass.pullbackEquiv (isoBlowupOfIsContraction k hE b hx hc hfib) z.toMul := rfl
  rw [picardContractionEquiv, AddEquiv.trans_apply, hpull_eq, LineBundleClass.pullbackEquiv_apply,
    Scheme.picardPointBlowupEquiv_apply_toMul, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_zpow, LineBundleClass.pullback_comp, hφ, hmul]

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib e in
/-- **Intersection pairing in contraction coordinates.**
`(b^* a₁ + m₁ C) · (b^* a₂ + m₂ C) = a₁ · a₂ - m₁ m₂`. -/
theorem classIntersectionNumber_contraction [Y'.IsProjectiveOver k]
    (a₁ a₂ : LineBundleClass Y') (m₁ m₂ : ℤ) :
    Chow.classIntersectionNumber k Y
        (LineBundleClass.pullback b a₁ *
          (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ m₁)
        (LineBundleClass.pullback b a₂ *
          (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ m₂) =
      Chow.classIntersectionNumber k Y' a₁ a₂ - m₁ * m₂ := by
  let : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  let : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  obtain ⟨_, _, hdim⟩ := isRegular_of_isContraction_exceptionalCurve k hE b hx hc hfib
  let I_x := (Y'.fromSpecResidueField x).ker
  let φ := isoBlowupOfIsContraction k hE b hx hc hfib
  have hφ := isoBlowupOfIsContraction_hom_comp k hE b hx hc hfib
  let : I_x.blowup.Over (Spec (.of k)) := ⟨I_x.blowupToBase ≫ (Y' ↘ Spec (.of k))⟩
  have : I_x.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hφ_over : φ.hom.IsOver (Spec (.of k)) :=
    ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Y' ↘ Spec (.of k))) hφ).trans
      HomIsOver.comp_over)⟩
  have hmul := pullback_isoBlowupOfIsContraction_exceptionalClass k hE b hx hc hfib
  have hpull (a : LineBundleClass Y') (m : ℤ) :
      LineBundleClass.pullback b a *
          (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ m =
        LineBundleClass.pullback φ.hom (LineBundleClass.pullback I_x.blowupToBase a *
          I_x.blowupExceptionalClass ^ m) := by
    rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_zpow,
      LineBundleClass.pullback_comp, hφ, hmul]
  rw [hpull, hpull, Chow.classIntersectionNumber_pullback_of_isIso k φ.hom,
    Chow.classIntersectionNumber_pointBlowup k hx hdim,
    residueDegree_eq_one_of_isContraction_minusOneCurve k hE b hx hc hfib e,
    Nat.cast_one, mul_one]

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib in
/-- The ramification ideal of a contraction of an exceptional curve over `k` is the ideal of the
contracted curve. -/
theorem ramificationIdealSheaf_of_isContraction_exceptionalCurve
    [SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k))] :
    ramificationIdealSheaf k b = I := by
  let : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  let Iₚ := vanishingIdeal (Closeds.mk (closure (Set.singleton x)) isClosed_closure)
  have hi : (Y'.fromSpecResidueField x).ker = Iₚ := by
    rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range, Scheme.range_fromSpecResidueField]; rfl
  let φ : Y ≅ Iₚ.blowup :=
    isoBlowupOfIsContraction k hE b hx hc hfib ≪≫ eqToIso (congrArg IdealSheafData.blowup hi)
  have hφ : φ.hom ≫ Iₚ.blowupToBase = b := by
    dsimp [φ]
    rw [Category.assoc, eqToHom_blowup_comp hi, isoBlowupOfIsContraction_hom_comp]
  let : Iₚ.blowup.Over (Spec (.of k)) := ⟨Iₚ.blowupToBase ≫ (Y' ↘ Spec (.of k))⟩
  have : Iₚ.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have hφ_over : φ.hom.IsOver (Spec (.of k)) :=
    ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (Y' ↘ Spec (.of k))) hφ).trans
      HomIsOver.comp_over)⟩
  have hram := ramificationIdealSheaf_blowupToBase_of_smoothOfRelativeDimension k hx
  have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
    rw [show algebraMap k k = RingHom.id k from rfl, CommRingCat.ofHom_id, Spec.map_id]
  have H_X : IsPullback φ.hom (Y ↘ Spec (.of k)) (Iₚ.blowup ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) :=
    hid ▸ IsPullback.of_horiz_isIso ⟨by rw [hφ_over.comp_over, Category.comp_id]⟩
  have H_Y : IsPullback (𝟙 Y') (Y' ↘ Spec (.of k)) (Y' ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) :=
    hid ▸ IsPullback.of_horiz_isIso ⟨by simp⟩
  have : Smooth (Iₚ.blowup ↘ Spec (.of k)) := by
    have hsm : Smooth (φ.symm.hom ≫ (Y ↘ Spec (.of k))) := inferInstance
    simpa [hφ_over.comp_over] using hsm
  have hbc := (comap_ramificationIdealSheaf H_X H_Y (by rw [hφ, Category.comp_id])).symm
  rw [hbc, hram, ← comap_comp, hφ]
  exact (congrArg (·.comap b) hi.symm).trans hfib

include k hOverY hOverY' hSmY hE hPropY' hx hc hfib in
omit hOverB in
/-- Higher direct images of `𝒪_Y` along a contraction of an exceptional curve vanish. -/
theorem isZero_higherDirectImage_of_isContraction_exceptionalCurve (q : ℕ) :
    IsZero ((b.higherDirectImage (q + 1)).obj (SheafOfModules.unit Y.ringCatSheaf)) := by
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian (Y' ↘ Spec (.of k))
  obtain ⟨_, _, hdim⟩ := isRegular_of_isContraction_exceptionalCurve k hE b hx hc hfib
  let I_x := (Y'.fromSpecResidueField x).ker
  let φ := isoBlowupOfIsContraction k hE b hx hc hfib
  have hφ := isoBlowupOfIsContraction_hom_comp k hE b hx hc hfib
  have hi : I_x = vanishingIdeal ⟨closure {x}, isClosed_closure⟩ :=
    Scheme.ker_fromSpecResidueField_eq_vanishingIdeal x
  have hz := isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton hx hdim q
  rw [← hi] at hz
  have H : IsPullback φ.hom b I_x.blowupToBase (𝟙 Y') :=
    IsPullback.of_horiz_isIso ⟨by rw [hφ, Category.comp_id]⟩
  have : IsIso ((higherDirectImageBaseChange H.w (q + 1)).app
      (SheafOfModules.unit I_x.blowup.ringCatSheaf)) :=
    H.isIso_higherDirectImageBaseChange_app (q + 1) _
  have h1 := IsZero.of_iso hz ((Scheme.Modules.pullbackId Y').app _)
  have h2 := h1.of_iso (asIso ((higherDirectImageBaseChange H.w (q + 1)).app _)).symm
  exact h2.of_iso
    ((b.higherDirectImage (q + 1)).mapIso (Scheme.Modules.pullbackObjUnitIso φ.hom)).symm

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib in
/-- **Cohomology comparison for a contraction.** For every finite locally free sheaf `E` on `Y'`
and every degree `i`, pullback along `b` gives a `k`-linear equivalence
`Hⁱ(Y', E) ≃ₗ[k] Hⁱ(Y, b^* E)`. -/
noncomputable def cohomologyPullbackLinearEquivOfIsContraction
    (E : FiniteLocallyFreeSheaf Y') (i : ℕ) :
    Cohomology E.obj i ≃ₗ[k] Cohomology ((FiniteLocallyFreeSheaf.pullback b).obj E).obj i :=
  b.cohomologyPullbackLinearEquivOfIsIsoApp k (fun U ↦ IsContraction.isIso_app U)
    (fun q ↦ isZero_higherDirectImage_of_isContraction_exceptionalCurve k hE b hx hc hfib q) E i

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib in
/-- **Structure sheaf cohomology is preserved by contracting an exceptional curve.**
`Hⁱ(Y', 𝒪_{Y'}) ≃ₗ[k] Hⁱ(Y, 𝒪_Y)` in every degree `i`. -/
noncomputable def cohomologyTrivialLinearEquivOfIsContraction (i : ℕ) :
    Cohomology (InvertibleSheaf.trivial Y').obj i ≃ₗ[k]
      Cohomology (InvertibleSheaf.trivial Y).obj i :=
  (cohomologyPullbackLinearEquivOfIsContraction k hE b hx hc hfib
    ((InvertibleSheaf.toFiniteLocallyFree Y').obj (InvertibleSheaf.trivial Y')) i).trans
    (_root_.AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso k
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b _) ≪≫
        InvertibleSheaf.pullbackTrivialObjIso b) i)

end ContractionProperties

section SurfaceContractionProperties

variable (k : Type u) [Field k] {Y Y' : Scheme.{u}} [hOverY : Y.Over (Spec (.of k))]
  [hOverY' : Y'.Over (Spec (.of k))] [IsIntegral Y]
  [hSmY : SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))]
  {I : Y.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
  (b : Y ⟶ Y') [hOverB : b.IsOver (Spec (.of k))] [IsContraction b]
  [hPropY' : IsProper (Y' ↘ Spec (.of k))] {x : Y'} (hx : IsClosed ({x} : Set Y'))
  (hc : b.centre = {x}) (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)

private noncomputable def tensorDualCongrIso {X : Scheme.{u}} (L : InvertibleSheaf X)
    {I J : X.IdealSheafData} (h : I = J) (hJ : J.IsEffectiveCartier) :
    (InvertibleSheaf.tensorProduct L (h.symm ▸ hJ).toInvertibleSheaf.dual).obj ≅
      (InvertibleSheaf.tensorProduct L hJ.toInvertibleSheaf.dual).obj := by
  subst h; exact Iso.refl _

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib in
/-- **Canonical bundle of a contracted surface.** `ω_Y ≅ b^* ω_{Y'} ⊗ 𝒪_Y(C)`. -/
noncomputable def canonicalBundleIsoPullbackTensorDualOfIsContraction
    [SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k))] :
    (Y.canonicalBundle k 2).obj ≅
      (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback b).obj (Y'.canonicalBundle k 2))
        hE.isEffectiveCartier.toInvertibleSheaf.dual).obj := by
  haveI : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  have hram := ramificationIdealSheaf_of_isContraction_exceptionalCurve k hE b hx hc hfib
  exact canonicalBundleIsoPullbackTensorDualRamificationIdeal k b 2
    (hram.symm ▸ hE.isEffectiveCartier) ≪≫ tensorDualCongrIso _ hram hE.isEffectiveCartier

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib in
/-- In the Picard group, `K_Y = b^* K_{Y'} + C`. -/
theorem mk_canonicalBundle_of_isContraction_exceptionalCurve
    [SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k))] :
    LineBundleClass.mk (Y.canonicalBundle k 2) =
      LineBundleClass.pullback b (LineBundleClass.mk (Y'.canonicalBundle k 2)) *
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  have hram := ramificationIdealSheaf_of_isContraction_exceptionalCurve k hE b hx hc hfib
  simpa [hram] using mk_canonicalBundle_eq_pullback_mul_inv_ramification k b 2
    (hram.symm ▸ hE.isEffectiveCartier)

variable (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))]

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib e in
/-- Contracting a `(-1)`-curve raises `K²` by one: `K_Y² + 1 = K_{Y'}²`. -/
theorem classIntersectionNumber_canonical_of_isContraction_minusOneCurve
    [Y'.IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k))] :
    Chow.classIntersectionNumber k Y (LineBundleClass.mk (Y.canonicalBundle k 2))
        (LineBundleClass.mk (Y.canonicalBundle k 2)) + 1 =
      Chow.classIntersectionNumber k Y' (LineBundleClass.mk (Y'.canonicalBundle k 2))
        (LineBundleClass.mk (Y'.canonicalBundle k 2)) := by
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  rw [mk_canonicalBundle_of_isContraction_exceptionalCurve k hE b hx hc hfib]
  have h1 := classIntersectionNumber_contraction k hE b hx hc hfib e
    (LineBundleClass.mk (Y'.canonicalBundle k 2)) (LineBundleClass.mk (Y'.canonicalBundle k 2)) 1 1
  simp only [zpow_one, one_mul] at h1
  omega

omit hOverB e in
private noncomputable def picardContractionMulEquiv :
    LineBundleClass Y' × Multiplicative ℤ ≃* LineBundleClass Y :=
  haveI : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  ((MulEquiv.prodMultiplicative (Additive (LineBundleClass Y')) ℤ).trans
    (MulEquiv.prodCongr (MulEquiv.multiplicativeAdditive (LineBundleClass Y'))
      (MulEquiv.refl _))).symm.trans
    (AddEquiv.toMultiplicativeLeft (picardContractionEquiv k hE b hx hc hfib))

omit hOverB e in
private theorem picardContractionMulEquiv_apply (a : LineBundleClass Y') (m : ℤ) :
    picardContractionMulEquiv k hE b hx hc hfib (a, Multiplicative.ofAdd m) =
      LineBundleClass.pullback b a *
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ m := by
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  simp [picardContractionMulEquiv]

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib e in
private theorem mem_numericallyTrivialClasses_picardContractionEquiv_iff
    [Y.IsProjectiveOver k] [Y'.IsProjectiveOver k]
    (a : Additive (LineBundleClass Y') × ℤ) :
    haveI : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
    (picardContractionEquiv k hE b hx hc hfib a).toMul ∈
        LineBundleClass.numericallyTrivialClasses k (Y ↘ Spec (.of k)) ↔
      a.1.toMul ∈ LineBundleClass.numericallyTrivialClasses k (Y' ↘ Spec (.of k)) ∧ a.2 = 0 := by
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  have : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  have : SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_two_of_isContraction_minusOneCurve k hE b hx hc hfib e
  have hiff (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
      [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] (u : LineBundleClass X) :
      LineBundleClass.NumericallyTrivial k (X ↘ Spec (.of k)) u ↔
        ∀ c, Chow.classIntersectionNumber k X u c = 0 := by
    rw [← one_mul u, ← inv_one, ← Chow.numericallyEquivalent_iff_numericallyTrivial_of_smooth
      (k := k), Chow.numericallyEquivalent_iff]
    simp [Chow.classIntersectionNumber_one_left, eq_comm]
  simp only [LineBundleClass.mem_numericallyTrivialClasses, hiff,
    picardContractionEquiv_apply_toMul]
  constructor
  · intro h
    have hm : a.2 = 0 := by
      have hC := h (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹
      have h0 := classIntersectionNumber_contraction k hE b hx hc hfib e a.1.toMul 1 a.2 1
      simp only [zpow_one, LineBundleClass.pullback_one, one_mul,
        Chow.classIntersectionNumber_one_right, zero_sub, mul_one] at h0
      linarith
    refine ⟨fun c ↦ ?_, hm⟩
    have hc' := h (LineBundleClass.pullback b c)
    have h0 := classIntersectionNumber_contraction k hE b hx hc hfib e a.1.toMul c a.2 0
    simp only [zpow_zero, mul_one, mul_zero, sub_zero] at h0
    exact h0.symm.trans hc'
  · rintro ⟨ha, hm⟩ c
    obtain ⟨⟨d, n⟩, hdn⟩ := (picardContractionEquiv k hE b hx hc hfib).surjective (Additive.ofMul c)
    have h0 := classIntersectionNumber_contraction k hE b hx hc hfib e a.1.toMul d.toMul a.2 n
    have hce : c = (picardContractionEquiv k hE b hx hc hfib (d, n)).toMul :=
      (congrArg Additive.toMul hdn).symm
    rw [hce, picardContractionEquiv_apply_toMul, h0, ha d.toMul, hm, zero_mul, sub_zero]

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib e in
private theorem map_numericallyTrivialClasses_prod_bot
    [Y.IsProjectiveOver k] [Y'.IsProjectiveOver k] :
    ((LineBundleClass.numericallyTrivialClasses k (Y' ↘ Spec (.of k))).prod
        (⊥ : Subgroup (Multiplicative ℤ))).map
      (picardContractionMulEquiv k hE b hx hc hfib : _ →* _) =
      LineBundleClass.numericallyTrivialClasses k (Y ↘ Spec (.of k)) := by
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  ext c
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv]
  obtain ⟨⟨a, m⟩, rfl⟩ := (picardContractionMulEquiv k hE b hx hc hfib).surjective c
  induction m using Multiplicative.rec with | ofAdd m =>
  rw [MulEquiv.symm_apply_apply, picardContractionMulEquiv_apply, Subgroup.mem_prod,
    Subgroup.mem_bot]
  have hmem := mem_numericallyTrivialClasses_picardContractionEquiv_iff k hE b hx hc hfib e
    (Additive.ofMul a, m)
  simp only [picardContractionEquiv_apply_toMul, toMul_ofMul] at hmem
  rw [hmem]
  simp

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib e in
/-- **Numerical group of a contracted surface.**
`Num(Y/k) ≃+ Num(Y'/k) × ℤ` via pullback and the class of the contracted curve. -/
noncomputable def numContractionEquiv [Y.IsProjectiveOver k] [Y'.IsProjectiveOver k] :
    Additive (LineBundleClass Y' ⧸
        LineBundleClass.numericallyTrivialClasses k (Y' ↘ Spec (.of k))) × ℤ ≃+
      Additive (LineBundleClass Y ⧸
        LineBundleClass.numericallyTrivialClasses k (Y ↘ Spec (.of k))) :=
  ((AddEquiv.prodCongr (AddEquiv.refl _) (AddEquiv.additiveMultiplicative ℤ).symm).trans
    (AddEquiv.prodAdditive _ _).symm).trans
    ((((MulEquiv.prodCongr (MulEquiv.refl _) QuotientGroup.quotientBot.symm).trans
      (QuotientGroup.prodMulEquiv _ _).symm).trans
      (QuotientGroup.congr _ _ (picardContractionMulEquiv k hE b hx hc hfib)
        (map_numericallyTrivialClasses_prod_bot k hE b hx hc hfib e))).toAdditive)

include hOverY hOverY' hSmY hE hOverB hPropY' hx hc hfib e in
/-- The numerical group isomorphism decomposes a numerical class as `b^* a + m [C]`. -/
@[simp]
theorem numContractionEquiv_apply_toMul [Y.IsProjectiveOver k] [Y'.IsProjectiveOver k]
    (a : LineBundleClass Y') (m : ℤ) :
    (numContractionEquiv k hE b hx hc hfib e
        (Additive.ofMul (QuotientGroup.mk a), m)).toMul =
      QuotientGroup.mk (LineBundleClass.pullback b a *
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ m) := by
  simp [numContractionEquiv, QuotientGroup.congr_mk, picardContractionMulEquiv_apply]

end SurfaceContractionProperties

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
  obtain ⟨Y', b, g, x, hcon, hprop, hproj, hcomp, hx, hc, hfib, -, -⟩ :=
    hE.exists_contraction_of_isAmple (Y ↘ Spec (.of k)) hL
  let : Y'.Over (Spec (.of k)) := ⟨g⟩
  have : b.IsOver (Spec (.of k)) := ⟨hcomp⟩
  have : IsProper g := hprop
  have : Smooth (Y ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 (Y ↘ Spec (.of k))
  have : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  have : SmoothOfRelativeDimension 2 (Y' ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_two_of_isContraction_minusOneCurve k hE b hx hc hfib e
  refine ⟨Y', b, g, x, hcon, hcomp, hx, hc, hfib, ‹_›, hproj, ‹_›,
    isIso_blowupLift_of_isContraction_exceptionalCurve k hE b hx hc hfib,
    fun hgi ↦
      have : GeometricallyIntegral (b ≫ g) := hcomp.symm ▸ hgi
      b.geometricallyIntegral_of_isSchemeTheoreticallyDominant_comp g,
    residueDegree_eq_one_of_isContraction_minusOneCurve k hE b hx hc hfib e,
    exists_section_of_isContraction_minusOneCurve k hE b hx hc hfib e,
    ⟨picardContractionEquiv k hE b hx hc hfib⟩,
    mk_canonicalBundle_of_isContraction_exceptionalCurve k hE b hx hc hfib,
    classIntersectionNumber_canonical_of_isContraction_minusOneCurve k hE b hx hc hfib e,
    fun i ↦ ⟨cohomologyTrivialLinearEquivOfIsContraction k hE b hx hc hfib i⟩,
    ⟨numContractionEquiv k hE b hx hc hfib e⟩⟩

end Existence

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
