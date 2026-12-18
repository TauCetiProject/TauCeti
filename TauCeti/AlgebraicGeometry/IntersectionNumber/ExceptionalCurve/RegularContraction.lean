/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.Ramification
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Blowup
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Castelnuovo
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Fibers.Composition

import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Contraction on regular schemes

A contraction of an exceptional curve identifies the source with the blowup of the target
at the centre. This identification determines the Picard group and preserves cohomology.
The higher direct images vanish in positive degrees. The resulting linear equivalences
for finite locally free sheaves and the structure sheaf work over any commutative base ring.

## References

* The Stacks Project, [Tag 0AGS](https://stacks.math.columbia.edu/tag/0AGS).
-/

public section

open CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

section RegularContraction

/-- The closed center of an exceptional contraction has local dimension two. -/
theorem ringKrullDim_stalk_of_isContraction {Y Y' : Scheme.{u}} [IsRegular Y]
    [IsLocallyNoetherian Y'] {I : Y.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
    (b : Y ⟶ Y') [IsContraction b] {x : Y'} (hc : b.centre = {x})
    (hfib : (Y'.fromSpecResidueField x).ker.comap b = I) :
    ringKrullDim (Y'.presheaf.stalk x) = 2 :=
  (hE.isRegular_of_isContraction_exceptionalCurve b hc hfib).2.2

variable {Y Y' : Scheme.{u}} [IsRegular Y] [IsIntegral Y] [IsLocallyNoetherian Y']
  {I : Y.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
  (b : Y ⟶ Y') [IsContraction b] {x : Y'} (hc : b.centre = {x})
  (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)

include hc in
/-- A contraction of an exceptional curve on a regular integral scheme identifies with the
blow-up of the locally Noetherian target at the contracted point. -/
theorem isIso_blowupLift_of_isContraction_exceptionalCurve :
    IsIso ((Y'.fromSpecResidueField x).ker.blowupLift b (hfib.symm ▸ hE.isEffectiveCartier)) := by
  have : IsRegular Y' := (hE.isRegular_of_isContraction_exceptionalCurve b hc hfib).1
  have hdim := hE.ringKrullDim_stalk_of_isContraction b hc hfib
  have hx : IsClosed ({x} : Set Y') := b.isClosed_singleton_of_centre_eq_singleton hc
  have : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  have : IsRegular (Y'.fromSpecResidueField x).ker.blowup :=
    Y'.isRegular_blowup_ker_fromSpecResidueField hx hdim
  have : IsNormalScheme (Y'.fromSpecResidueField x).ker.blowup := IsRegular.isNormal
  have hU := ((b).support_compl_ker_fromSpecResidueField_eq_isoLocus hc).le
  have hdense : Dense (b ⁻¹' (b.isoLocus : Set Y')) := by
    refine hE.isEffectiveCartier.dense_support_compl.mono fun y hy ↦ ?_
    rw [Closeds.coe_compl, Set.mem_compl_iff, ← hfib,
      b.coe_support_comap_ker_fromSpecResidueField hx] at hy
    rwa [← b.compl_centre, hc, Set.preimage_compl]
  have hmod : IsModification b := IsModification.of_witness b (U := b.isoLocus)
    ⟨b.surjective.denseRange.dense_of_mapsTo b.continuous hdense (Set.mapsTo_preimage _ _),
      hdense, inferInstance⟩
  exact hE.isIso_blowupLift b hfib hU

/-- The canonical identification with the blowup of the target at the centre. -/
noncomputable def isoBlowupOfIsContraction :
    Y ≅ (Y'.fromSpecResidueField x).ker.blowup :=
  have := isIso_blowupLift_of_isContraction_exceptionalCurve hE b hc hfib
  asIso ((Y'.fromSpecResidueField x).ker.blowupLift b (hfib.symm ▸ hE.isEffectiveCartier))

@[reassoc (attr := simp)]
theorem isoBlowupOfIsContraction_hom_comp :
    (isoBlowupOfIsContraction hE b hc hfib).hom ≫
        (Y'.fromSpecResidueField x).ker.blowupToBase = b :=
  blowupLift_blowupToBase _ _ _

/-- The exceptional class pulls back to the inverse of the invertible ideal of the curve. -/
theorem pullback_isoBlowupOfIsContraction_exceptionalClass :
    LineBundleClass.pullback (isoBlowupOfIsContraction hE b hc hfib).hom
        (Y'.fromSpecResidueField x).ker.blowupExceptionalClass =
      (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ := by
  have hφ := isoBlowupOfIsContraction_hom_comp hE b hc hfib
  have hcomap : ((Y'.fromSpecResidueField x).ker.comap
      (Y'.fromSpecResidueField x).ker.blowupToBase).comap
        (isoBlowupOfIsContraction hE b hc hfib).hom = I := by
    rw [← comap_comp, hφ, hfib]
  rw [blowupExceptionalClass_def, LineBundleClass.pullback_inv, inv_inj]
  have hcart := (Y'.fromSpecResidueField x).ker.isEffectiveCartier_comap_blowupToBase
  exact (hcart.pullback_mk_toInvertibleSheaf (hcomap.symm ▸ hE.isEffectiveCartier)).trans
    (LineBundleClass.mk_toInvertibleSheaf_congr _ hE.isEffectiveCartier hcomap)

/-- The pullback of a point-blowup class is expressed by the corresponding contraction
coordinates on the original scheme. -/
theorem pullback_isoBlowupOfIsContraction_mul_zpow (a : LineBundleClass Y') (m : ℤ) :
    LineBundleClass.pullback (isoBlowupOfIsContraction hE b hc hfib).hom
        (LineBundleClass.pullback (Y'.fromSpecResidueField x).ker.blowupToBase a *
          (Y'.fromSpecResidueField x).ker.blowupExceptionalClass ^ m) =
      LineBundleClass.pullback b a *
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ m := by
  rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_zpow,
    LineBundleClass.pullback_comp, isoBlowupOfIsContraction_hom_comp,
    pullback_isoBlowupOfIsContraction_exceptionalClass]

/-- **Picard group of a contracted scheme.** `Pic(Y) ≃+ Pic(Y') × ℤ` via pullback and the class
of the contracted curve. -/
noncomputable def picardContractionEquiv [CompactSpace Y'] :
    Additive (LineBundleClass Y') × ℤ ≃+ Additive (LineBundleClass Y) :=
  let hfacts := hE.isRegular_of_isContraction_exceptionalCurve b hc hfib
  letI : IsIntegral Y' := b.isIntegral_of_isSchemeTheoreticallyDominant
  letI : IsRegular Y' := hfacts.1
  have hx : IsClosed ({x} : Set Y') := b.isClosed_singleton_of_centre_eq_singleton hc
  letI : IsNoetherian Y' := ⟨⟩
  let φ := isoBlowupOfIsContraction hE b hc hfib
  (Y'.picardPointBlowupEquiv hx hfacts.2.2).trans (LineBundleClass.pullbackEquiv φ).toAdditive

/-- The Picard group isomorphism decomposes a class as `b^* a + m [C]`. -/
@[simp]
theorem picardContractionEquiv_apply_toMul [CompactSpace Y']
    (a : Additive (LineBundleClass Y') × ℤ) :
    (picardContractionEquiv hE b hc hfib a).toMul =
      LineBundleClass.pullback b a.1.toMul *
        (LineBundleClass.mk hE.isEffectiveCartier.toInvertibleSheaf)⁻¹ ^ a.2 := by
  rw [picardContractionEquiv, AddEquiv.trans_apply, MulEquiv.toAdditive_apply_apply,
    toMul_ofMul, LineBundleClass.pullbackEquiv_apply,
    Scheme.picardPointBlowupEquiv_apply_toMul, pullback_isoBlowupOfIsContraction_mul_zpow]

include hE hc hfib in
/-- Higher direct images of `𝒪_Y` along a contraction of an exceptional curve vanish. -/
theorem isZero_higherDirectImage_of_isContraction_exceptionalCurve (q : ℕ) :
    IsZero ((b.higherDirectImage (q + 1)).obj (SheafOfModules.unit Y.ringCatSheaf)) := by
  have : IsRegular Y' := (hE.isRegular_of_isContraction_exceptionalCurve b hc hfib).1
  have hdim := hE.ringKrullDim_stalk_of_isContraction b hc hfib
  have hx : IsClosed ({x} : Set Y') := b.isClosed_singleton_of_centre_eq_singleton hc
  let I_x := (Y'.fromSpecResidueField x).ker
  let φ := isoBlowupOfIsContraction hE b hc hfib
  have hφ := isoBlowupOfIsContraction_hom_comp hE b hc hfib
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

end RegularContraction

section OverBase

noncomputable section

scoped instance blowupOver {X S : Scheme.{u}} [X.Over S] (J : X.IdealSheafData) :
    J.blowup.Over S := ⟨J.blowupToBase ≫ (X ↘ S)⟩

scoped instance blowupToBaseIsOver {X S : Scheme.{u}} [X.Over S] (J : X.IdealSheafData) :
    J.blowupToBase.IsOver S := ⟨rfl⟩

end

variable (R : Type u) [CommRing R] {Y Y' : Scheme.{u}} [hOverY : Y.Over (Spec (.of R))]
  [hOverY' : Y'.Over (Spec (.of R))] [IsIntegral Y]
  {I : Y.IdealSheafData} (hE : I.IsExceptionalCurveOfFirstKind)
  (b : Y ⟶ Y') [hOverB : b.IsOver (Spec (.of R))] [IsContraction b]
  {x : Y'} (hc : b.centre = {x}) (hfib : (Y'.fromSpecResidueField x).ker.comap b = I)

include hOverB in
/-- The canonical blowup identification respects the base scheme. -/
theorem isoBlowupOfIsContraction_hom_isOver
    [IsRegular Y] [IsLocallyNoetherian Y']
    [(Y'.fromSpecResidueField x).ker.blowup.Over (Spec (.of R))]
    [(Y'.fromSpecResidueField x).ker.blowupToBase.IsOver (Spec (.of R))] :
    (isoBlowupOfIsContraction hE b hc hfib).hom.IsOver (Spec (.of R)) :=
  ⟨by
    rw [← HomIsOver.comp_over (f := (Y'.fromSpecResidueField x).ker.blowupToBase),
      ← Category.assoc, isoBlowupOfIsContraction_hom_comp, HomIsOver.comp_over]⟩
include hOverB hE hc hfib in
/-- **Cohomology comparison for a contraction.** For every finite locally free sheaf `E` on `Y'`
and every degree `i`, the projection formula and Leray comparison give a `R`-linear equivalence
`Hⁱ(Y', E) ≃ₗ[R] Hⁱ(Y, b^* E)`. -/
noncomputable def cohomologyPullbackLinearEquivOfIsContraction
    [IsRegular Y] [IsLocallyNoetherian Y'] (E : FiniteLocallyFreeSheaf Y') (i : ℕ) :
    Cohomology E.obj i ≃ₗ[R] Cohomology ((FiniteLocallyFreeSheaf.pullback b).obj E).obj i :=
  b.cohomologyPullbackLinearEquivOfIsIsoApp R (fun U ↦ IsContraction.isIso_app U)
    (fun q ↦ isZero_higherDirectImage_of_isContraction_exceptionalCurve hE b hc hfib q) E i

include hOverB hE hc hfib in
/-- **Structure sheaf cohomology is preserved by contracting an exceptional curve.**
`Hⁱ(Y', 𝒪_{Y'}) ≃ₗ[R] Hⁱ(Y, 𝒪_Y)` in every degree `i`. -/
noncomputable def cohomologyTrivialLinearEquivOfIsContraction [IsRegular Y] [IsLocallyNoetherian Y']
    (i : ℕ) :
    Cohomology (InvertibleSheaf.trivial Y').obj i ≃ₗ[R]
      Cohomology (InvertibleSheaf.trivial Y).obj i :=
  (cohomologyPullbackLinearEquivOfIsContraction R hE b hc hfib
    ((InvertibleSheaf.toFiniteLocallyFree Y').obj (InvertibleSheaf.trivial Y')) i).trans
    (_root_.AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso R
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b _) ≪≫
        InvertibleSheaf.pullbackTrivialObjIso b) i)

include hOverB in
/-- The contraction comparison applies the cohomology map of the projection-formula isomorphism
followed by the forward acyclic direct-image comparison. -/
theorem cohomologyPullbackLinearEquivOfIsContraction_apply [IsRegular Y] [IsLocallyNoetherian Y']
    (E : FiniteLocallyFreeSheaf Y') (i : ℕ) (z : Cohomology E.obj i) :
    cohomologyPullbackLinearEquivOfIsContraction R hE b hc hfib E i z =
      (b.cohomologyPushforwardIsoOfIsZeroHigherDirectImage
        ((FiniteLocallyFreeSheaf.pullback b).obj E).obj
        (fun q ↦ FiniteLocallyFreeSheaf.isZero_higherDirectImage_pullback b E (q + 1)
          (isZero_higherDirectImage_of_isContraction_exceptionalCurve hE b hc hfib q)) i).hom
        (cohomologyMapBaseLinear R Y'
          (b.pushforwardPullbackIsoOfIsIsoApp (fun U ↦ IsContraction.isIso_app U) E).hom i z) := by
  exact b.cohomologyPullbackLinearEquivOfIsIsoApp_apply R _ _ E i z

include hOverB in
/-- The structure-sheaf comparison applies the finite locally free comparison and then
identifies the pulled-back trivial sheaf with the trivial sheaf on the source. -/
theorem cohomologyTrivialLinearEquivOfIsContraction_apply [IsRegular Y] [IsLocallyNoetherian Y']
    (i : ℕ) (z : Cohomology (InvertibleSheaf.trivial Y').obj i) :
    cohomologyTrivialLinearEquivOfIsContraction R hE b hc hfib i z =
      cohomologyMapBaseLinear R Y
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b _) ≫
          (InvertibleSheaf.pullbackTrivialObjIso b).hom) i
        (cohomologyPullbackLinearEquivOfIsContraction R hE b hc hfib
          ((InvertibleSheaf.toFiniteLocallyFree Y').obj (InvertibleSheaf.trivial Y')) i z) := by
  rw [cohomologyTrivialLinearEquivOfIsContraction, LinearEquiv.trans_apply,
    cohomologyBaseLinearEquivOfIso_apply, Iso.trans_hom, eqToIso.hom]

end OverBase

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
  have : IsRegular Y' := (hE.isRegular_of_isContraction_exceptionalCurve b hc hfib).1
  have hdim := hE.ringKrullDim_stalk_of_isContraction b hc hfib
  have hx : IsClosed ({x} : Set Y') := b.isClosed_singleton_of_centre_eq_singleton hc
  let I_x := (Y'.fromSpecResidueField x).ker
  let φ := isoBlowupOfIsContraction hE b hc hfib
  have hφ := isoBlowupOfIsContraction_hom_comp hE b hc hfib
  have hφ_over := isoBlowupOfIsContraction_hom_isOver R hE b hc hfib
  -- Generalize the ideal before rewriting because both the blowup scheme and its
  -- structure morphism depend on the chosen ideal.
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

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
