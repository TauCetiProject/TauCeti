/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree.Pushforward
public import TauCeti.AlgebraicGeometry.Hilbert.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.CompleteLinearSystem.Fibre
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
public import TauCeti.AlgebraicGeometry.Quotient.RelationFamily.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Universal
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Separated
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.LineBundle.CompleteLinearSystem.RelativeDivisor
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.BaseChange
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.PicZero
import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank

/-!
# The high degree Abel relation of a curve

The line bundle of the universal degree divisor has a bundle of sections in degrees
greater than `2g - 2`. Its complete linear system is defined over the entire divisor
scheme, without a point on the original curve or a represented Picard component.

For a locally Noetherian divisor scheme, `highDegreeAbelRelation` represents equality of
degree-`d` Abel classes on every test scheme: two points have equal classes exactly when they
lift uniquely to the relation. It is an internal equivalence relation and a closed subscheme of
the product of the divisor scheme with itself. Both projections are proper and smooth of
relative dimension `d - g`. Equality of the families defined by the relation is also equivalent
to equality of the Abel classes.

See S. L. Kleiman, *The Picard scheme*, Theorem 3.13 and the proof of Theorem 4.8.
-/

public noncomputable section

open CategoryTheory Limits Opposite

open TauCeti.AlgebraicGeometry

namespace CategoryTheory.Functor.RepresentableBy

open _root_.AlgebraicGeometry Scheme.Modules FiniteLocallyFreeSheaf ProjectiveBundles

universe u

variable {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))]

local notation "fC" => C ↘ Spec (CommRingCat.of k)

variable {d : ℕ} {H : Over (Spec (.of k))}

local notation "XH" => Limits.pullback H.hom fC
local notation "p" => Limits.pullback.fst H.hom fC
local notation "aC" => Limits.pullback.snd H.hom fC
local notation "Rep" => Functor.RepresentableBy
  (Subfunctor.toFunctor (relativeEffectiveCartierDegreeSubfunctor fC d)) H

/-- The line bundle of the universal degree divisor on the curve over its divisor scheme. -/
def universalDegreeDivisorLineBundle (eH : Rep) : InvertibleSheaf XH := by
  have h := Functor.RepresentableBy.isRelativeEffectiveCartier_universalIdeal
    (f := fC) (d := d) eH
  exact h.isEffectiveCartier.toInvertibleSheaf.dual

omit [GeometricallyConnected fC] in
/-- The Abel class of the universal divisor is the class of its line bundle. -/
theorem abelMap_app_universal_eq_mk (eH : Rep) :
    (abelMap fC).app (op H) (ULift.up (eH.homEquiv (𝟙 H)).val) =
      QuotientGroup.mk (LineBundleClass.mk (universalDegreeDivisorLineBundle eH)) := by
  rw [abelMap_app_apply, divisorBundleClass_def, universalDegreeDivisorLineBundle,
    ← LineBundleClass.inv_mk]
  rw [LineBundleClass.mk_toInvertibleSheaf_congr _ _
    eH.universalIdeal_relativeEffectiveCartierDegreeIdealInclusion]

/-- The degree of the universal divisor line bundle on any residue fibre equals the degree
represented by the divisor scheme. -/
theorem eulerDegree_fiber_universalDegreeDivisorLineBundle (eH : Rep) (s : H.left) :
    letI := (p).fiberOverSpecResidueField s
    ((InvertibleSheaf.pullback ((p).fiberι s)).obj
      (universalDegreeDivisorLineBundle eH)).eulerDegree (H.left.residueField s) = (d : ℤ) := by
  exact eulerDegree_fiber_eq_of_mk_eq_abelMap_app fC (eH.homEquiv (𝟙 H))
    (abelMap_app_universal_eq_mk eH).symm s

omit [IsProper fC] [SmoothOfRelativeDimension 1 fC] [GeometricallyConnected fC] in
private theorem isPullback_universalDegreeDivisorCurve : IsPullback aC p fC H.hom :=
  (IsPullback.of_hasPullback H.hom fC).flip

variable [IsLocallyNoetherian H.left]

/-- At high degree the direct image of the universal divisor line bundle is locally free of
rank `d + 1 - g`. -/
def universalDegreeDivisorSections (eH : Rep) (hd : 2 * (C.genus k : ℤ) - 2 < (d : ℤ)) :
    FiniteLocallyFreeSheaf.FixedRank H.left (d + 1 - C.genus k) := by
  let _ : H.left.Over (Spec (.of k)) := ⟨H.hom⟩
  refine (universalDegreeDivisorLineBundle eH).highDegreePushforwardFixedRankOfIsPullback (f := p)
    (isPullback_universalDegreeDivisorCurve (C := C) (H := H)) (d + 1 - C.genus k) (d : ℤ) hd
    (eulerDegree_fiber_universalDegreeDivisorLineBundle eH) ?_
  have h : C.genus k ≤ d + 1 := by omega
  rw [Int.ofNat_sub h, Nat.cast_add, Nat.cast_one]

variable (eH :
    (relativeEffectiveCartierDegreeSubfunctor (C ↘ Spec (.of k)) d).toFunctor.RepresentableBy H)
  (hd : 2 * (C.genus k : ℤ) - 2 < (d : ℤ))

local notation "L" => universalDegreeDivisorLineBundle eH

/-- The underlying sheaf of the section bundle is the direct image of the universal divisor
line bundle. -/
theorem universalDegreeDivisorSections_obj_obj :
    (universalDegreeDivisorSections eH hd).obj.obj = (pushforward p).obj (L).obj := by
  unfold universalDegreeDivisorSections
  apply InvertibleSheaf.highDegreePushforwardFixedRankOfIsPullback_obj_obj

include eH hd in
/-- The section bundle of the universal divisor commutes with arbitrary base change. -/
theorem isIso_pushforwardBaseChange_universalDegreeDivisorLineBundle
    {T Y : Scheme.{u}} {b : T ⟶ H.left} {q : Y ⟶ XH} {p' : Y ⟶ T} (G : IsPullback q p' p b) :
    IsIso ((Scheme.Modules.pushforwardBaseChange G.toCommSq).app (L).obj) := by
  let _ : H.left.Over (Spec (.of k)) := ⟨H.hom⟩
  refine (L).isIso_pushforwardBaseChange_app_of_two_mul_genus_sub_two_lt_eulerDegree_of_isPullback
    (f := p) (isPullback_universalDegreeDivisorCurve (C := C) (H := H)) (fun s ↦ ?_) G
  rw [eulerDegree_fiber_universalDegreeDivisorLineBundle eH s]
  exact hd

local notation "E" => ObjectProperty.FullSubcategory.obj (universalDegreeDivisorSections eH hd)
local notation "e" => eqToIso (universalDegreeDivisorSections_obj_obj eH hd)
local notation "Eᵛ" => ObjectProperty.FullSubcategory.obj (dual E)
local notation "P₀" => projectiveBundle H.left Eᵛ
local notation "π" => projectiveBundle.projection H.left Eᵛ
local notation "q" => pullback.snd p π

private theorem isIntegral_fiber_highDegreeLinearSystem (s : P₀) : IsIntegral ((q).fiber s) := by
  have : GeometricallyIntegral p := MorphismProperty.of_isPullback
    (isPullback_universalDegreeDivisorCurve (C := C) (H := H)) inferInstance
  have : GeometricallyIntegral q := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback p π) inferInstance
  infer_instance

private theorem highDegreeLinearSystem_sectionMap_ne_zero (s : P₀) :
    completeLinearSystemSectionMap E p L e (CommSq.mk ((q).fiber_fac s)) ≠ 0 := by
  let b := IsPullback.of_hasPullback p π
  have v : IsPullback ((q).fiberι s) ((q).fiberToSpecResidueField s) q
      (Scheme.fromSpecResidueField _ s) := .of_hasPullback _ _
  have : IsIso ((pushforwardBaseChange (v.toCommSq.horiz_comp b.toCommSq)).app (L).obj) :=
    isIso_pushforwardBaseChange_universalDegreeDivisorLineBundle eH hd (v.paste_horiz b)
  have := mono_completeLinearSystemSectionMap E p L e v.toCommSq
  exact fun h ↦ Scheme.Modules.not_isZero_of_isInvertible _ (IsZero.of_mono_eq_zero _ h)

private def highDegreeLinearSystemDivisor :
    (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.obj (op (Over.mk π)) := by
  have : IsProper p := MorphismProperty.of_isPullback
    (isPullback_universalDegreeDivisorCurve (C := C) (H := H)) inferInstance
  have : SmoothOfRelativeDimension 1 p := MorphismProperty.of_isPullback
    (isPullback_universalDegreeDivisorCurve (C := C) (H := H)) inferInstance
  exact relativeEffectiveCartierDegreeOfCompleteLinearSystem E p L e d
    (isIntegral_fiber_highDegreeLinearSystem eH hd)
    (highDegreeLinearSystem_sectionMap_ne_zero eH hd)
    (fun s ↦ eulerDegree_fiber_universalDegreeDivisorLineBundle eH (π s))

private theorem highDegreeLinearSystemDivisor_ideal :
    (highDegreeLinearSystemDivisor eH hd).val.val =
      (completeLinearSystemZeroIdealSheaf E p L e).comap (pullbackSymmetry π p).hom := by
  unfold highDegreeLinearSystemDivisor
  apply relativeEffectiveCartierDegreeOfCompleteLinearSystem_val

/-- The complete linear system of the universal divisor, viewed over the original field. -/
abbrev highDegreeAbelRelation : Over (Spec (.of k)) :=
  (Over.map H.hom).obj (Over.mk π)

/-- The first divisor is the universal divisor at the base of the selected line. -/
def highDegreeAbelRelationFst : highDegreeAbelRelation eH hd ⟶ H :=
  Over.homMk π (by rfl)

/-- The first Abel relation projection is the structural map of the projective bundle. -/
@[simp]
theorem highDegreeAbelRelationFst_left : (highDegreeAbelRelationFst eH hd).left = π := (rfl)

/-- The second divisor is cut out by the tautological section of the same line bundle. -/
def highDegreeAbelRelationSnd : highDegreeAbelRelation eH hd ⟶ H :=
  eH.homEquiv.symm ((divisorBaseChangeIso fC H.hom d).hom.app (op (Over.mk π))
    (highDegreeLinearSystemDivisor eH hd))

private theorem homEquiv_comp_highDegreeAbelRelationSnd {T : Over H.left}
    (v : T ⟶ Over.mk π) :
    eH.homEquiv ((Over.map H.hom).map v ≫ highDegreeAbelRelationSnd eH hd) =
      (divisorBaseChangeIso fC H.hom d).hom.app (op T)
        ((relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.map v.op
          (highDegreeLinearSystemDivisor eH hd)) := by
  let D := (divisorBaseChangeIso fC H.hom d).hom.app (op (Over.mk π))
    (highDegreeLinearSystemDivisor eH hd)
  let u : (Over.map H.hom).obj (Over.mk π) ⟶ H := eH.homEquiv.symm D
  -- Use naturality on the morphism between the test schemes over the original field.
  change eH.homEquiv ((Over.map H.hom).map v ≫ u) = _
  refine (eH.homEquiv_comp ((Over.map H.hom).map v) u).trans ?_
  -- The two represented points pull back the same Cartier divisor.
  change (relativeEffectiveCartierDegreeSubfunctor fC d).toFunctor.map
    ((Over.map H.hom).map v).op (eH.homEquiv (eH.homEquiv.symm D)) = _
  rw [Equiv.apply_symm_apply]
  exact (NatTrans.naturality_apply (divisorBaseChangeIso fC H.hom d).hom v.op _).symm

private theorem highDegreeLinearSystemDivisor_map_ideal {T : Over H.left}
    (v : T ⟶ Over.mk π) :
    ((relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.map v.op
      (highDegreeLinearSystemDivisor eH hd)).val.val =
      (completeLinearSystemZeroIdealSheaf E p L e).comap
        (completeLinearSystemFamilyMap E p T.hom v.left (Over.w v)) := by
  -- The subfunctor acts by comap along the test family's base change map.
  change (highDegreeLinearSystemDivisor eH hd).val.val.comap (baseChangeMap p v) = _
  rw [highDegreeLinearSystemDivisor_ideal, ← Scheme.IdealSheafData.comap_comp,
    completeLinearSystemFamilyMap_eq_baseChangeMap]
  have hv : Over.homMk v.left (Over.w v) = v := Over.OverMorphism.ext rfl
  rw [hv]

private def highDegreeAbelFirstPoint (T : Over H.left) : (Over.map H.hom).obj T ⟶ H :=
  Over.homMk T.hom (by rfl)

omit [IsLocallyNoetherian H.left] [IsProper fC] [SmoothOfRelativeDimension 1 fC]
  [GeometricallyConnected fC] in
private theorem highDegreeAbelFirstPoint_familyMap (T : Over H.left) :
    (pullbackRightPullbackFstIso H.hom fC T.hom).hom ≫
      baseChangeMap fC (highDegreeAbelFirstPoint T) = pullback.snd T.hom p := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeMap_fst]
    -- Reassociate the two pullbacks before applying their projection equations.
    change (pullbackRightPullbackFstIso H.hom fC T.hom).hom ≫
      pullback.fst (T.hom ≫ H.hom) fC ≫ T.hom = pullback.snd T.hom p ≫ p
    rw [pullbackRightPullbackFstIso_hom_fst_assoc, pullback.condition]
  · rw [Category.assoc, baseChangeMap_snd]
    exact pullbackRightPullbackFstIso_hom_snd H.hom fC T.hom

omit [IsLocallyNoetherian H.left] [GeometricallyConnected fC] in
private theorem highDegreeAbelFirstPoint_divisorBundleClass (T : Over H.left) :
    divisorBundleClass p
        ((divisorBaseChangeIso fC H.hom d).inv.app (op T)
          (eH.homEquiv (highDegreeAbelFirstPoint T))).val =
      LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.snd T.hom p)).obj L) := by
  let x := highDegreeAbelFirstPoint T
  let D := (divisorBaseChangeIso fC H.hom d).inv.app (op T) (eH.homEquiv x)
  let I := eH.universalIdeal (relativeEffectiveCartierDegreeIdealInclusion fC d)
  have hi : D.val.val = I.comap (pullback.snd T.hom p) := by
    -- Apply the forward comap law to the inverse image and cancel the symmetry.
    let transport := (divisorBaseChangeIso fC H.hom d).app (op T)
    have h := divisorBaseChangeIso_hom_app_val fC H.hom d T (transport.inv (eH.homEquiv x))
    have he : transport.hom (transport.inv (eH.homEquiv x)) = eH.homEquiv x := by
      rw [← ConcreteCategory.comp_apply, transport.inv_hom_id, ConcreteCategory.id_apply]
    rw [show (divisorBaseChangeIso fC H.hom d).hom.app (op T) = transport.hom from rfl, he] at h
    have hinv : D.val.val = (eH.homEquiv x).val.val.comap
        (pullbackRightPullbackFstIso H.hom fC T.hom).hom := by
      rw [h, ← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
      rfl
    refine hinv.trans ?_
    rw [← eH.universalIdeal_comap_relativeEffectiveCartierDegreeIdealInclusion x,
      ← Scheme.IdealSheafData.comap_comp, highDegreeAbelFirstPoint_familyMap]
  have hD :=
    ((mem_relativeEffectiveCartierSubfunctor_obj_iff p).mp D.val.property).isEffectiveCartier
  have hI := eH.isRelativeEffectiveCartier_universalIdeal.isEffectiveCartier
  have hclass := hI.pullback_mk_toInvertibleSheaf (hi ▸ hD)
  rw [divisorBundleClass_def, ← LineBundleClass.pullback_mk, universalDegreeDivisorLineBundle,
    ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, hclass]
  exact congrArg Inv.inv (LineBundleClass.mk_toInvertibleSheaf_congr hD _ hi)

omit [IsLocallyNoetherian H.left] in
private theorem isIso_app_divisorCurve_pullback {T : Scheme.{u}} (b : T ⟶ H.left)
    (U : T.Opens) : IsIso ((pullback.fst b p).app U) := by
  have := SmoothOfRelativeDimension.smooth 1 fC
  have : IsIso (fC).appTop := (ConcreteCategory.isIso_iff_bijective _).mpr
    (C.appTop_bijective_of_geometricallyReduced_of_geometricallyConnected k)
  exact isIso_app_of_isPullback_of_isIso_appTop
    ((IsPullback.of_hasPullback b p).flip.paste_horiz
      (isPullback_universalDegreeDivisorCurve (C := C) (H := H))) U

/-- The second projection classifies the zero ideal of the selected tautological section. -/
theorem highDegreeLinearSystemFamilyMap_ideal_eq_iff {T : Over H.left}
    (y : (Over.map H.hom).obj T ⟶ H) (v : T ⟶ Over.mk π) :
    (completeLinearSystemZeroIdealSheaf E p L e).comap
        (completeLinearSystemFamilyMap E p T.hom v.left (Over.w v)) =
      ((divisorBaseChangeIso fC H.hom d).inv.app (op T) (eH.homEquiv y)).val.val ↔
        (Over.map H.hom).map v ≫ highDegreeAbelRelationSnd eH hd = y := by
  rw [← highDegreeLinearSystemDivisor_map_ideal eH hd v]
  let D := (divisorBaseChangeIso fC H.hom d).inv.app (op T) (eH.homEquiv y)
  refine ⟨fun h ↦ eH.homEquiv.injective ?_, fun h ↦ ?_⟩
  · have hD : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.map v.op
        (highDegreeLinearSystemDivisor eH hd) = D := Subtype.ext (Subtype.ext h)
    rw [homEquiv_comp_highDegreeAbelRelationSnd, hD, Iso.inv_hom_id_app_apply]
  · have hD : (relativeEffectiveCartierDegreeSubfunctor p d).toFunctor.map v.op
        (highDegreeLinearSystemDivisor eH hd) = D :=
      ((divisorBaseChangeIso fC H.hom d).app (op T)).toEquiv.injective <| by
        exact (homEquiv_comp_highDegreeAbelRelationSnd eH hd v).symm.trans
          ((congrArg eH.homEquiv h).trans
            ((divisorBaseChangeIso fC H.hom d).inv_hom_id_app_apply (op T) _).symm)
    exact congrArg (fun A ↦ A.val.val) hD

private theorem representedAbelMapOfDegree_eq_iff_existsUnique_over {T : Over H.left}
    (y : (Over.map H.hom).obj T ⟶ H) :
    (representedAbelMapOfDegree fC eH).app (op ((Over.map H.hom).obj T)) (ULift.up y) =
      (representedAbelMapOfDegree fC eH).app (op ((Over.map H.hom).obj T))
        (ULift.up (highDegreeAbelFirstPoint T)) ↔
      ∃! v : T ⟶ Over.mk π, (Over.map H.hom).map v ≫ highDegreeAbelRelationSnd eH hd = y := by
  let D := (divisorBaseChangeIso fC H.hom d).inv.app (op T) (eH.homEquiv y)
  let D₁ := (divisorBaseChangeIso fC H.hom d).inv.app (op T)
    (eH.homEquiv (highDegreeAbelFirstPoint T))
  let F := relativePicardFppfSheafTypeBaseChangeIso fC H.hom
  have hinj : Function.Injective (F.hom.app (op T)) := (F.app (op T)).toEquiv.injective
  have h₀ (v : (Over.map H.hom).obj T ⟶ H) :
      F.hom.app (op T) ((relativePicardToFppfSheafOfMul p).app (op T) ((abelMap p).app (op T)
        (ULift.up ((divisorBaseChangeIso fC H.hom d).inv.app (op T) (eH.homEquiv v)).val))) =
          (representedAbelMapOfDegree fC eH).app (op ((Over.map H.hom).obj T)) (ULift.up v) := by
    rw [relativePicardFppfSheafTypeBaseChangeIso_hom_app,
      relativePicardFppfSheafBaseChangeIso_hom_app_abelMap_of_degreeDivisor,
      Iso.inv_hom_id_app_apply, representedAbelMapOfDegree_app_apply]
  have h₁ : (abelMap p).app (op T) (ULift.up D₁.val) = QuotientGroup.mk
      (LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.snd T.hom p)).obj L)) := by
    rw [abelMap_app_apply, highDegreeAbelFirstPoint_divisorBundleClass]
  have hEq : (representedAbelMapOfDegree fC eH).app (op ((Over.map H.hom).obj T)) (ULift.up y) =
      (representedAbelMapOfDegree fC eH).app (op ((Over.map H.hom).obj T))
        (ULift.up (highDegreeAbelFirstPoint T)) ↔
      (relativePicardToFppfSheafOfMul p).app (op T) ((abelMap p).app (op T) (ULift.up D.val)) =
      (relativePicardToFppfSheafOfMul p).app (op T) (QuotientGroup.mk
        (LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.snd T.hom p)).obj L))) := by
    rw [← h₁, ← h₀ y, ← h₀ (highDegreeAbelFirstPoint T)]
    exact hinj.eq_iff
  have hΓ {Y : Scheme.{u}} (b : Y ⟶ T.left) :
      Function.Bijective (pullback.fst (b ≫ T.hom) p).appTop := by
    have : IsIso ((pullback.fst (b ≫ T.hom) p).appTop) :=
      isIso_app_divisorCurve_pullback (C := C) (b ≫ T.hom) ⊤
    exact ConcreteCategory.bijective_of_isIso _
  have hbc : IsIso ((pushforwardBaseChange (IsPullback.of_hasPullback T.hom p).flip.toCommSq).app
      (L).obj) := isIso_pushforwardBaseChange_universalDegreeDivisorLineBundle eH hd
        (IsPullback.of_hasPullback T.hom p).flip
  have hfib := abelMap_app_eq_iff_existsUnique_comap_completeLinearSystemZeroIdealSheaf_eq
    E p L e T hΓ D.val
  rw [hEq, hfib]
  let equiv : (T ⟶ Over.mk π) ≃ {g : T.left ⟶ P₀ // g ≫ π = T.hom} :=
    { toFun := fun v ↦ ⟨v.left, Over.w v⟩
      invFun := fun v ↦ Over.homMk v.val v.property
      left_inv := fun _ ↦ Over.OverMorphism.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  exact (equiv.existsUnique_congr fun v ↦
    (highDegreeLinearSystemFamilyMap_ideal_eq_iff eH hd y v).symm).symm

omit [IsLocallyNoetherian H.left] [GeometricallyConnected fC] in
private theorem representedAbelMapOfDegree_app_eq_iff_of_iso {T T' : Over (Spec (.of k))}
    (j : T' ≅ T) (x y : T ⟶ H) :
    (representedAbelMapOfDegree fC eH).app (op T) (ULift.up x) =
      (representedAbelMapOfDegree fC eH).app (op T) (ULift.up y) ↔
    (representedAbelMapOfDegree fC eH).app (op T') (ULift.up (j.hom ≫ y)) =
      (representedAbelMapOfDegree fC eH).app (op T') (ULift.up (j.hom ≫ x)) := by
  let A := representedAbelMapOfDegree fC eH
  let F := (relativePicardFppfSheaf fC).obj ⋙ forget AddCommGrpCat
  have h (v : T ⟶ H) : F.map j.hom.op (A.app (op T) (ULift.up v)) =
      A.app (op T') (ULift.up (j.hom ≫ v)) :=
    (congrArg (fun a ↦ a (ULift.up v)) (A.naturality j.hom.op)).symm
  rw [← h x, ← h y]
  exact eq_comm.trans (F.mapIso (asIso j.hom.op)).toEquiv.injective.eq_iff.symm

/-- On any test scheme, a pair of degree divisors has a unique lift to the linear system of
the universal divisor exactly when their Abel classes agree. -/
theorem representedAbelMapOfDegree_app_eq_iff_existsUnique_highDegreeAbelRelation
    {T : Over (Spec (.of k))} (x y : T ⟶ H) :
    (representedAbelMapOfDegree fC eH).app (op T) (ULift.up x) =
      (representedAbelMapOfDegree fC eH).app (op T) (ULift.up y) ↔
      ∃! v : T ⟶ highDegreeAbelRelation eH hd,
        v ≫ highDegreeAbelRelationFst eH hd = x ∧ v ≫ highDegreeAbelRelationSnd eH hd = y := by
  let T' := Over.mk x.left
  let j : (Over.map H.hom).obj T' ≅ T := Over.isoMk (Iso.refl _) (by
    -- The forgotten structural map is the composite through the first divisor.
    change 𝟙 T.left ≫ T.hom = x.left ≫ H.hom
    exact (Category.id_comp T.hom).trans (Over.w x).symm)
  let y' := j.hom ≫ y
  have hj : j.hom ≫ x = highDegreeAbelFirstPoint T' := by
    apply Over.OverMorphism.ext
    exact Category.id_comp x.left
  have hc := representedAbelMapOfDegree_eq_iff_existsUnique_over eH hd y'
  rw [representedAbelMapOfDegree_app_eq_iff_of_iso eH j x y, hj, hc]
  let lhsToRhs (v : T' ⟶ Over.mk π) : T ⟶ highDegreeAbelRelation eH hd :=
    j.inv ≫ (Over.map H.hom).map v
  let rhsToLhs (v : T ⟶ highDegreeAbelRelation eH hd)
      (hv : v ≫ highDegreeAbelRelationFst eH hd = x) : T' ⟶ Over.mk π :=
    Over.homMk v.left (congrArg Over.Hom.left hv)
  have hlhs (v : T' ⟶ Over.mk π) : (Over.map H.hom).map v ≫ highDegreeAbelRelationFst eH hd =
      highDegreeAbelFirstPoint T' := Over.OverMorphism.ext (Over.w v)
  have hrhs (v : T ⟶ highDegreeAbelRelation eH hd) (hv : v ≫ highDegreeAbelRelationFst eH hd = x) :
      (Over.map H.hom).map (rhsToLhs v hv) = j.hom ≫ v :=
    Over.OverMorphism.ext (Category.id_comp v.left).symm
  have hfirst (v : T' ⟶ Over.mk π) : lhsToRhs v ≫ highDegreeAbelRelationFst eH hd = x := by
    simp only [lhsToRhs, Category.assoc, hlhs, ← hj, j.inv_hom_id_assoc]
  have hsecond (v : T' ⟶ Over.mk π)
      (hv : (Over.map H.hom).map v ≫ highDegreeAbelRelationSnd eH hd = y') :
      lhsToRhs v ≫ highDegreeAbelRelationSnd eH hd = y := by
    simp only [lhsToRhs, Category.assoc, hv, y', j.inv_hom_id_assoc]
  have htransport (v : T ⟶ highDegreeAbelRelation eH hd)
      (h₁ : v ≫ highDegreeAbelRelationFst eH hd = x)
      (h₂ : v ≫ highDegreeAbelRelationSnd eH hd = y) :
      (Over.map H.hom).map (rhsToLhs v h₁) ≫ highDegreeAbelRelationSnd eH hd = y' := by
    rw [hrhs v h₁, Category.assoc, h₂]
  let equiv : (T' ⟶ Over.mk π) ≃
      {v : T ⟶ highDegreeAbelRelation eH hd // v ≫ highDegreeAbelRelationFst eH hd = x} :=
    { toFun := fun v ↦ ⟨lhsToRhs v, hfirst v⟩
      invFun := fun v ↦ rhsToLhs v.val v.property
      left_inv := fun v ↦ Over.OverMorphism.ext (Category.id_comp v.left)
      right_inv := fun v ↦ Subtype.ext <|
        (congrArg (j.inv ≫ ·) (hrhs v.val v.property)).trans (j.inv_hom_id_assoc _) }
  have hequiv : (∃! v : T' ⟶ Over.mk π,
      (Over.map H.hom).map v ≫ highDegreeAbelRelationSnd eH hd = y') ↔
      ∃! v : {v : T ⟶ highDegreeAbelRelation eH hd // v ≫ highDegreeAbelRelationFst eH hd = x},
        v.val ≫ highDegreeAbelRelationSnd eH hd = y := by
    refine equiv.existsUnique_congr fun v ↦ ⟨hsecond v, ?_⟩
    intro hv
    have ht := htransport (lhsToRhs v) (hfirst v) hv
    rwa [show rhsToLhs (lhsToRhs v) (hfirst v) = v from equiv.left_inv v] at ht
  rw [hequiv]
  constructor
  · rintro ⟨v, hv, hu⟩
    exact ⟨v.val, ⟨v.property, hv⟩, fun w hw ↦ congrArg Subtype.val (hu ⟨w, hw.1⟩ hw.2)⟩
  · rintro ⟨v, hv, hu⟩
    exact ⟨⟨v, hv.1⟩, hv.2, fun w hw ↦ Subtype.ext (hu w.val ⟨w.property, hw⟩)⟩

private theorem representedAbelMapOfDegree_app_fst_eq_snd :
    (representedAbelMapOfDegree fC eH).app (op (highDegreeAbelRelation eH hd))
        (ULift.up (highDegreeAbelRelationFst eH hd)) =
      (representedAbelMapOfDegree fC eH).app (op (highDegreeAbelRelation eH hd))
        (ULift.up (highDegreeAbelRelationSnd eH hd)) := by
  let T := Over.mk π
  let D := highDegreeLinearSystemDivisor eH hd
  let D₁ := (divisorBaseChangeIso fC H.hom d).inv.app (op T)
    (eH.homEquiv (highDegreeAbelFirstPoint T))
  have hsnd : eH.homEquiv (highDegreeAbelRelationSnd eH hd) =
      (divisorBaseChangeIso fC H.hom d).hom.app (op T) D := Equiv.apply_symm_apply _ _
  have hfst : highDegreeAbelRelationFst eH hd = highDegreeAbelFirstPoint T := rfl
  have h₁ : (abelMap p).app (op T) (ULift.up D₁.val) = QuotientGroup.mk
      (LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.snd T.hom p)).obj L)) := by
    rw [abelMap_app_apply, highDegreeAbelFirstPoint_divisorBundleClass]
  have h₂ : (abelMap p).app (op T) (ULift.up D.val) = QuotientGroup.mk
      (LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.snd T.hom p)).obj L)) := by
    have : IsProper p := MorphismProperty.of_isPullback
      (isPullback_universalDegreeDivisorCurve (C := C) (H := H)) inferInstance
    have : SmoothOfRelativeDimension 1 p := MorphismProperty.of_isPullback
      (isPullback_universalDegreeDivisorCurve (C := C) (H := H)) inferInstance
    unfold D highDegreeLinearSystemDivisor
    exact abelMap_app_relativeEffectiveCartierDegreeOfCompleteLinearSystem E p L e d
      (isIntegral_fiber_highDegreeLinearSystem eH hd)
      (highDegreeLinearSystem_sectionMap_ne_zero eH hd)
      (fun s ↦ eulerDegree_fiber_universalDegreeDivisorLineBundle eH (π s))
  have h := congrArg (fun c ↦ (relativePicardFppfSheafBaseChangeIso fC H.hom).hom.hom.app (op T)
    ((relativePicardToFppfSheafOfMul p).app (op T) c)) (h₁.trans h₂.symm)
  -- Expose both Abel classes as sheafified classes over the intermediate base.
  change (relativePicardFppfSheafBaseChangeIso fC H.hom).hom.hom.app (op T)
      ((relativePicardToFppfSheafOfMul p).app (op T) ((abelMap p).app (op T) (ULift.up D₁.val))) =
    (relativePicardFppfSheafBaseChangeIso fC H.hom).hom.hom.app (op T)
      ((relativePicardToFppfSheafOfMul p).app (op T) ((abelMap p).app (op T) (ULift.up D.val))) at h
  rw [relativePicardFppfSheafBaseChangeIso_hom_app_abelMap_of_degreeDivisor,
    relativePicardFppfSheafBaseChangeIso_hom_app_abelMap_of_degreeDivisor,
    Iso.inv_hom_id_app_apply] at h
  rw [representedAbelMapOfDegree_app_apply, representedAbelMapOfDegree_app_apply, hfst, hsnd]
  exact h

local notation "R" => highDegreeAbelRelation eH hd
local notation "r₁" => highDegreeAbelRelationFst eH hd
local notation "r₂" => highDegreeAbelRelationSnd eH hd

/-- The two divisors classified by a point of the relation have equal Abel classes. -/
theorem representedAbelMapOfDegree_app_comp_eq {T : Over (Spec (.of k))} (v : T ⟶ R) :
    (representedAbelMapOfDegree fC eH).app (op T) (ULift.up (v ≫ r₁)) =
      (representedAbelMapOfDegree fC eH).app (op T) (ULift.up (v ≫ r₂)) := by
  let A := representedAbelMapOfDegree fC eH
  have h (r : R ⟶ H) : A.app (op T) (ULift.up (v ≫ r)) =
      ((relativePicardFppfSheaf fC).obj ⋙ forget AddCommGrpCat).map v.op
        (A.app (op R) (ULift.up r)) :=
    congrArg (fun a ↦ a (ULift.up r)) (A.naturality v.op)
  exact (h r₁).trans <|
    (congrArg (((relativePicardFppfSheaf fC).obj ⋙ forget AddCommGrpCat).map v.op)
      (representedAbelMapOfDegree_app_fst_eq_snd eH hd)).trans
      (h r₂).symm

/-- The two projections of the high degree Abel relation form an internal equivalence relation
over the field. -/
theorem isEquivalenceRelation_highDegreeAbelRelation_over : IsEquivalenceRelation r₁ r₂ := by
  refine TauCeti.CategoryTheory.isEquivalenceRelation_iff.mpr ⟨⟨?_⟩, fun T ↦ ?_⟩
  · intro T v w h₁ h₂
    obtain ⟨_, _, hr⟩ := (representedAbelMapOfDegree_app_eq_iff_existsUnique_highDegreeAbelRelation
      eH hd _ _).mp (representedAbelMapOfDegree_app_comp_eq eH hd v)
    exact (hr v ⟨rfl, rfl⟩).trans (hr w ⟨h₁.symm, h₂.symm⟩).symm
  · have h (x y : T ⟶ H) :=
      representedAbelMapOfDegree_app_eq_iff_existsUnique_highDegreeAbelRelation eH hd x y
    refine ⟨fun x ↦ TauCeti.CategoryTheory.Rel.ofPairHom_iff.mpr ((h x x).mp rfl).exists, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨v, hv₁, hv₂⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.mp hxy
      apply TauCeti.CategoryTheory.Rel.ofPairHom_iff.mpr
      rw [← hv₁, ← hv₂]
      exact ((h _ _).mp (representedAbelMapOfDegree_app_comp_eq eH hd v).symm).exists
    · intro x y z hxy hyz
      obtain ⟨v, hv₁, hv₂⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.mp hxy
      obtain ⟨w, hw₁, hw₂⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.mp hyz
      apply TauCeti.CategoryTheory.Rel.ofPairHom_iff.mpr
      rw [← hv₁, ← hw₂]
      have hv := representedAbelMapOfDegree_app_comp_eq eH hd v
      rw [hv₂, ← hw₁] at hv
      exact ((h _ _).mp (hv.trans (representedAbelMapOfDegree_app_comp_eq eH hd w))).exists

/-- The projections form an internal equivalence relation on the underlying schemes. -/
theorem isEquivalenceRelation_highDegreeAbelRelation :
    IsEquivalenceRelation (r₁).left (r₂).left :=
  Over.isEquivalenceRelation_left (h := isEquivalenceRelation_highDegreeAbelRelation_over eH hd)

/-- The relation maps to the product of the degree divisor scheme with itself over the field. -/
def highDegreeAbelRelationι : (highDegreeAbelRelation eH hd).left ⟶ pullback H.hom H.hom :=
  pullback.lift (highDegreeAbelRelationFst eH hd).left (highDegreeAbelRelationSnd eH hd).left
    ((Over.w (highDegreeAbelRelationFst eH hd)).trans
      (Over.w (highDegreeAbelRelationSnd eH hd)).symm)

/-- The first projection of the inclusion is the structural projection. -/
@[reassoc (attr := simp)]
theorem highDegreeAbelRelationι_fst : highDegreeAbelRelationι eH hd ≫ pullback.fst H.hom H.hom =
    (highDegreeAbelRelationFst eH hd).left := pullback.lift_fst _ _ _

/-- The second projection of the inclusion classifies the evaluated divisor. -/
@[reassoc (attr := simp)]
theorem highDegreeAbelRelationι_snd : highDegreeAbelRelationι eH hd ≫ pullback.snd H.hom H.hom =
    (highDegreeAbelRelationSnd eH hd).left := pullback.lift_snd _ _ _

instance : Mono (highDegreeAbelRelationι eH hd) := by
  constructor
  intro T v w h
  apply (isEquivalenceRelation_highDegreeAbelRelation eH hd).hom_ext
  · simpa only [Category.assoc, highDegreeAbelRelationι_fst] using
      congrArg (· ≫ pullback.fst H.hom H.hom) h
  · simpa only [Category.assoc, highDegreeAbelRelationι_snd] using
      congrArg (· ≫ pullback.snd H.hom H.hom) h

instance : IsProper (highDegreeAbelRelationFst eH hd).left := by
  rw [highDegreeAbelRelationFst_left]
  infer_instance

instance : IsClosedImmersion (highDegreeAbelRelationι eH hd) := by
  have := SmoothOfRelativeDimension.smooth 1 fC
  have : IsSeparated H.hom :=
    isSeparated_of_representableBy_relativeEffectiveCartierDegreeSubfunctor fC d eH
  apply (IsClosedImmersion.iff_isProper_and_mono _).2
  refine ⟨?_, inferInstance⟩
  have : IsProper (highDegreeAbelRelationι eH hd ≫ pullback.fst H.hom H.hom) := by
    rw [highDegreeAbelRelationι_fst]
    infer_instance
  exact IsProper.of_comp _ (pullback.fst H.hom H.hom)

instance : IsProper (highDegreeAbelRelationSnd eH hd).left := by
  let h := isEquivalenceRelation_highDegreeAbelRelation_over eH hd
  let j := (Over.forget _).map h.symm
  have : IsProper j := inferInstance
  exact (congrArg Over.Hom.left h.symmetry₁) ▸ inferInstanceAs (IsProper (j ≫ (r₁).left))

instance : SmoothOfRelativeDimension (d - C.genus k) (highDegreeAbelRelationFst eH hd).left := by
  rw [highDegreeAbelRelationFst_left]
  have hr : C.genus k ≤ d := by omega
  let E' : FiniteLocallyFreeSheaf.FixedRank H.left ((d - C.genus k) + 1) :=
    ⟨dual E, (isConstantRank_iff _ _).mpr fun x ↦ by
      rw [rank_dual_apply, FixedRank.rank_apply]
      omega⟩
  exact projectiveBundle.smoothOfRelativeDimension_projection E'

instance : SmoothOfRelativeDimension (d - C.genus k) (highDegreeAbelRelationSnd eH hd).left := by
  let h := isEquivalenceRelation_highDegreeAbelRelation_over eH hd
  let j := (Over.forget _).map h.symm
  have : IsIso j := inferInstance
  have hj := MorphismProperty.cancel_left_of_respectsIso
    (P := @SmoothOfRelativeDimension (d - C.genus k))
    j (r₁).left
  exact (congrArg Over.Hom.left h.symmetry₁) ▸ hj.mpr inferInstance

/-- For the closed Abel relation, two divisors give the same family of related divisors if and
only if their Abel classes agree. -/
theorem relationFamily_highDegreeAbelRelation_app_eq_iff
    {T : Over (Spec (.of k))} (x y : T ⟶ H) :
    (relationFamily (highDegreeAbelRelationι eH hd).ker).app (op T) x =
      (relationFamily (highDegreeAbelRelationι eH hd).ker).app (op T) y ↔
    (representedAbelMapOfDegree fC eH).app (op T) (ULift.up x) =
      (representedAbelMapOfDegree fC eH).app (op T) (ULift.up y) := by
  have hrel : IsEquivalenceRelation
      (highDegreeAbelRelationι eH hd ≫ pullback.fst H.hom H.hom)
      (highDegreeAbelRelationι eH hd ≫ pullback.snd H.hom H.hom) := by
    simpa only [highDegreeAbelRelationι_fst, highDegreeAbelRelationι_snd] using
      isEquivalenceRelation_highDegreeAbelRelation eH hd
  let x' : T ⟶ Over.mk H.hom := Over.homMk x.left (Over.w x)
  let y' : T ⟶ Over.mk H.hom := Over.homMk y.left (Over.w y)
  -- Use the canonical object over the field for the existing relation-family formula.
  change (relationFamily (highDegreeAbelRelationι eH hd).ker).app (op T) x' =
    (relationFamily (highDegreeAbelRelationι eH hd).ker).app (op T) y' ↔ _
  rw [relationFamily_app_eq_iff hrel x' y', highDegreeAbelRelationι_fst,
    highDegreeAbelRelationι_snd]
  constructor
  · rintro ⟨v, hv₁, hv₂⟩
    have hv : v ≫ (R).hom = T.hom := by
      rw [← Over.w r₁, ← Category.assoc, hv₁]
      exact Over.w x'
    let a : T ⟶ R := Over.homMk v hv
    have h₁ : a ≫ r₁ = x := Over.OverMorphism.ext hv₁
    have h₂ : a ≫ r₂ = y := Over.OverMorphism.ext hv₂
    rw [← h₁, ← h₂]
    exact representedAbelMapOfDegree_app_comp_eq eH hd a
  · intro h
    obtain ⟨v, ⟨hv₁, hv₂⟩, _⟩ :=
      (representedAbelMapOfDegree_app_eq_iff_existsUnique_highDegreeAbelRelation eH hd x y).mp h
    exact ⟨v.left, congrArg Over.Hom.left hv₁, congrArg Over.Hom.left hv₂⟩

end CategoryTheory.Functor.RepresentableBy
