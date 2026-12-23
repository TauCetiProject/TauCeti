/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Quotient

/-!
# The translation relation of a closed subgroup

For a closed subscheme `C` of an elliptic curve `E`, translation `E ×ₛ C ⟶ E`, `(x, c) ↦ x + c`, is
`TauCeti.translationAlong` for the inclusion of `C`, as a morphism over the base. With the first
projection it is an equivalence relation when `C` is a subgroup scheme
(`isEquivalenceRelation_subschemeTranslation`), and when `[N]` kills `C` both arrows lie over
multiplication by `N` (`subschemeTranslation_mulBy`). A cyclic subgroup of order `N` is both.

A morphism over the base whose kernel pair, as schemes, is the translation relation has the
translation along the inclusion of `C` as kernel pair in schemes over the base
(`isKernelPair_translationAlong_of_isKernelPair_left`), and `C` is its fibre over the image of the
origin (`isPullback_subschemeι_quotient_zero`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (I : E.carrier.IdealSheafData)

/-- The translation map `E ×ₛ C ⟶ E` sends `(x,c)` to `x+c`, where `C` is the closed
subscheme cut out by `I`. -/
noncomputable def subschemeTranslation :
    pullback E.structureMap (I.subschemeι ≫ E.structureMap) ⟶ E.carrier :=
  (translationAlong (Over.homMk I.subschemeι :
    Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)).left

/-- The translation map is translation along the inclusion of the closed subscheme, as a morphism
over the base. -/
theorem subschemeTranslation_def :
    E.subschemeTranslation I = (translationAlong (Over.homMk I.subschemeι :
      Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)).left :=
  (rfl)

/-- Translation is addition after including the second factor into the elliptic curve. -/
theorem subschemeTranslation_eq :
    E.subschemeTranslation I = pullback.lift
      (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap))
      (pullback.snd E.structureMap (I.subschemeι ≫ E.structureMap) ≫ I.subschemeι)
      (by simp [pullback.condition]) ≫ E.addition := by
  rw [subschemeTranslation_def, translationAlong_def, hom_mul_left]
  -- the projections of a product over `S` are the projections of the fibre product
  simp only [Over.fst_left, Over.snd_left, Over.comp_left, Over.homMk_left, Over.mk_hom]

/-- The translation morphism and the first projection have the same map to the base. -/
@[reassoc (attr := simp)]
theorem subschemeTranslation_structureMap :
    E.subschemeTranslation I ≫ E.structureMap =
      pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap) ≫ E.structureMap :=
  Over.w (translationAlong (Over.homMk I.subschemeι :
    Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))

variable {E I} {N : ℕ}

/-- As a morphism over the base, the inclusion of a closed subscheme is killed by multiplication by
`n` exactly when multiplication by `n` sends the closed subscheme to the origin. -/
theorem homMk_subschemeι_comp_mulBy_eq_one_iff {n : ℤ} :
    (Over.homMk I.subschemeι :
      Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap) ≫ E.mulBy n = 1 ↔
      I.subschemeι ≫ (E.mulBy n).left = I.subschemeι ≫ E.structureMap ≫ E.zero := by
  simp only [Over.OverMorphism.ext_iff, Over.comp_left, Over.homMk_left, hom_one_left, Over.mk_hom,
    Category.assoc]

/-- Projection and translation along a closed subgroup scheme form an equivalence relation on the
elliptic curve as a scheme. -/
theorem isEquivalenceRelation_subschemeTranslation
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)) :
    IsEquivalenceRelation (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap))
      (E.subschemeTranslation I) := by
  obtain ⟨grp, hi⟩ := hI
  let := grp
  let := hi
  exact Over.isEquivalenceRelation_left (h := isEquivalenceRelation_translationAlong
    (Over.homMk I.subschemeι rfl :
      Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))

/-- Multiplication by `N` is constant along translations by a closed subscheme that `[N]` kills.
So the translation relation lies over the target of `[N]`, a finite morphism when `N > 0`. -/
@[reassoc]
theorem subschemeTranslation_mulBy
    (hN : I.subschemeι ≫ (E.mulBy N).left = I.subschemeι ≫ E.structureMap ≫ E.zero) :
    E.subschemeTranslation I ≫ (E.mulBy N).left =
      pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap) ≫ (E.mulBy N).left := by
  simpa only [subschemeTranslation_def, Over.comp_left, Over.fst_left, Over.mk_hom] using
    congrArg Over.Hom.left (translationAlong_comp_of_comp_eq_one _ (E.mulBy N)
      (homMk_subschemeι_comp_mulBy_eq_one_iff.mpr hN))

section KernelPair

variable {Q : Over S} (p : Over.mk E.structureMap ⟶ Q)
  (hp : IsKernelPair p.left (pullback.fst _ (I.subschemeι ≫ E.structureMap))
    (E.subschemeTranslation I))

include hp in
/-- If the kernel pair of the underlying morphism of schemes of `p` is the translation relation,
then in schemes over the base the kernel pair of `p` is translation along the closed subscheme. -/
theorem isKernelPair_translationAlong_of_isKernelPair_left :
    IsKernelPair p (fst _ _) (translationAlong (Over.homMk I.subschemeι :
      Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)) := by
  apply IsPullback.of_map_of_faithful (Over.forget S)
  simpa only [Over.forget_map, Over.fst_left, Over.mk_hom, subschemeTranslation_def] using hp

include hp in
/-- The fibre of a translation quotient over the image of the zero section is the given
closed subscheme of the elliptic curve. -/
theorem isPullback_subschemeι_quotient_zero :
    IsPullback I.subschemeι (I.subschemeι ≫ E.structureMap) p.left (E.zero ≫ p.left) := by
  simpa only [Over.forget_map, Over.homMk_left, Over.toUnit_left, Over.mk_hom, Over.comp_left,
    one_left] using (isPullback_one_of_isKernelPair_translation _ p
      (isKernelPair_translationAlong_of_isKernelPair_left p hp)).map (Over.forget S)

end KernelPair

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
