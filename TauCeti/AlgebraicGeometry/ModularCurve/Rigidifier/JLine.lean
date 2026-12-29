/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.JLine
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralOverJ
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.BaseChange
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Level.Four
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Integral.Affine
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility

/-!
# The rigidifiers `Y(3)` and `Y₁(4)` are finite over the `j`-line

The naive moduli problem `[Γ(3)]` is represented over `ℤ[1/3]` by the level-three normal form
`Y² + 3μXY + (μ³ - 1)Y = X³`, and the naive moduli problem `[Γ₁(4)]` is represented by the Tate
normal form `Y² + XY + bY = X³ + bX²`. The parameters `μ` and `b` are integral over the
`j`-invariant when `3`, respectively `2`, is invertible
(`WeierstrassCurve.UniversalLevelThree.isIntegral_of_isIntegral_j` and
`WeierstrassCurve.UniversalGammaOneFour.isIntegral_of_isIntegral_j`). Over a ring `R`, the universal
curves are the base changes of these, so their bases are integral over the affine line `Spec R[X]`
on which `X` is the `j`-invariant. They are smooth over `R`, hence finite over that line.

Since `3` and `2` generate the unit ideal of `ℤ`, every base is covered by two opens each of which
has a rigidifier finite over the `j`-line.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.isIntegralHom_toJLine_universalLevelThree` and
  `TauCeti.AlgebraicGeometry.EllObj.isIntegralHom_toJLine_yOne_four`: `Y(3)` and `Y₁(4)` are
  integral over the `j`-line.
* `TauCeti.AlgebraicGeometry.EllObj.isFinite_toJLine_universalLevelThree` and
  `TauCeti.AlgebraicGeometry.EllObj.isFinite_toJLine_yOne_four`: they are finite over the `j`-line.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.2.10 and 8.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Polynomial

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllObj

/-- A criterion for the `j`-map of an elliptic curve to be integral. Let the base of `V` be the
fibre product `Spec R ×_K Spec T`, and let its `j`-invariant be pulled back from an element `j₀` of
`T`. If `T` is integral over the `j`-line, in the sense that every ring homomorphism from `T` to an
`R[X]`-algebra which carries `j₀` to an integral element has integral image, then the morphism from
the base of `V` to `Spec R[X]` given by the `j`-invariant is integral. -/
theorem isIntegralHom_toJLine_of_isPullback {R T K : Type u} [CommRing R] [CommRing T]
    [CommRing K] (V : EllObj (Spec (.of R))) {q : V.base ⟶ Spec (.of T)}
    {a : Spec (.of R) ⟶ Spec (.of K)} {b : Spec (.of T) ⟶ Spec (.of K)}
    (hV : IsPullback V.structureMap q a b) {j₀ : T} (hj : V.curve.j = q.specHomRingHom j₀)
    (h : ∀ {S : Type u} [CommRing S] [Algebra R[X] S] (φ : T →+* S),
      IsIntegral R[X] (φ j₀) → ∀ t, IsIntegral R[X] (φ t)) :
    IsIntegralHom (V.curve.toJLine V.structureMap) := by
  refine .of_isPullback_of_isIntegralElem hV _ _ (V.curve.toJLine_comp_SpecMap_C _) ?_
  algebraize [(V.curve.toJLine V.structureMap).specHomRingHom]
  refine h _ ?_
  convert isIntegral_algebraMap (R := R[X]) (x := X)
  rw [← hj, RingHom.algebraMap_toAlgebra, Scheme.Hom.specHomRingHom_def, CommRingCat.hom_comp,
    RingHom.comp_apply, EllipticCurveGeom.toJLine_appTop, eval₂_X]

/-- **`Y(3)` is integral over the `j`-line.** If `3` is a unit of `R`, then the morphism to `Spec
R[X]` given by the `j`-invariant of the universal elliptic curve with full level three over `R` is
integral. -/
theorem isIntegralHom_toJLine_universalLevelThree {R : Type u} [CommRing R] (h3 : IsUnit (3 : R)) :
    IsIntegralHom ((universalLevelThree (Spec (.of R))).curve.toJLine
      (universalLevelThree (Spec (.of R))).structureMap) := by
  refine isIntegralHom_toJLine_of_isPullback _ (q := prod.snd)
    (.of_is_product (prodIsProd _ _) specULiftZIsTerminal)
    (j₀ := WeierstrassCurve.UniversalLevelThree.curveULift.j) ?_ fun φ hφ t ↦ ?_
  · rw [EllipticCurveGeom.j_baseChange, WeierstrassCurve.j_toEllipticCurveGeom,
      Scheme.Hom.specHomRingHom_def, CommRingCat.hom_comp, RingHom.comp_apply]
  · -- `ULift.ringEquiv.symm t.down` is `t`, by definition of `ULift.ringEquiv`
    refine WeierstrassCurve.UniversalLevelThree.isIntegral_of_isIntegral_j (A := R[X])
      (by simpa only [map_ofNat] using h3.map (C : R →+* R[X]))
      (φ.comp (ULift.ringEquiv.symm : _ ≃+* ULift _).toRingHom) ?_ t.down
    rw [RingHom.comp_apply, ← WeierstrassCurve.map_j]
    convert hφ using 3
    exact WeierstrassCurve.UniversalLevelThree.curveULift_eq.symm

/-- **`Y₁(4)` is integral over the `j`-line.** If `2` is a unit of `R`, then the morphism to
`Spec R[X]` given by the `j`-invariant of the universal elliptic curve over `Y₁(4)` is integral. -/
theorem isIntegralHom_toJLine_yOne_four {R : Type u} [CommRing R] (h2 : IsUnit (2 : R)) :
    IsIntegralHom ((yOne (Spec (.of R)) 4).curve.toJLine
      (yOne (Spec (.of R)) 4).structureMap) := by
  let q := (yOneBaseIso (Spec (.of R)) 4).hom ≫ prod.snd ≫ UniversalTate.yOneFourIso.hom
  have hq : q ≫ Spec.map (CommRingCat.ofHom
      WeierstrassCurve.UniversalGammaOneFour.toUniversalTate.ulift) =
      (yOneι (Spec (.of R)) 4).base ≫ prod.snd := by
    simp only [q, Category.assoc, UniversalTate.yOneFourIso_hom_SpecMap,
      ← yOneBaseIso_hom_prodMap, prod.map_snd]
  -- the base is the product of `Spec R` and `Spec ℤ[B, (B(1 - 16B))⁻¹]`
  refine isIntegralHom_toJLine_of_isPullback _ (q := q) (a := specULiftZIsTerminal.from _)
    (b := specULiftZIsTerminal.from _)
    ((IsPullback.of_is_product (prodIsProd _ _) specULiftZIsTerminal).of_iso
      (yOneBaseIso _ 4).symm (Iso.refl _) UniversalTate.yOneFourIso (Iso.refl _)
      (by simp) (by simp [q]) (by simp) (specULiftZIsTerminal.hom_ext _ _))
    (j₀ := WeierstrassCurve.UniversalGammaOneFour.toUniversalTate.ulift.{u, u}
      WeierstrassCurve.UniversalTate.curveULift.j) ?_ fun φ hφ t ↦ ?_
  · rw [← EllipticCurveGeom.appTop_j_of_isPullback (yOneι (Spec (.of R)) 4).isPullback
      (yOneι (Spec (.of R)) 4).zero_total, EllipticCurveGeom.j_baseChange,
      WeierstrassCurve.j_toEllipticCurveGeom]
    have h := congrArg Scheme.Hom.specHomRingHom hq
    rw [Scheme.Hom.comp_SpecMap_specHomRingHom, Scheme.Hom.comp_specHomRingHom (yOneι _ 4).base,
      Scheme.Hom.specHomRingHom_def prod.snd] at h
    exact (RingHom.congr_fun h _).symm
  · -- `ULift.ringEquiv.symm t.down` is `t`, by definition of `ULift.ringEquiv`
    refine WeierstrassCurve.UniversalGammaOneFour.isIntegral_of_isIntegral_j (A := R[X])
      (by simpa only [map_ofNat] using h2.map (C : R →+* R[X]))
      (φ.comp (ULift.ringEquiv.symm : _ ≃+* ULift _).toRingHom) ?_ t.down
    have hU : WeierstrassCurve.UniversalTate.curveULift.{u}.map
        WeierstrassCurve.UniversalGammaOneFour.toUniversalTate.ulift =
        WeierstrassCurve.UniversalGammaOneFour.curve.map
          (ULift.ringEquiv.symm : _ ≃+* ULift.{u} _).toRingHom := by
      rw [WeierstrassCurve.UniversalTate.curveULift_eq_tateNormalForm,
        WeierstrassCurve.map_tateNormalForm,
        WeierstrassCurve.UniversalGammaOneFour.toUniversalTate_ulift_a₁,
        WeierstrassCurve.UniversalGammaOneFour.toUniversalTate_ulift_a₃,
        ← WeierstrassCurve.UniversalGammaOneFour.curveULift_a₃,
        WeierstrassCurve.UniversalGammaOneFour.curveULift_eq, WeierstrassCurve.map_a₃,
        WeierstrassCurve.UniversalGammaOneFour.curve_a₃,
        WeierstrassCurve.UniversalGammaOneFour.curve_eq, WeierstrassCurve.map_tateNormalForm,
        map_one]
    rw [← WeierstrassCurve.map_j] at hφ
    rw [RingHom.comp_apply, ← WeierstrassCurve.map_j]
    convert hφ using 3
    exact hU.symm

/-- **`Y(3)` is finite over the `j`-line**, over a ring in which `3` is a unit. -/
theorem isFinite_toJLine_universalLevelThree {R : Type u} [CommRing R] (h3 : IsUnit (3 : R)) :
    IsFinite ((universalLevelThree (Spec (.of R))).curve.toJLine
      (universalLevelThree (Spec (.of R))).structureMap) :=
  have := isIntegralHom_toJLine_universalLevelThree h3
  have := SmoothOfRelativeDimension.smooth 1 (universalLevelThree (Spec (.of R))).structureMap
  EllipticCurveGeom.isFinite_toJLine_of_isIntegralHom _ _

/-- **`Y₁(4)` is finite over the `j`-line**, over a ring in which `2` is a unit. -/
theorem isFinite_toJLine_yOne_four {R : Type u} [CommRing R] (h2 : IsUnit (2 : R)) :
    IsFinite ((yOne (Spec (.of R)) 4).curve.toJLine (yOne (Spec (.of R)) 4).structureMap) := by
  have := isIntegralHom_toJLine_yOne_four h2
  have : Smooth (yOne (Spec (.of R)) 4).structureMap := by
    refine smooth_yOne_structureMap _ 4
      ((Scheme.isInvertibleOn_iff_forall_residueField_ne_zero _ _).mp
        ((Scheme.isInvertibleOn_Spec_iff _ _).mpr ?_)) le_rfl
    convert h2.pow 2 using 1
    norm_num
  exact EllipticCurveGeom.isFinite_toJLine_of_isIntegralHom _ _

end EllObj

end TauCeti.AlgebraicGeometry
