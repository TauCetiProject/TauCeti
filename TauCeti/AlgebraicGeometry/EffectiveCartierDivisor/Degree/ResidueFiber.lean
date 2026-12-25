/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-!
# Degree of a Cartier twist on a residue fibre

Twisting by the ideal line bundle of a finite relative effective Cartier divisor lowers the
Euler degree on a residue fibre by the rank of the divisor there.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))]

/-- The fibre degree of the restriction kernel is the original fibre degree minus the rank of
the finite relative divisor. -/
theorem eulerDegree_residueFiber_tensorProduct_toInvertibleSheaf
    (L : InvertibleSheaf X) (I : X.IdealSheafData)
    (hI : I.IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    [IsFinite (I.subschemeι ≫ X ↘ Spec (.of R))] (p : PrimeSpectrum R) :
    ((L.tensorProduct hI.isEffectiveCartier.toInvertibleSheaf).residueFiber p).eulerDegree
      p.asIdeal.ResidueField = (L.residueFiber p).eulerDegree p.asIdeal.ResidueField -
        (I.subschemeι ≫ X ↘ Spec (.of R)).finrank p := by
  let K := p.asIdeal.ResidueField
  let f := X ↘ Spec (.of R)
  let q := Spec.algebraMap R K
  let j := pullback.fst f q
  let Y := Limits.pullback f q
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd f q⟩
  let y := Y ↘ Spec (.of K)
  have hf := IsPullback.of_hasPullback f q
  have : IsProper y := MorphismProperty.of_isPullback hf inferInstance
  have := hI.flat
  let hJ := (hI.comap q).isEffectiveCartier
  have hq : q (IsLocalRing.closedPoint K) = p := Spec.map_algebraMap_residueField_closedPoint p
  have hrank := I.finrank_comap_of_isPullback f j y q hf (IsLocalRing.closedPoint K)
  rw [hq] at hrank
  have hclass : LineBundleClass.mk (hI.isEffectiveCartier.toInvertibleSheaf.residueFiber p) =
      LineBundleClass.mk hJ.toInvertibleSheaf := by
    rw [residueFiber_def, ← LineBundleClass.pullback_mk]
    exact hI.isEffectiveCartier.pullback_mk_toInvertibleSheaf hJ
  have : IsFinite ((I.comap j).subschemeι ≫ y) :=
    MorphismProperty.of_isPullback (I.isPullback_subschemeMap_comap f hf) inferInstance
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial Y).obj 0
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial Y).obj 1
  have := finite_cohomology_of_isProper K (L.residueFiber p).obj 0
  have := finite_cohomology_of_isProper K (L.residueFiber p).obj 1
  have hdeg := hJ.eulerDegree_mk_mul_mk_toInvertibleSheaf K (I.comap j) (L.residueFiber p)
  rw [hJ.eulerDegree_toInvertibleSheaf K (I.comap j) (IsLocalRing.closedPoint K), hrank] at hdeg
  rw [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_residueFiber_tensorProduct,
    hclass, hdeg, sub_eq_add_neg]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
