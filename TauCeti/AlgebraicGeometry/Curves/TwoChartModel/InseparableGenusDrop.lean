/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.RegularBaseChange
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.InseparableGenusDrop
import Mathlib.RingTheory.Smooth.Field
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.AffineBase
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense

/-!
# A regular curve that is geometrically reduced but not geometrically regular

Let `p` be an odd prime, `k = 𝔽_p(t)` and `F = k(x, y)` the function field of `y ^ 2 = x ^ p - t`
(`TauCeti.GenusDrop.curveField`), and let `X_F` be its regular proper model, glued from the
normalizations of `k[x]` and `k[x⁻¹]` in `F` (`TauCeti.AlgebraicGeometry.twoChartModel`). Its
local rings are regular (`TauCeti.AlgebraicGeometry.twoChartModel.isRegularLocalRing_stalk`).
This file shows:

* `X_F` is geometrically integral over `k`, in particular geometrically reduced. Since
  `p ≠ 2`, `F` is separable over `k(x)`, so `X_F` is smooth at its generic point.
* The base change of `X_F` to `k' = 𝔽_p(t ^ (1 / p))` is not regular: `X_F` is not geometrically
  regular. Over `k'` the genus of `F` drops from `(p - 1) / 2` to `0`
  (`TauCeti.GenusDrop.genus_lt_genus`), while a regular base change would keep it
  (`TauCeti.AlgebraicGeometry.not_isRegular_of_isPullback_of_genus_lt`).

For `p = 3` this is the curve `y ^ 2 = x ^ 3 - t` over `𝔽₃(t)`, of genus one: regular, but not
smooth over `k`
(`TauCeti.AlgebraicGeometry.twoChartModel.exists_place_notMem_smoothLocus_of_genus_lt`),
geometrically reduced, and not regular after adjoining `t ^ (1 / 3)`. Over `k'` the equation
becomes `y ^ 2 = (x - t ^ (1 / 3)) ^ 3`, a cusp. Geometric reducedness is thus strictly weaker than
geometric regularity, even for a regular curve.

## Main results

* `TauCeti.GenusDrop.geometricallyIntegral_twoChartModel`: `X_F` is geometrically integral
  over `k`.
* `TauCeti.GenusDrop.not_isRegular_pullback_twoChartModel`: the base change of `X_F` to
  `𝔽_p(t ^ (1 / p))` is not a regular scheme.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.6.
* [The Stacks Project, Section 33.12, Geometrically regular schemes](https://stacks.math.columbia.edu/tag/038U).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.GenusDrop

variable (p : ℕ) [Fact p.Prime]

/-- **The regular model of `y ^ 2 = x ^ p - t` over `𝔽_p(t)` is geometrically integral**, for an
odd prime `p`. In particular it is geometrically reduced, although it is not smooth over `k`. -/
theorem geometricallyIntegral_twoChartModel (h2 : p ≠ 2) :
    GeometricallyIntegral
      (twoChartModel (isFunctionField_curveField p) (genX'_ne_zero p) ↘
        Spec (.of (constants p))) := by
  set X := twoChartModel (isFunctionField_curveField p) (genX'_ne_zero p)
  have hxt := transcendental_genX' p
  have := twoChartModel.isCurveOver (hF := isFunctionField_curveField p)
    (hx := genX'_ne_zero p) hxt
  have : LocallyOfFinitePresentation (X ↘ Spec (.of (constants p))) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  -- `F` is separable over `k(x)` away from characteristic two, so it is formally smooth over `k`.
  have hsep : Algebra.IsSeparable (RatFunc (constants p)) (curveField p) :=
    (finiteDimensional_and_isSeparable_of_sq_eq
      (CharP.cast_ne_zero_of_ne_of_prime (constants p) Nat.prime_two h2)
      (irreducible_X_pow_sub_C_radicand p).squarefree
      (by rw [Polynomial.natDegree_X_pow_sub_C]; exact (Fact.out : p.Prime).pos)
      (adjoin_genY'_eq_top p)
      (sq_genY' p)).2
  have : Algebra.IsSeparable
      (IntermediateField.adjoin (constants p) (Set.range fun _ : Unit ↦ genX' p))
      (curveField p) := by
    rw [Set.range_const, genX'_def]
    exact isSeparable_adjoin_algebraMap_X_iff.mpr hsep
  have hai : AlgebraicIndependent (constants p) fun _ : Unit ↦ genX' p :=
    algebraicIndependent_unique_type_iff.mpr hxt
  have : Algebra.FormallySmooth (constants p) (curveField p) :=
    .of_algebraicIndependent_of_isSeparable hai
  have : Algebra.FormallySmooth (constants p) X.functionField :=
    .of_equiv (twoChartModel.functionFieldEquiv hxt).symm
  have : GeometricallyReduced (X ↘ Spec (.of (constants p))) :=
    Scheme.Hom.geometricallyReduced_of_genericPoint_mem_smoothLocus _
      Scheme.genericPoint_mem_smoothLocus_of_formallySmooth_functionField
  exact X.geometricallyIntegral_of_isIntegrallyClosedIn_functionField
    (twoChartModel.isIntegrallyClosedIn_functionField hxt (isIntegrallyClosedIn_curveField p h2))

/-- **The regular model of `y ^ 2 = x ^ p - t` over `𝔽_p(t)` is not geometrically regular**, for
an odd prime `p`: its base change to `𝔽_p(t ^ (1 / p))`, here `𝔽_p(s) ⊇ 𝔽_p(s ^ p)`, is not a
regular scheme. For `p = 3` this is the curve `y ^ 2 = x ^ 3 - t` over `𝔽₃(t)`. -/
theorem not_isRegular_pullback_twoChartModel (h2 : p ≠ 2) :
    ¬ IsRegular (pullback
      (twoChartModel (isFunctionField_curveField p) (genX'_ne_zero p) ↘ Spec (.of (constants p)))
      (Spec.map (CommRingCat.ofHom (algebraMap (constants p) (RatFunc (ZMod p)))))) := by
  set X := twoChartModel (isFunctionField_curveField p) (genX'_ne_zero p)
  have hxt := transcendental_genX' p
  have := twoChartModel.isCurveOver (hF := isFunctionField_curveField p)
    (hx := genX'_ne_zero p) hxt
  have := geometricallyIntegral_twoChartModel p h2
  let s := Spec.map (CommRingCat.ofHom (algebraMap (constants p) (RatFunc (ZMod p))))
  let _ : (pullback (X ↘ Spec (.of (constants p))) s).Over (Spec (.of (RatFunc (ZMod p)))) :=
    ⟨pullback.snd _ _⟩
  exact not_isRegular_of_isPullback_of_genus_lt (IsPullback.of_hasPullback _ _)
    (twoChartModel.functionFieldEquiv hxt).symm (constantCompositum_eq_top p h2)
    (genus_lt_genus p h2)

end TauCeti.GenusDrop
