/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Picard
public import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.CartierTwist
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Pullback

import TauCeti.AlgebraicGeometry.Blowup.Projective
import TauCeti.AlgebraicGeometry.Cohomology.FieldTower
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# The exceptional summand of the surface intersection pairing

On a point blowup, the exceptional divisor is orthogonal to pullbacks of line bundles from
the base. Its square is minus the degree of the residue field of the centre. Together with
invariance of the pairing under pullback this computes intersections in pullback and exceptional
coordinates, including over fields where the centre need not be rational.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Proposition 3.2.
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/Blowup/Intersection.lean`.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.Chow

open LineBundleClass

noncomputable section

variable {X : Scheme.{u}} {p : X}
  (k : Type u) [Field k] [X.Over (Spec (.of k))]

local notation "I[" p "]" => Scheme.Hom.ker (Scheme.fromSpecResidueField _ p)
local notation "π[" p "]" => blowupToBase I[p]
local notation "E[" p "]" => comap I[p] π[p]
local notation "eClass[" p "]" => blowupExceptionalClass I[p]

variable [I[p].blowup.Over (Spec (.of k))] [π[p].IsOver (Spec (.of k))]
  [IsRegularLocalRing (X.presheaf.stalk p)]

/-- The dimension of the constant field of the exceptional projective line is the residue
degree of the closed centre. -/
theorem finrank_cohomology_zero_blowupExceptional
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial E[p].subscheme).obj 0) =
      (X ↘ Spec (.of k)).residueDegree p := by
  obtain ⟨e, he, -⟩ := exists_blowupExceptionalIsoProjectiveLine_of_closedPoint p hp hdim
  let κ := X.residueField p
  let q := projectiveLine κ ↘ Spec (.of κ)
  let : (projectiveLine κ).Over (Spec (.of k)) :=
    ⟨q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))⟩
  have hπ : π[p] ≫ (X ↘ Spec (.of k)) = I[p].blowup ↘ Spec (.of k) :=
    HomIsOver.comp_over
  have heOver : e.hom.IsOver (Spec (.of k)) := by
    constructor
    rw [over_eq_subschemeι_comp, ← Category.assoc, ← hπ,
      ← Category.assoc, he.w, Category.assoc, Scheme.fromSpecResidueField_comp_over]
    rfl
  have htower : q ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) =
      (projectiveLine κ ↘ Spec (.of k)) := rfl
  have hdeg : (X ↘ Spec (.of k)).residueDegree p = Module.finrank k κ := by
    have hr := (X ↘ Spec (.of k)).residueDegree_eq_finrank p
    rw [← Scheme.residueFieldBaseAlgebra_eq_compHom k X p] at hr
    exact hr
  rw [← Scheme.Hom.finrank_cohomology_trivial_of_isIso e.hom k 0,
    Scheme.Modules.finrank_cohomology_eq_finrank_mul htower,
    projectiveLine.finrank_cohomology_zero_trivial, mul_one, hdeg]

omit [X.Over (Spec (.of k))] [π[p].IsOver (Spec (.of k))]
  [IsRegularLocalRing (X.presheaf.stalk p)] in
private theorem intersectionNumber_exceptional_pullback (hp : IsClosed ({p} : Set X))
    (a : LineBundleClass X) :
    LineBundleClass.intersectionNumber k E[p].subschemeι (pullback π[p] a) = 0 := by
  have hs : (I[p].support : Set X) = {p} := by
    rw [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField, hp.closure_eq]
  rw [LineBundleClass.intersectionNumber_def, pullback_comp,
    pullback_exceptionalSubschemeι_comp_blowupToBase I[p] hs, eulerDegree_one]

section Projective

variable [X.IsProjectiveOver k]

omit [IsRegularLocalRing (X.presheaf.stalk p)] in
private theorem isProjectiveOver_blowup : I[p].blowup.IsProjectiveOver k := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  exact I[p].isProjectiveOver_blowup k

/-- The exceptional divisor of a point blowup is orthogonal to line bundles pulled back
from the base. -/
theorem classIntersectionNumber_exceptional_pullback_blowupToBase
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a : LineBundleClass X) :
    classIntersectionNumber k I[p].blowup eClass[p] (pullback π[p] a) = 0 := by
  have : I[p].blowup.IsProjectiveOver k := isProjectiveOver_blowup k
  have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim
  have := hE.isIntegral_subscheme
  rw [blowupExceptionalClass_def, classIntersectionNumber_inv_mk_toInvertibleSheaf k E[p] _
    hE.topologicalKrullDim_subscheme.le, intersectionNumber_exceptional_pullback k hp]

/-- The exceptional divisor of the blowup of a regular closed point of dimension two
has square minus the residue degree of the centre. -/
theorem classIntersectionNumber_exceptional_self_blowupToBase
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    classIntersectionNumber k I[p].blowup eClass[p] eClass[p] =
      -((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
  have : I[p].blowup.IsProjectiveOver k := isProjectiveOver_blowup k
  have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim
  have := hE.isIntegral_subscheme
  rw [blowupExceptionalClass_def, classIntersectionNumber_inv_mk_toInvertibleSheaf k E[p] _
    hE.topologicalKrullDim_subscheme.le, hE.intersectionNumber_self k,
    finrank_cohomology_zero_blowupExceptional k hp hdim]

/-- In pullback and exceptional coordinates, the intersection form on a projective surface
blown up at a regular closed point is the base form minus the product of exceptional
coefficients weighted by the residue degree of the centre. -/
theorem classIntersectionNumber_pointBlowup
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a b : LineBundleClass X) (m n : ℤ) :
    classIntersectionNumber k I[p].blowup (pullback π[p] a * eClass[p] ^ m)
        (pullback π[p] b * eClass[p] ^ n) =
      classIntersectionNumber k X a b - m * n * ((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : I[p].blowup.IsProjectiveOver k := isProjectiveOver_blowup k
  have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim
  have := hE.isIntegral_subscheme
  have hdimE := hE.topologicalKrullDim_subscheme.le
  have : E[p].subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k E[p].subschemeι
  have : RelativeDimensionLE 1 (E[p].subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdimE
  have hΓ := isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim
  have hR := isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton hp hdim
  have hi : I[p] = vanishingIdeal ⟨closure {p}, isClosed_closure⟩ := by
    rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range, Scheme.range_fromSpecResidueField]
    rfl
  rw [← hi] at hΓ hR
  have hself : LineBundleClass.intersectionNumber k E[p].subschemeι eClass[p] =
      -((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
    rw [blowupExceptionalClass_def, hE.intersectionNumber_self k,
      finrank_cohomology_zero_blowupExceptional k hp hdim]
  have hstep (l d : LineBundleClass I[p].blowup) (i : ℤ) :
      classIntersectionNumber k I[p].blowup l (d * eClass[p] ^ i) =
        classIntersectionNumber k I[p].blowup l d +
          i * LineBundleClass.intersectionNumber k E[p].subschemeι l := by
    rw [blowupExceptionalClass_def]
    exact classIntersectionNumber_mul_zpow_inv_mk_toInvertibleSheaf
      k (I[p]).isEffectiveCartier_comap_blowupToBase hdimE l d i
  rw [hstep, classIntersectionNumber_comm _ (pullback π[p] b), hstep,
    classIntersectionNumber_pullback_of_isIso_app π[p] hΓ hR, classIntersectionNumber_comm b a,
    intersectionNumber_mul_of_isIntegral, intersectionNumber_zpow_of_isIntegral, hself]
  simp only [intersectionNumber_exceptional_pullback k hp, mul_zero, add_zero, zero_add]
  ring

omit [IsRegularLocalRing (X.presheaf.stalk p)] in
/-- The Picard equivalence for a point blowup of a regular surface identifies the surface pairing
with the base pairing and a rank-one summand of square minus the residue degree. -/
theorem classIntersectionNumber_picardPointBlowupEquiv [IsIntegral X] [IsNoetherian X]
    [IsRegular X] (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a b : Additive (LineBundleClass X) × ℤ) :
    classIntersectionNumber k I[p].blowup
        (X.picardPointBlowupEquiv hp hdim a).toMul (X.picardPointBlowupEquiv hp hdim b).toMul =
      classIntersectionNumber k X a.1.toMul b.1.toMul -
        a.2 * b.2 * ((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
  simp only [Scheme.picardPointBlowupEquiv_apply_toMul,
    classIntersectionNumber_pointBlowup k hp hdim]

end Projective

end

end TauCeti.AlgebraicGeometry.Chow
