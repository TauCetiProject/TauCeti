/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.Order
public import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.GenericPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded

/-!
# Multiplicity along the exceptional curve of a point blowup

Blow up a closed point `p` with a regular two-dimensional local ring. The order of the total
transform of an ideal at the generic point of the exceptional curve is its order at `p`.
This identifies the exceptional coefficient geometrically, including for nonprincipal ideals
and for ideals of infinite order. In particular, it applies to the ideal of a special fibre
on a regular arithmetic surface.

The transform of order equal to the order at `p` does not contain the exceptional curve.
Since that curve is integral, this says that the transform is the unit ideal at its generic
point. The total-transform factorization then computes the order there.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.2, multiplicities under
  blowing up a regular surface point.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace IsLocalRing

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {p : X} [IsRegularLocalRing (X.presheaf.stalk p)]

/-- At the generic point of the exceptional curve, a total transform has exactly its original
order at the blown-up regular surface point. Orders take values in `ℕ∞`, so this includes
ideals which vanish on a neighbourhood of the centre. -/
theorem stalkOrder_comap_blowupToBase_subschemeι_genericPoint
    (hp : IsClosed ({p} : Set X)) (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (J : X.IdealSheafData) :
    let P := (X.fromSpecResidueField p).ker
    let E := P.comap P.blowupToBase
    haveI := (isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint
      p hp hdim).isIntegral_subscheme
    (J.comap P.blowupToBase).stalkOrder (E.subschemeι (genericPoint E.subscheme)) =
      J.stalkOrder p := by
  dsimp only
  let P := (X.fromSpecResidueField p).ker
  let E := P.comap P.blowupToBase
  have hE := isExceptionalCurveOfFirstKind_comap_blowupToBase_of_closedPoint p hp hdim
  have := hE.isIntegral_subscheme
  let η := E.subschemeι (genericPoint E.subscheme)
  have hηp : P.blowupToBase η = p := by
    have hη : η ∈ E.support := E.range_subschemeι.le (Set.mem_range_self _)
    rwa [← SetLike.mem_coe, P.blowupToBase.coe_support_comap_ker_fromSpecResidueField hp,
      Set.mem_preimage, Set.mem_singleton_iff] at hη
  have hp₀ : maximalIdeal (X.presheaf.stalk p) ≠ ⊥ := by
    intro h
    have : IsField (X.presheaf.stalk p) := isField_iff_maximalIdeal_eq.mpr h
    have : ringKrullDim (X.presheaf.stalk p) = 0 := ringKrullDim_eq_zero_of_isField this
    simp_all
  by_cases hJ : J.stalkOrder p = ⊤
  · exact (top_unique (by
      simpa only [hηp, hJ] using
        J.stalkOrder_le_stalkOrder_comap P.blowupToBase η)).trans hJ.symm
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hJ
  have hnot : ¬ P.blowupTransform J m ≤ E := by
    simpa only [← hm, ENat.toNat_natCast] using
      blowupTransform_stalkOrder_not_le_exceptional p hp hp₀ hJ
  have hunit : (P.blowupTransform J m).stalkIdeal η = ⊤ := by
    apply stalkIdeal_eq_top_of_notMem_support
    exact fun h ↦ hnot ((E.le_iff_subschemeι_genericPoint_mem_support _).mpr h)
  have hle : J ≤ P ^ m := by
    dsimp only [P]
    rw [Scheme.ker_fromSpecResidueField_eq_vanishingIdeal,
      le_vanishingIdeal_closure_singleton_pow_iff hp]
    exact (J.natCast_le_stalkOrder_iff p m).mp hm.le
  have htotal' : J.comap P.blowupToBase = E ^ m * P.blowupTransform J m :=
    comap_blowupToBase_eq_pow_mul_blowupTransform hle
  -- Transport the local regularity theorem from the closure ideal to the residue-field kernel.
  have hreg (Q : X.IdealSheafData)
      (hQ : Q = vanishingIdeal ⟨closure {p}, isClosed_closure⟩)
      (z : Q.blowup) (hz : Q.blowupToBase z = p) :
      IsRegularLocalRing (Q.blowup.presheaf.stalk z) := by
    subst Q
    exact isRegularLocalRing_stalk_blowup_vanishingIdeal_closure_singleton hdim hz
  have : IsRegularLocalRing (P.blowup.presheaf.stalk η) :=
    hreg P (Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p) η hηp
  have hord : E.stalkOrder η = 1 := hE.isEffectiveCartier.stalkOrder_subschemeι_genericPoint
  rw [htotal', stalkOrder_def, stalkIdeal_mul, hunit, Ideal.mul_top, stalkIdeal_pow,
    Ideal.localOrder_pow, ← stalkOrder_def, hord, nsmul_one, ← hm]

end AlgebraicGeometry.Scheme.IdealSheafData
