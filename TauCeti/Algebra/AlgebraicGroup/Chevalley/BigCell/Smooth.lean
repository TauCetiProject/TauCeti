/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Isomorphism
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smoothness of the integral big cell

The coordinate ring of `U⁻ × T × U` is a polynomial ring over `ℤ` with one variable for each root
and one for each torus coordinate, localized at the product of the torus variables. So it is
standard smooth over `ℤ` of relative dimension the number of roots plus the rank. Since the
weight-block open `Ω` of the group scheme of a Chevalley datum is isomorphic to `U⁻ × T × U` over
`ℤ` (`TauCeti.DynkinType.ChevalleyDatum.bigCellParametrization_bijective`), the same holds for `Ω`.
In particular the group scheme is smooth over `ℤ` along the open subscheme `Ω`, which contains the
identity section. The translates of `Ω` by representatives of the Weyl group cover the group scheme,
which is therefore smooth over `ℤ`; this is proved in
`TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Cover`.

## Main results

* `BigCellCoordinateRing.isStandardSmoothOfRelativeDimension_card`: the coordinate ring of
  `U⁻ × T × U`, for a split torus `T` of any rank, is standard smooth over `ℤ` of relative dimension
  the rank of `T` plus the number of roots.
* `BigCellCoordinateRing.isStandardSmoothOfRelativeDimension`: for a Chevalley datum, the coordinate
  ring of `U⁻ × T × U` is standard smooth over `ℤ` of relative dimension `t.rank + t.numRoots`.
* `ChevalleyDatum.smoothOfRelativeDimension_blockBigCellι_comp_groupScheme_X_hom`:
  the open subscheme `Ω` is smooth over `ℤ` of relative dimension `t.rank + t.numRoots`.

## References

* B. Conrad, *Reductive group schemes*, Theorem 5.1.13.
-/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType

/-- The coordinate ring of `U⁻ × T × U`, for a split torus `T` with coordinates `κ`, is standard
smooth over `ℤ`, of relative dimension the rank of the torus plus the number of roots. -/
instance BigCellCoordinateRing.isStandardSmoothOfRelativeDimension_card (t : DynkinType)
    (κ : Type) [Fintype κ] :
    Algebra.IsStandardSmoothOfRelativeDimension (Fintype.card κ + t.numRoots) ℤ
      (t.BigCellCoordinateRing κ) := by
  have := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial ℤ (Fin t.numRoots ⊕ κ)
  have : Algebra.IsStandardSmoothOfRelativeDimension 0
      (MvPolynomial (Fin t.numRoots ⊕ κ) ℤ) (t.BigCellCoordinateRing κ) :=
    .localization_away (∏ i : κ, X (Sum.inr i))
  simpa [add_comm] using Algebra.IsStandardSmoothOfRelativeDimension.trans
    (Nat.card (Fin t.numRoots ⊕ κ)) 0 ℤ
    (MvPolynomial (Fin t.numRoots ⊕ κ) ℤ) (t.BigCellCoordinateRing κ)

/-- The coordinate ring of the big cell of a Chevalley datum is standard smooth over `ℤ`, of
relative dimension the rank plus the number of roots. -/
instance BigCellCoordinateRing.isStandardSmoothOfRelativeDimension (t : DynkinType) :
    Algebra.IsStandardSmoothOfRelativeDimension (t.rank + t.numRoots) ℤ
      t.BigCellCoordinateRing := by
  simpa using BigCellCoordinateRing.isStandardSmoothOfRelativeDimension_card t (Fin t.rank)

namespace ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- **The integral big cell is smooth over `ℤ`**, of relative dimension the rank plus the number of
roots: this is the structure morphism of the weight-block open `Ω` of the group scheme. -/
instance smoothOfRelativeDimension_blockBigCellι_comp_groupScheme_X_hom :
    SmoothOfRelativeDimension (t.rank + t.numRoots)
      (D.blockBigCellι (orderedWeightBlockEquiv (t.weightDegree ht) D.weight) ≫
        D.groupScheme.X.hom) := by
  rw [blockBigCellι_comp_groupScheme_X_hom,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (t.rank + t.numRoots))]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  -- The structure map of `Ω` is that of `U⁻ × T × U` followed by the inverse pullback.
  have h := (RingHom.IsStandardSmoothOfRelativeDimension.equiv
    D.bigCellParametrizationEquiv.symm).comp
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (R := ℤ) _).mpr
        (BigCellCoordinateRing.isStandardSmoothOfRelativeDimension t))
  rw [zero_add] at h
  convert h
  exact RingHom.ext_int _ _

end ChevalleyDatum

end TauCeti.DynkinType
