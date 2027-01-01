/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction
public import TauCeti.RingTheory.TensorProduct.Reduced
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

/-!
# Borel subgroups and reduction

Over a perfect field the nilradical of a commutative Hopf algebra is a Hopf ideal.
Every Borel candidate is smooth, hence reduced, so it factors through the reduction.
Consequently a finite-type affine group and its reduction have the same Borel subgroups
over an algebraically closed field. Combined with the identity-component comparison,
this passes Borel subgroups to a reduced connected ambient group.

The proof uses `HopfIdeal.IsBorelCandidate.reduction_le` and the surjective-coordinate
comparison in `Borel.Subgroup`.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §11.4.
* J. S. Milne, *Algebraic Groups* (2017), §17.a.
-/

public section

open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v

variable {k : Type u} [Field k]
variable {H : FiniteTypeCommHopfAlgCat.{u, v} k}

/-- A Borel candidate is smooth, hence reduced, so it is contained in the reduction of the ambient
group. In Hopf ideal order, the ideal of the reduction is the smaller one. -/
theorem IsBorelCandidate.reduction_le [IsReduced ((H ⧸ nilradical H) ⊗[k] (H ⧸ nilradical H))]
    {I : HopfIdeal k H} (hI : IsBorelCandidate k H I) : reduction k H ≤ I :=
  have : IsReduced (H ⧸ I.toIdeal) := isReduced_of_smoothCommHopfAlgProperty hI.smooth
  reduction_le_of_isReduced_quotient k H I

variable [PerfectField k]

/-- A closed subgroup of the reduction is Borel there exactly when it is Borel in the
original affine group. The statement also applies to nonreduced ambient groups. -/
theorem isBorelOverAlgClosed_comap_reduction_iff
    (J : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient H (reduction k H))) :
    IsBorelOverAlgClosed k H
      (J.comapOfSurjective (Bialgebra.Quotient.mkBialgHom (reduction k H).toIdeal)
        (Bialgebra.Quotient.mkBialgHom_surjective _)) ↔
      IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.quotient H (reduction k H)) J := by
  apply isBorelOverAlgClosed_comapOfSurjective_iff
    (FiniteTypeCommHopfAlgCat.mkQuotient H (reduction k H))
  intro I hI
  apply (toIdeal_le_toIdeal).mp
  exact (kerOfSurjective_toIdeal _ _).le.trans
    ((FiniteTypeCommHopfAlgCat.mkQuotient_ker _ _).le.trans
      ((toIdeal_le_toIdeal).mpr hI.reduction_le))

end TauCeti.HopfIdeal
