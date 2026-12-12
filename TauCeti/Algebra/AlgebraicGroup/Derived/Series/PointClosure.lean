/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Series.Basic
public import TauCeti.Algebra.AlgebraicGroup.Derived.PointClosure

/-!
# Points and the scheme-theoretic derived series

Over every commutative ring and value algebra, the `n`th abstract derived subgroup of the group
of points lies in the points of the `n`th scheme-theoretic derived subgroup
(`CommHopfAlgCat.derivedSeries_points_le_quotientPointsSubgroup_derivedSeriesDefiningIdeal`).

When rational points are schematically dense, the `n`th derived defining ideal is the
vanishing ideal of the `n`th abstract derived subgroup of rational points. In particular,
this holds for reduced finite-type affine groups over algebraically closed fields.

## References

* A. Borel, *Linear Algebraic Groups*, §10.5.
* J. S. Milne, *Algebraic Groups* (2017), §6d.
-/

public section

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat WithConv

/-- The `n`th derived subgroup of a group of points lies in the points of the `n`th
scheme-theoretic derived subgroup, over every commutative value algebra. The inclusion can be
strict: the group `SL₂` over `𝔽₂` equals its scheme-theoretic derived subgroup, while its group
of `𝔽₂`-points is solvable. -/
theorem derivedSeries_points_le_quotientPointsSubgroup_derivedSeriesDefiningIdeal
    {R : Type*} [CommRing R] (H : CommHopfAlgCat R) (A : CommAlgCat R) (n : ℕ) :
    Subgroup.derivedSeries (HopfAlgebra.points (R := R) (H := H) A) n ≤
      quotientPointsSubgroup H (derivedSeriesDefiningIdeal H n) A := by
  induction n with
  | zero =>
    intro g _
    rw [mem_quotientPointsSubgroup_iff]
    intro h hh
    rw [derivedSeriesDefiningIdeal_zero, HopfIdeal.mem_bot] at hh
    rw [hh, map_zero]
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
    intro g hg h hh
    obtain ⟨g', rfl⟩ := ih hg
    obtain ⟨h', rfl⟩ := ih hh
    rw [← map_commutatorElement, derivedSeriesDefiningIdeal_succ]
    exact (BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff _
      (mkQuotient_surjective _ _) _ A _).mpr (commutator_mem_derivedPointsSubgroup _ A g' h')

variable {k : Type*} [Field k] (H : CommHopfAlgCat k)

/-- For an affine group with schematically dense rational points, each scheme-theoretic
derived subgroup is the reduced closure of the corresponding abstract derived subgroup. -/
theorem derivedSeriesDefiningIdeal_eq_vanishingIdeal_derivedSeries_of_dense_points
    (h : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥) (n : ℕ) :
    derivedSeriesDefiningIdeal H n =
      HopfIdeal.vanishingIdeal (Subgroup.derivedSeries (WithConv (H →ₐ[k] k)) n) := by
  induction n with
  | zero => simpa only [derivedSeriesDefiningIdeal_zero, Subgroup.derivedSeries_zero] using h.symm
  | succ n ih =>
      rw [derivedSeriesDefiningIdeal_succ, ih,
        comapOfSurjective_derivedDefiningIdeal_eq_vanishingIdeal_commutator,
        Subgroup.derivedSeries_succ]

variable [IsAlgClosed k] [Algebra.FiniteType k H] [IsReduced H]

/-- Each scheme-theoretic derived subgroup of a reduced finite-type affine group over an
algebraically closed field is the reduced closure of the corresponding abstract derived subgroup
of rational points. -/
theorem derivedSeriesDefiningIdeal_eq_vanishingIdeal_derivedSeries (n : ℕ) :
    derivedSeriesDefiningIdeal H n =
      HopfIdeal.vanishingIdeal (Subgroup.derivedSeries (WithConv (H →ₐ[k] k)) n) :=
  H.derivedSeriesDefiningIdeal_eq_vanishingIdeal_derivedSeries_of_dense_points
    HopfIdeal.vanishingIdeal_top n

end CommHopfAlgCat
