/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Basic

/-!
# The fixed points of a group action on the centre of an affine group scheme

Let `G = Spec H` be an affine group scheme over a commutative ring `R` whose coordinate ring is a
projective `R`-module, and let a monoid `Θ` act on `G` by automorphisms. This file defines the
closed subgroup scheme `Z(G)^Θ` of `G`, the scheme-theoretic intersection of the centre with the
fixed points of `Θ`. Its `A`-points are the central `A`-points of `G` that are fixed by `Θ`.

## Main definitions

* `TauCeti.CommHopfAlgCat.fixedCenterHopfIdeal`: the Hopf ideal of `Z(G)^Θ`.

## Main results

* `TauCeti.CommHopfAlgCat.fixedCenterHopfIdeal_le_iff`: `Z(G)^Θ` is the largest central closed
  subgroup on which `Θ` acts trivially.
* `TauCeti.CommHopfAlgCat.quotientPointsSubgroup_fixedCenterHopfIdeal`: the points of `Z(G)^Θ`.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017, §1.h and §1.k.
-/

public section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u v w w'

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} [Module.Projective R H]
  {Θ : Type w} [Monoid Θ] (ρ : Θ →* Aut H)

/-- The Hopf ideal of `Z(G)^Θ`, the closed subgroup scheme of points of the scheme-theoretic centre
of `G = Spec H` that are fixed by an action `ρ` of a monoid `Θ`. -/
noncomputable def fixedCenterHopfIdeal : HopfIdeal R H :=
  centerDefiningIdeal H ⊔ fixedPointsHopfIdeal fun θ ↦ (ρ θ).asIso.hom

/-- `Z(G)^Θ` is the scheme-theoretic intersection of the centre with the fixed points of `Θ`. In
Hopf ideal order this is the supremum of the two ideals. -/
theorem fixedCenterHopfIdeal_eq_sup : fixedCenterHopfIdeal ρ =
    centerDefiningIdeal H ⊔ fixedPointsHopfIdeal fun θ ↦ (ρ θ).asIso.hom :=
  (rfl)

/-- **The universal property of `Z(G)^Θ`.** A closed subgroup of `G` lies in `Z(G)^Θ` exactly when
it is central and `Θ` acts trivially on it. -/
@[simp]
theorem fixedCenterHopfIdeal_le_iff {J : HopfIdeal R H} : fixedCenterHopfIdeal ρ ≤ J ↔
    J.IsCentral ∧ ∀ θ a, (ρ θ).asIso.hom.hom a - a ∈ J := by
  rw [fixedCenterHopfIdeal_eq_sup, sup_le_iff, centerDefiningIdeal_le_iff,
    fixedPointsHopfIdeal_le_iff]

/-- The `A`-points of `Z(G)^Θ` are the central `A`-points of `G` fixed by `Θ`. -/
theorem quotientPointsSubgroup_fixedCenterHopfIdeal (A : CommAlgCat.{w'} R) :
    quotientPointsSubgroup H (fixedCenterHopfIdeal ρ) A =
      HopfAlgebra.center R H A ⊓ ⨅ θ, fixedSubgroup (pointsAction ρ A θ : _ →* _) := by
  rw [fixedCenterHopfIdeal_eq_sup, quotientPointsSubgroup_sup,
    ← quotientPointsSubgroup_fixedPointsHopfIdeal_eq_iInf_fixedSubgroup]
  exact congrArg (· ⊓ _) (centerPointsSubgroup_eq_center H A)

end TauCeti.CommHopfAlgCat
