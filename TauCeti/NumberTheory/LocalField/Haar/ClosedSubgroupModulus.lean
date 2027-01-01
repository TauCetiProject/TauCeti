/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.Modulus

/-!
# The modulus of a closed subgroup on its unipotent radical

Let `G` be an affine group of finite type over a nonarchimedean local field `F` with residue field
of order `q`, and let `P` be a closed subgroup of `G` with unipotent radical `N`, for instance a
parabolic subgroup. Since `N` is smooth, conjugation by `g ∈ P(F)` scales Haar measure on `N(F)` by

`mod_N(g) = |det(Ad(g) | Lie N)| = q ^ (-v(det(Ad(g) | Lie N)))`,

by `TauCeti.HopfIdeal.conjModulus_eq_normalizedAbsoluteValue_stabilizerAdjointDet`. In particular
the modulus character of `P(F)` takes values in the powers of `q`. No hypothesis on the
characteristic of `F` or on the smoothness of `G` or `P` is needed. For the parabolic subgroup of a
cocharacter, see `BialgHom.conjModulus_unipotent_eq_zpow`.

## Main results

* `TauCeti.HopfIdeal.conjModulus_unipotentRadicalPoints`: `mod_N(g) = |det(Ad(g) | Lie N)|`.
* `TauCeti.HopfIdeal.conjModulus_unipotentRadicalPoints_eq_zpow`: the same as a power of `q`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and Lemma 1.5.1.
-/

public section

open CategoryTheory
open scoped ValuativeRel TauCeti.PointTopology

namespace TauCeti.HopfIdeal

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : FiniteTypeCommHopfAlgCat.{u, u} F} (P : HopfIdeal F G)
  (g : CommHopfAlgCat.quotientPointsSubgroup G.obj P (CommAlgCat.of F F))

/-- **The modulus of a closed subgroup on its unipotent radical.** Let `P` be a closed subgroup of
an affine group of finite type over a nonarchimedean local field `F`, for instance a parabolic
subgroup, and let `N` be its unipotent radical. Conjugation by `g ∈ P(F)` scales Haar measure on
`N(F)` by `|det(Ad(g) | Lie N)|`. -/
theorem conjModulus_unipotentRadicalPoints :
    P.unipotentRadicalPoints.conjModulus (Subgroup.inclusion
      P.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints g) =
      normalizedAbsoluteValue F (P.unipotentRadical.stabilizerAdjointDet
        (Subgroup.inclusion P.quotientPointsSubgroup_le_stabilizer_unipotentRadical g) : Fˣ) :=
  have := ((smoothUnipotentCommHopfAlgProperty_iff _ _).mp P.smoothUnipotent_unipotentRadical).1
  P.unipotentRadical.conjModulus_eq_normalizedAbsoluteValue_stabilizerAdjointDet rfl _ _

/-- The modulus of `g ∈ P(F)` on the unipotent radical `N` of `P` is
`q ^ (-v(det(Ad(g) | Lie N)))`, for `q` the order of the residue field. -/
theorem conjModulus_unipotentRadicalPoints_eq_zpow :
    P.unipotentRadicalPoints.conjModulus (Subgroup.inclusion
      P.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints g) = (Nat.card 𝓀[F] : ℚ≥0) ^
        (-(normalizedValuation F (P.unipotentRadical.stabilizerAdjointDet (Subgroup.inclusion
          P.quotientPointsSubgroup_le_stabilizer_unipotentRadical g))).toAdd) := by
  rw [conjModulus_unipotentRadicalPoints, normalizedAbsoluteValue_coe]

end TauCeti.HopfIdeal
