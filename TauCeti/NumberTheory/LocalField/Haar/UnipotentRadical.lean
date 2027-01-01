/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical

/-!
# Ring-valued Haar measures on the unipotent radical over a local field

Let `F` be a nonarchimedean local field and `N` the unipotent radical of a standard parabolic
subgroup of `GL m F`, the block upper unitriangular subgroup for a ranking of the indices. If the
order of the residue field of `F` is a unit in a semiring `A`, then `N` has a compact open subgroup
of invertible pro-order, and so an `A`-valued Haar measure which is not zero.

## Main results

* `TauCeti.HaarMeasureWithValues.exists_unitriangularSubgroup_apply_eq_one`: `N` has an `A`-valued
  Haar measure with the value `1` on a compact open subgroup.

## References

* M.-F. Vignéras, *Représentations `l`-modulaires d'un groupe réductif `p`-adique avec `l ≠ p`*,
  Progress in Mathematics 137, Birkhäuser (1996), Ch. I §2, for Haar measures with values in a
  ring.
-/

public section

open Matrix

namespace TauCeti.HaarMeasureWithValues

open ValuativeRel

/-- **Haar measures with values on the unipotent radical.** Let `F` be a nonarchimedean local field
whose residue field has order invertible in the semiring `A`. Then the block upper unitriangular
subgroup of `GL m F` has an `A`-valued Haar measure which takes the value `1` on a compact open
subgroup. -/
theorem exists_unitriangularSubgroup_apply_eq_one {A F m α : Type*} [Semiring A] [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype m]
    [DecidableEq m] [LinearOrder α] (b : m → α) (hq : IsUnit (Nat.card 𝓀[F] : A)) :
    ∃ (μ : HaarMeasureWithValues A (unitriangularSubgroup b F))
      (U : OpenSubgroup (unitriangularSubgroup b F))
      (hU : IsCompact (U : Set (unitriangularSubgroup b F))), μ (U.toCompactOpens hU) = 1 :=
  exists_apply_eq_one_of_isClosed (GeneralLinear.hasCofinalUnitProOrder F m hq)
    (unitriangularSubgroup b F).isClosed_of_weaklyLocallyCompactSpace

end TauCeti.HaarMeasureWithValues
