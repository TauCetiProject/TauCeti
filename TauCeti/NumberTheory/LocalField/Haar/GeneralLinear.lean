/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.Algebra.Ring.Card
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Iwahori
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean
import TauCeti.Topology.Instances.Matrix

/-!
# Haar measures on `GL m F` with values in a ring

Let `F` be a nonarchimedean local field with residue field of order `q`. This file provides what is
needed for Haar measures on `GL m F` with values in a ring `A` to exist: as soon as `q` is a unit in
`A`, there are arbitrarily small compact open subgroups of pro-order invertible in `A`. That these
measures are invariant under conjugation is `Matrix.GeneralLinearGroup.modulus_conj_eq_one`.

The compact open subgroups of `GL m F` that are pro-`p`, for the prime `p` dividing `q`, form a
neighbourhood basis of `1`, because the matrices over `𝒪[F]` that are upper unitriangular modulo the
maximal ideal form a pro-`p` group.

## Main results

* `TauCeti.hasCofinalUnitProOrder_generalLinearGroup`: if `q` is a unit in `A`, the compact open
  subgroups of `GL m F` of invertible pro-order in `A` form a neighbourhood basis of `1`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §7.
-/

public section

open Matrix Topology ValuativeRel

namespace TauCeti

variable {m : Type*} [Fintype m] [DecidableEq m] {F : Type*} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : Type*} [Semiring A]

variable (m) in
/-- **Compact open subgroups of `GL m F` of invertible pro-order.** If the order of the residue
field of `F` is a unit in `A`, then the compact open subgroups of `GL m F` of invertible pro-order
in `A` form a neighbourhood basis of `1`. -/
theorem hasCofinalUnitProOrder_generalLinearGroup (hq : IsUnit (Nat.card 𝓀[F] : A)) :
    HasCofinalUnitProOrder A (GL m F) := by
  have : Fact (ringChar 𝓀[F]).Prime := ⟨CharP.prime_ringChar 𝓀[F]⟩
  let n := Fintype.card m
  -- Number the indices, to use the pro-`p` Iwahori subgroup.
  refine HasCofinalUnitProOrder.of_equiv (G := GL (Fin n) F) ?_
    (GeneralLinearGroup.reindexContinuousMulEquiv F (Fintype.equivFin m)).symm
  let I := iwahoriOne (Fin n) 𝒪[F]
  have hm := IsLocalRing.isOpen_maximalIdeal 𝒪[F]
  have hI : IsOpen (I : Set (GL (Fin n) 𝒪[F])) := isOpen_iwahoriOne hm
  have : CompactSpace I := isCompact_iff_compactSpace.1 (isCompact_iwahoriOne hm)
  have hA : HasUnitProOrder A I := (isProP_iwahoriOne (isAdic_maximalIdeal F) _).hasUnitProOrder <|
    hq.natCast_of_dvd (ringChar_dvd_natCard _)
  -- The group `I` is an open subgroup of `GL_n(F)`.
  let f : I →* GL (Fin n) F := (GeneralLinearGroup.map (algebraMap 𝒪[F] F)).comp I.subtype
  have hf : IsOpenEmbedding f :=
    (IsOpenEmbedding.generalLinearGroup_map (f := algebraMap 𝒪[F] F)
      Valuation.isOpen_integer.isOpenEmbedding_subtypeVal).comp hI.isOpenEmbedding_subtypeVal
  have : TotallyDisconnectedSpace I := hf.isEmbedding.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let U : OpenSubgroup (GL (Fin n) F) :=
    ⟨f.range, (congrArg IsOpen (MonoidHom.coe_range f)).mpr hf.isOpen_range⟩
  exact U.hasCofinalUnitProOrder_iff.1 <| hA.hasCofinalUnitProOrder.of_equiv <|
    ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨f, hf.continuous⟩ hf.isEmbedding

end TauCeti
