/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.NumberTheory.LocalField.Basic
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Algebra.Ring.Card
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Iwahori
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean
import TauCeti.Topology.Instances.Matrix

/-!
# Haar measures on `GL m F` and on its standard Levi subgroups

Let `F` be a nonarchimedean local field with residue field of order `q`. This file provides what is
needed to use Haar measures on `GL m F` with values in a ring `A`: they exist as soon as `q` is a
unit in `A`, and they are invariant under conjugation.

The compact open subgroups of `GL m F` that are pro-`p`, for the prime `p` dividing `q`, form a
neighbourhood basis of `1`, because the matrices over `𝒪[F]` that are upper unitriangular modulo the
maximal ideal form a pro-`p` group.

The group `GL m F` and its block diagonal subgroups are unimodular: conjugations have modulus `1`.
The modulus is a homomorphism to `ℚ≥0` that is trivial on the centre, and some power of every
element of `GL m F` is the product of a scalar matrix and an element of the commutator subgroup.

## Main results

* `TauCeti.hasCofinalUnitProOrder_generalLinearGroup`: if `q` is a unit in `A`, the compact open
  subgroups of `GL m F` of invertible pro-order in `A` form a neighbourhood basis of `1`.
* `TauCeti.modulus_conj_generalLinearGroup`, `TauCeti.modulus_conj_leviSubgroup`: conjugations of
  `GL m K` and of a standard Levi subgroup have modulus `1`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §7.
-/

public section

open Matrix Topology ValuativeRel

namespace TauCeti

variable {m : Type*} [Fintype m] [DecidableEq m]

section Unimodular

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- **`GL m K` is unimodular**: conjugations have modulus `1`. -/
theorem modulus_conj_generalLinearGroup [NonarchimedeanGroup (GL m K)]
    [WeaklyLocallyCompactSpace (GL m K)] (g : GL m K) :
    ContinuousAut.modulus (GL m K) (ContinuousAut.conj g) = 1 :=
  DFunLike.congr_fun (GeneralLinearGroup.monoidHom_eq_one_of_scalar
    (f := (ContinuousAut.modulus (GL m K)).comp ContinuousAut.conj) fun c ↦ by
      have h : GeneralLinearGroup.scalar m c ∈ (ContinuousAut.conj : GL m K →* _).ker :=
        ContinuousAut.ker_conj (G := GL m K) ▸ Subgroup.mem_center_iff.2 fun g ↦
          (GeneralLinearGroup.scalar_commute c g).symm
      rw [MonoidHom.comp_apply, h, map_one]) g

/-- **The standard Levi subgroups of `GL m K` are unimodular**: conjugations have modulus `1`. -/
theorem modulus_conj_leviSubgroup {α : Type*} [LinearOrder α] {b : m → α}
    [NonarchimedeanGroup (leviSubgroup b K)] [WeaklyLocallyCompactSpace (leviSubgroup b K)]
    (g : leviSubgroup b K) :
    ContinuousAut.modulus (leviSubgroup b K) (ContinuousAut.conj g) = 1 :=
  DFunLike.congr_fun (monoidHom_leviSubgroup_eq_one_of_center
    (f := (ContinuousAut.modulus (leviSubgroup b K)).comp ContinuousAut.conj) fun z hz ↦ by
      rw [← ContinuousAut.ker_conj, MonoidHom.mem_ker] at hz
      rw [MonoidHom.comp_apply, hz, map_one]) g

end Unimodular

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type*} [Semiring A]

/-- `GL m F` is a nonarchimedean group. -/
instance nonarchimedeanGroup_generalLinearGroup : NonarchimedeanGroup (GL m F) :=
  -- Instance search finds the hypotheses, but does not find this instance from them.
  IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace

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
  have hI : IsOpen (I : Set (GL (Fin n) 𝒪[F])) :=
    isOpen_iwahoriOne (by simpa using (isAdic_iff.1 (isAdic_maximalIdeal F)).1 1)
  have : CompactSpace I :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hI).isCompact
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
