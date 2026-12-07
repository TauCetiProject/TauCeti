/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Module.Submodule.Quotient
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.RingTheory.Finiteness.Cardinality

/-!
# Commensurability of lattice stabilizers

For a linear action on a vector space over a fraction field, the stabilizers of two full lattices
over a ring with finite quotients are commensurable. After clearing denominators, the orbit of one
lattice under the other's stabilizer is controlled by the submodules of a finite quotient.
-/

public section

open MulAction
open scoped Pointwise

namespace Submodule

section CommRing

variable {R V G : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Group G] [DistribMulAction G V] [SMulCommClass G R V]

/-- If a submodule lies between a finitely generated submodule and its multiple by an ideal with
finite quotient, its stabilizer has finite relative index in the stabilizer of the larger one. -/
theorem isFiniteRelIndex_stabilizer_of_ideal_smul_le (L M : Submodule R V) (I : Ideal R)
    [Module.Finite R L] [Finite (R ⧸ I)] (hlo : I • L ≤ M) (hhi : M ≤ L) :
    (stabilizer G M).IsFiniteRelIndex (stabilizer G L) := by
  let N : Submodule R L := I • ⊤
  have hN : N.map L.subtype = I • L := by
    dsimp only [N]
    rw [map_smul'', Submodule.map_top, range_subtype]
  have : Finite (L ⧸ N) := Submodule.finite_quotient_smul_top I
  have : Finite (Submodule R (L ⧸ N)) :=
    Finite.of_injective _ SetLike.coe_injective
  have hfinite : (Set.Icc (I • L) L).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (iccOrderIsoQuotientOfMapEq N hN).symm.toEquiv)
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, stabilizer_subgroupOf,
    ← finite_orbit_iff_finiteIndex_stabilizer]
  apply hfinite.subset
  rintro _ ⟨g, rfl⟩
  have hg : g.val • L = L := mem_stabilizer_iff.mp g.property
  have hgl : g.val • (I • L) = I • L := by
    rw [← ideal_smul_pointwise_smul, hg]
  simp only [Set.mem_Icc, MulAction.subgroup_smul_def]
  constructor
  · rw [← hgl]
    exact smul_le_smul_left g.val hlo
  · exact (smul_le_smul_left g.val hhi).trans_eq hg

end CommRing

section FractionRing

variable {R K V G : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring.HasFiniteQuotients R] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [Group G] [DistribMulAction G V] [SMulCommClass G R V]

namespace IsFullLattice

/-- The stabilizer of one full lattice has finite relative index in the stabilizer of another. -/
theorem isFiniteRelIndex_stabilizer (L M : Submodule R V) [L.IsFullLattice K] [M.IsFullLattice K] :
    (stabilizer G M).IsFiniteRelIndex (stabilizer G L) := by
  obtain ⟨r, hr, hrM⟩ := IsLattice.exists_ne_zero_forall_smul_mem K L
    (IsFullLattice.span_eq_top (A := K)) (IsLattice.fg K M)
  obtain ⟨s, hs, hsL⟩ := IsLattice.exists_ne_zero_forall_smul_mem K M
    (IsFullLattice.span_eq_top (A := K)) (IsLattice.fg K L)
  let u := Units.mk0 (algebraMap R K r)
    (fun h ↦ hr (IsFractionRing.injective R K (h.trans (map_zero _).symm)))
  have hu : u • M = r • M := units_smul_eq_smul_of_val_eq rfl M
  have hstab : stabilizer G (u • M) = stabilizer G M := by
    ext g
    rw [hu, mem_stabilizer_iff, mem_stabilizer_iff, smul_comm g r,
      ← units_smul_eq_smul_of_val_eq (a := u) rfl (g • M), ← hu, smul_left_cancel_iff]
  let I := Ideal.span {r * s}
  have := IsDomain.of_faithfulSMul R K
  have : Finite (R ⧸ I) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simpa [I] using mul_ne_zero hr hs)
  have : Module.Finite R L := Module.Finite.of_fg (IsLattice.fg K L)
  rw [← hstab]
  apply isFiniteRelIndex_stabilizer_of_ideal_smul_le L (u • M) I
  · dsimp only [I]
    rw [ideal_span_singleton_smul, hu, mul_smul]
    have h : s • L ≤ M := fun x hx ↦ by
      obtain ⟨y, hy, heq⟩ := (mem_smul_pointwise_iff_exists x s L).mp hx
      exact heq ▸ hsL y hy
    exact smul_le_smul_left r h
  · rw [hu]
    intro x hx
    obtain ⟨y, hy, heq⟩ := (mem_smul_pointwise_iff_exists x r M).mp hx
    exact heq ▸ hrM y hy

/-- The stabilizers of two full lattices are commensurable. -/
theorem commensurable_stabilizer (L M : Submodule R V) [L.IsFullLattice K] [M.IsFullLattice K] :
    (stabilizer G L).Commensurable (stabilizer G M) :=
  ⟨isFiniteRelIndex_stabilizer (K := K) M L, isFiniteRelIndex_stabilizer (K := K) L M⟩

end IsFullLattice

end FractionRing

end Submodule
