/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
import TauCeti.Algebra.Module.Lattice.BaseChange

/-!
# Local integers of a pair and integral scalars of its embedding

A pair `ι` (a prime `ℓ` with a ring isomorphism `ι.iso : ℂ ≃+* PadicAlgCl ℓ`) gives two descriptions
of the same subring of `ℂ`: the local integers `ι.integers`, and the integral scalars
`RingHom.integralScalarSubring ι.iso.toRingHom` of the embedding underlying `ι.iso`. Lattices over
all pairs are modules over the first, and lattices at one fixed embedding are modules over the
second. This file compares the subrings and carries submodules from the second to the first.

## Main definitions

* `TauCeti.PrimePadicIso.restrictIntegers`: a submodule over the integral scalars of the embedding
  of `ι`, regarded as a submodule over `ι.integers`.

## Main results

* `TauCeti.PrimePadicIso.integers_eq_integralScalarSubring`: the two subrings of `ℂ` are equal.
* `TauCeti.PrimePadicIso.mem_restrictIntegers`: restriction does not change the underlying set.
* `TauCeti.PrimePadicIso.isFullLattice_restrictIntegers`: the restriction of a full lattice of a
  complex vector space is a full lattice.
-/

public section

namespace TauCeti.PrimePadicIso

/-- The local integers of a pair are the integral scalars of its embedding. -/
theorem integers_eq_integralScalarSubring (ι : PrimePadicIso) :
    ι.integers = RingHom.integralScalarSubring ι.iso.toRingHom := by
  ext z
  simp

variable {M : Type*} [AddCommMonoid M] [Module ℂ M]

/-- A submodule over the integral scalars of the embedding of `ι`, regarded as a submodule over the
local integers `ι.integers`, with the same elements. -/
noncomputable def restrictIntegers (ι : PrimePadicIso)
    (L : Submodule (RingHom.integralScalarSubring ι.iso.toRingHom) M) :
    Submodule ι.integers M :=
  L.comap (σ₁₂ := Subring.inclusion ι.integers_eq_integralScalarSubring.le)
    { toFun := id
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Restriction to the local integers does not change membership. -/
@[simp]
theorem mem_restrictIntegers {ι : PrimePadicIso}
    {L : Submodule (RingHom.integralScalarSubring ι.iso.toRingHom) M} {x : M} :
    x ∈ ι.restrictIntegers L ↔ x ∈ L :=
  Iff.rfl

/-- A full lattice over the integral scalars of the embedding of `ι` is a full lattice over the
local integers `ι.integers`. -/
instance isFullLattice_restrictIntegers {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ι : PrimePadicIso) (L : Submodule (RingHom.integralScalarSubring ι.iso.toRingHom) V)
    [L.IsFullLattice ℂ] : (ι.restrictIntegers L).IsFullLattice ℂ := by
  let : Algebra ι.integers (RingHom.integralScalarSubring ι.iso.toRingHom) :=
    (Subring.inclusion ι.integers_eq_integralScalarSubring.le).toAlgebra
  have : IsScalarTower ι.integers (RingHom.integralScalarSubring ι.iso.toRingHom) V :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have h : ι.restrictIntegers L = L.restrictScalars ι.integers := by
    ext x
    rw [mem_restrictIntegers, Submodule.restrictScalars_mem]
  rw [h]
  exact Submodule.IsFullLattice.restrictScalars_of_surjective (A := ι.integers)
    (fun ⟨z, hz⟩ ↦ ⟨⟨z, ι.integers_eq_integralScalarSubring.ge hz⟩, rfl⟩) L

end TauCeti.PrimePadicIso
