/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.NumberTheory.NumberField.Units.Log.Hyperplane

/-!
# Logarithmic lattices of subgroups of units

Let `K` be a number field with `r₁` real and `r₂` complex places. The weighted logarithms
`(mult w · log w(u))_w` of the units `u` of `𝓞 K` lie in the hyperplane of vectors on the infinite
places with coordinate sum zero, and by Dirichlet's unit theorem they form a full lattice there
(`TauCeti.fullUnitLattice`). This file records the logarithmic image of an arbitrary subgroup
`Γ ≤ (𝓞 K)ˣ`, `TauCeti.unitLogLattice Γ`, and shows that when `Γ` has finite index it is again a
full lattice in the sum-zero hyperplane, of rank `r₁ + r₂ − 1 = NumberField.Units.rank K`:
a positive power of every unit lies in `Γ`, so the logarithms of `Γ` span the same real subspace
as those of all units.

Finite-index subgroups of this kind are the congruence units and, more generally, the units of
`𝓞 K` lying in an open subgroup of the finite ideles, together with their totally positive
subgroups; their logarithmic lattices are the lattices by which the archimedean logarithmic space
is divided in the connected components of the arithmetic quotients of `GL₁`.

## Main definitions

* `TauCeti.unitLogLattice`: the logarithmic image of a subgroup of units, as a `ℤ`-submodule of
  the sum-zero hyperplane.

## Main results

* `TauCeti.unitLogLattice_top`: for all units it is `TauCeti.fullUnitLattice`.
* `TauCeti.isZLattice_unitLogLattice`: for a subgroup of finite index it is a full lattice.
* `TauCeti.finrank_unitLogLattice`: its rank is then `NumberField.Units.rank K`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent.
  Math. 211 (2018), §8.2, p. 78.
-/

public noncomputable section

open Module NumberField NumberField.InfinitePlace
open scoped NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- The **logarithmic lattice of a subgroup of units** `Γ ≤ (𝓞 K)ˣ`: the weighted logarithms
`(mult w · log w(u))_w` of the units `u ∈ Γ`, as a `ℤ`-submodule of the hyperplane of vectors on
the infinite places with coordinate sum zero. -/
def unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) :
    Submodule ℤ (singleParityCheckCode ℝ (InfinitePlace K)) :=
  (Γ.toAddSubgroup.map (unitLogEmbedding K)).toIntSubmodule

/-- The logarithmic lattice of `Γ` consists of the logarithmic images of the units in `Γ`. -/
@[simp]
theorem mem_unitLogLattice {Γ : Subgroup (𝓞 K)ˣ}
    {x : singleParityCheckCode ℝ (InfinitePlace K)} :
    x ∈ unitLogLattice Γ ↔ ∃ u ∈ Γ, unitLogEmbedding K (Additive.ofMul u) = x :=
  ⟨fun ⟨u, hu, hx⟩ ↦ ⟨u.toMul, hu, hx⟩, fun ⟨u, hu, hx⟩ ↦ ⟨Additive.ofMul u, hu, hx⟩⟩

/-- The additive subgroup underlying the logarithmic lattice of `Γ` is the image of `Γ` under the
logarithmic embedding. -/
theorem toAddSubgroup_unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) :
    (unitLogLattice Γ).toAddSubgroup = Γ.toAddSubgroup.map (unitLogEmbedding K) :=
  (rfl)

/-- The logarithmic image of a unit of `Γ` lies in the logarithmic lattice of `Γ`. -/
theorem unitLogEmbedding_mem_unitLogLattice {Γ : Subgroup (𝓞 K)ˣ} {u : (𝓞 K)ˣ} (hu : u ∈ Γ) :
    unitLogEmbedding K (Additive.ofMul u) ∈ unitLogLattice Γ :=
  mem_unitLogLattice.2 ⟨u, hu, rfl⟩

/-- The logarithmic lattice is monotone in the subgroup of units. -/
theorem unitLogLattice_mono : Monotone (unitLogLattice (K := K)) := fun _ _ h _ hx ↦
  let ⟨u, hu, hx⟩ := mem_unitLogLattice.1 hx
  mem_unitLogLattice.2 ⟨u, h hu, hx⟩

variable (K) in
/-- The logarithmic lattice of all units is the full unit lattice. -/
@[simp]
theorem unitLogLattice_top : unitLogLattice (⊤ : Subgroup (𝓞 K)ˣ) = fullUnitLattice K := by
  ext x
  simp

/-- The logarithmic lattice of a subgroup of units lies in the full unit lattice. -/
theorem unitLogLattice_le_fullUnitLattice (Γ : Subgroup (𝓞 K)ˣ) :
    unitLogLattice Γ ≤ fullUnitLattice K :=
  unitLogLattice_top K ▸ unitLogLattice_mono le_top

/-- The logarithmic lattice of a subgroup of units is discrete, as a subgroup of the discrete full
unit lattice. -/
instance discreteTopology_unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) :
    DiscreteTopology (unitLogLattice Γ) :=
  DiscreteTopology.of_subset (inferInstance : DiscreteTopology (fullUnitLattice K))
    (unitLogLattice_le_fullUnitLattice Γ)

/-- The logarithmic lattice of a subgroup of finite index in `(𝓞 K)ˣ` has finite index in the full
unit lattice. -/
theorem relIndex_unitLogLattice_ne_zero (Γ : Subgroup (𝓞 K)ˣ) [Γ.FiniteIndex] :
    (unitLogLattice Γ).toAddSubgroup.relIndex (fullUnitLattice K).toAddSubgroup ≠ 0 := by
  -- Both lattices are images under the logarithmic embedding: `fullUnitLattice K` is its range,
  -- and the relative index of the image of `Γ` in that range is the index of its preimage,
  -- which contains `Γ`.
  rw [← unitLogLattice_top, toAddSubgroup_unitLogLattice, toAddSubgroup_unitLogLattice,
    OrderIso.map_top, ← AddMonoidHom.range_eq_map, ← AddSubgroup.index_comap]
  have : Γ.toAddSubgroup.FiniteIndex := Subgroup.finiteIndex_toAddSubgroup_iff.2 ‹_›
  exact (AddSubgroup.finiteIndex_of_le (AddSubgroup.le_comap_map _ _)).index_ne_zero

/-- **A subgroup of finite index in the units has a full logarithmic lattice.** For a subgroup
`Γ ≤ (𝓞 K)ˣ` of finite index, the weighted logarithms of the units of `Γ` form a full lattice in
the hyperplane of vectors on the infinite places with coordinate sum zero. -/
instance isZLattice_unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) [Γ.FiniteIndex] :
    IsZLattice ℝ (unitLogLattice Γ) :=
  IsZLattice.of_relIndex_ne_zero (relIndex_unitLogLattice_ne_zero Γ)

/-- **The logarithmic lattice of a subgroup of finite index has rank `r₁ + r₂ − 1`**, the
dimension of the sum-zero hyperplane on the infinite places. -/
theorem finrank_unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) [Γ.FiniteIndex] :
    finrank ℤ (unitLogLattice Γ) = Units.rank K := by
  rw [ZLattice.rank ℝ, (unitLogCoordinates K).finrank_eq, NumberField.Units.finrank_eq_rank]

end TauCeti
