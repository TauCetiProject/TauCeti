/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.DualLattice
public import TauCeti.NumberTheory.LocalField.Lattice
public import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
import TauCeti.LinearAlgebra.Matrix.Dual.Basic

/-!
# Lattices are character-reflexive

Let `K` be a nonarchimedean local field, `ψ` a nontrivial additive character of `K` which is
trivial on a neighbourhood of `0`, and `B` a nondegenerate bilinear form on a finite-dimensional
`K`-vector space `V` with its module topology. Every `𝒪[K]`-lattice `L` of `V` is
character-reflexive for the pairing `(x, y) ↦ ψ (B x y)` (`AddSubgroup.IsCharacterReflexive`):
`L` and its dual lattice `L^∨ = L.characterAnnihilator ψ B` are compact open subgroups, and `L` is
the annihilator of `L^∨`. Since lattices exist inside every neighbourhood of `0` and around every
compact set, and dual lattices of lattices are lattices again, `B` has enough character-reflexive
subgroups (`LinearMap.HasCharacterReflexiveSubgroups`). This is the duality input of the smooth
Stone–von Neumann theorem for the Heisenberg group of `V × V`.

## Main results

* `Submodule.IsFullLattice.isCharacterReflexive`: a lattice is character-reflexive.
* `LinearMap.BilinForm.Nondegenerate.hasCharacterReflexiveSubgroups`: a nondegenerate form has
  enough character-reflexive subgroups.
* `LinearMap.BilinForm.Nondegenerate.isAveragingPairing`: if the values of `ψ` other than `1` differ
  from `1` by units of a ring, a nondegenerate form is adapted to averaging
  (`LinearMap.IsAveragingPairing`), and `TauCeti.isAveragingPairing_dotProductBilin`: the case of
  the dot product on `ι → K`.

## References

* A. Weil, *Basic Number Theory*, Chapter II, §5.
-/

public section

open Filter Topology ValuativeRel

variable {K V M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
  [IsModuleTopology K V] [CommMonoid M] {ψ : AddChar K M} {B : LinearMap.BilinForm K V}

namespace Submodule

/-- **Lattices are character-reflexive.** For a nondegenerate form `B` and a nontrivial character
`ψ` trivial near `0`, an `𝒪[K]`-lattice `L` and its dual lattice are compact open, and `L` is the
annihilator of its dual lattice. -/
theorem IsFullLattice.isCharacterReflexive (h0 : {x | ψ x = 1} ∈ 𝓝 (0 : K)) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (L : Submodule 𝒪[K] V) [L.IsFullLattice K] :
    L.toAddSubgroup.IsCharacterReflexive ψ B := by
  have := isFullLattice_characterAnnihilator h0 h1 hB L
  refine ⟨IsFullLattice.isCompact L, IsFullLattice.isOpen L, ?_, ?_, ?_⟩
  · rw [← toAddSubgroup_characterAnnihilator, coe_toAddSubgroup]
    exact IsFullLattice.isCompact _
  · rw [← toAddSubgroup_characterAnnihilator, coe_toAddSubgroup]
    exact IsFullLattice.isOpen _
  · rw [← toAddSubgroup_characterAnnihilator, ← toAddSubgroup_characterAnnihilator]
    exact congrArg toAddSubgroup (characterAnnihilator_characterAnnihilator_flip h0 h1 hB L)

end Submodule

namespace LinearMap.BilinForm

/-- **A nondegenerate form has enough character-reflexive subgroups.** Over a nonarchimedean
local field, for a nontrivial character `ψ` trivial near `0`, lattices and their dual lattices
are character-reflexive, form neighbourhood bases of `0`, and exhaust the compact sets. -/
theorem Nondegenerate.hasCharacterReflexiveSubgroups [FiniteDimensional K V]
    (hB : B.Nondegenerate) (h0 : {x | ψ x = 1} ∈ 𝓝 (0 : K)) (h1 : ψ ≠ 1) :
    B.HasCharacterReflexiveSubgroups ψ := by
  -- The dual lattice of `L` for `B.flip` is character-reflexive, with annihilator `L` for `B`.
  have key (L : Submodule 𝒪[K] V) [L.IsFullLattice K] :
      (L.characterAnnihilator ψ B.flip).toAddSubgroup.IsCharacterReflexive ψ B ∧
        ((L.characterAnnihilator ψ B.flip).toAddSubgroup.characterAnnihilator ψ B : Set V) = L := by
    have := Submodule.isFullLattice_characterAnnihilator h0 h1 hB.flip L
    refine ⟨Submodule.IsFullLattice.isCharacterReflexive h0 h1 hB _, ?_⟩
    rw [← Submodule.toAddSubgroup_characterAnnihilator,
      Submodule.characterAnnihilator_flip_characterAnnihilator h0 h1 hB L,
      Submodule.coe_toAddSubgroup]
  refine ⟨fun hN ↦ ?_, fun hN ↦ ?_, fun hK ↦ ?_⟩
  · obtain ⟨L, hL, hLN⟩ := Submodule.exists_isFullLattice_subset_of_mem_nhds (E := K) hN
    exact ⟨L.toAddSubgroup, Submodule.IsFullLattice.isCharacterReflexive h0 h1 hB L, hLN⟩
  · obtain ⟨L, hL, hLN⟩ := Submodule.exists_isFullLattice_subset_of_mem_nhds (E := K) hN
    exact ⟨_, (key L).1, (key L).2.subset.trans hLN⟩
  · obtain ⟨L, hL, hKL⟩ := Submodule.exists_isFullLattice_superset_of_isCompact (E := K) hK
    exact ⟨_, (key L).1, hKL.trans (key L).2.symm.subset⟩

end LinearMap.BilinForm

/-! ### Averaging against characters -/

/-- A nondegenerate form on a finite-dimensional vector space over a nonarchimedean local field and
a nontrivial locally constant character, whose values other than `1` differ from `1` by units, are
adapted to averaging. -/
theorem LinearMap.BilinForm.Nondegenerate.isAveragingPairing {F V A : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V] [CommRing A]
    {ψ : AddChar F Aˣ} {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate)
    (h0 : {x | ψ x = 1} ∈ 𝓝 (0 : F)) (h1 : ψ ≠ 1) (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1)) :
    B.IsAveragingPairing ψ where
  hasCharacterReflexiveSubgroups := hB.hasCharacterReflexiveSubgroups h0 h1
  setOf_apply_eq_one_mem_nhds x :=
    ((IsModuleTopology.continuous_of_linearMap (B x)).tendsto' 0 0 (map_zero _)) h0
  isUnit_sub_one := hψ

/-- The dot product on a finite-dimensional coordinate space over a nonarchimedean local field is
adapted to averaging, for a nontrivial locally constant character whose values other than `1` differ
from `1` by units. -/
theorem TauCeti.isAveragingPairing_dotProductBilin {F ι A : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype ι] [CommRing A]
    {ψ : AddChar F Aˣ} (h0 : {x | ψ x = 1} ∈ 𝓝 (0 : F)) (h1 : ψ ≠ 1)
    (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1)) :
    (dotProductBilin F F : (ι → F) →ₗ[F] (ι → F) →ₗ[F] F).IsAveragingPairing ψ := by
  classical
  exact LinearMap.BilinForm.Nondegenerate.isAveragingPairing
    (TauCeti.dotProductBilin_isPerfPair F ι).nondegenerate h0 h1 hψ
