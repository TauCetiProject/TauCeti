/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism
import TauCeti.LinearAlgebra.RootSystem.OrbitSum.Orthogonal
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism.Orbit

/-!
# Roots fixed by a diagram symmetry as sums of fixed roots

Let `σ` be a symmetry of the Dynkin diagram of a valid Dynkin type and `ρ` the permutation of the
roots it induces (`TauCeti.DynkinType.diagramRootPerm`). When the nodes of each cycle of `σ` are
pairwise non-adjacent, the roots fixed by `ρ` are the roots of the twisted groups whose root
groups are parametrized by the small field. This file gives a sufficient condition for a root `γ`
fixed by `ρ` to be the sum of two roots fixed by `ρ`, which is the root-system input for placing
the fixed points of the root group of `γ` in a commutator subgroup.

A root `γ` is the sum of the roots `s_β γ = γ + β` and `-β` as soon as `β` is a root with Cartan
pairing `⟨γ, β^∨⟩ = -1`, and all three are fixed by `ρ` when `γ` and `β` are. In a simply laced
type whose symmetry `σ` has pairwise non-adjacent node cycles, every positive root fixed by `ρ` is
the image of a simple root fixed by `σ` under an element of the Weyl group commuting with `σ`
(`TauCeti.DynkinType.exists_weylGroup_comm_and_weylGroupToPerm_simpleIndex_eq_of_isPos`), and such
an element preserves both the set of roots fixed by `ρ` and the Cartan pairing. So a partner `β`
exists for every root fixed by `ρ` once it exists for the simple roots fixed by `σ`. For a node
joined by a simple bond of the Dynkin diagram to a node fixed by `σ`, the simple root of the
latter node is a partner.

In type `Dₙ` with `n ≥ 4` and `σ` of order at most two every node is joined to a node fixed by
`σ` (`TauCeti.DynkinType.exists_apply_eq_and_cartanMatrix_D_eq_neg_one`), and in type `E₆` every
node fixed by `σ` is joined to a node fixed by `σ`
(`TauCeti.DynkinType.exists_apply_eq_and_cartanMatrix_E6_eq_neg_one`). In type `A₃` with the
chain reversal the middle node is fixed and its neighbours are exchanged, and the two positive
roots fixed by `ρ`, namely `α₂` and `α₁ + α₂ + α₃`, are orthogonal: neither is a sum of two fixed
roots.

The first three results below are the cases, for the pinned datum and the automorphism induced by
`σ`, of general statements:
`RootPairing.exists_weylGroup_comm_and_mem_support_of_isPos_of_indexEquiv_eq` and
`RootPairing.exists_indexEquiv_eq_and_pairing_eq_neg_one`, for an automorphism of a simply laced
root system over a linearly ordered field that permutes the simple roots with pairwise orthogonal
simple orbits, and `RootPairing.exists_indexEquiv_eq_and_root_eq_add_of_pairing_eq_neg_one`, for
an automorphism of any root pairing.

## Main results

* `TauCeti.DynkinType.exists_weylGroup_comm_and_weylGroupToPerm_simpleIndex_eq_of_isPos`: in a
  simply laced type whose symmetry `σ` has pairwise non-adjacent node cycles, a positive root fixed
  by `ρ` is the image of the simple root of a node fixed by `σ` under an element of the Weyl group
  commuting with `σ`.
* `TauCeti.DynkinType.exists_diagramRootPerm_eq_and_pairing_eq_neg_one`: in a simply laced type
  whose symmetry `σ` has pairwise non-adjacent node cycles, if every simple root fixed by `σ` has
  Cartan pairing `-1` with some root fixed by `ρ`, then so has every root fixed by `ρ`.
* `TauCeti.DynkinType.exists_diagramRootPerm_eq_and_root_eq_add_of_pairing_eq_neg_one`: a root
  fixed by `ρ` with Cartan pairing `-1` with a root fixed by `ρ` is the sum of two roots fixed by
  `ρ`.
* `TauCeti.DynkinType.exists_diagramRootPerm_eq_and_pairing_simpleIndex_eq_neg_one`: the simple
  root of a node joined by a simple bond to a node fixed by `σ` has such a partner.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
* R. W. Carter, *Simple Groups of Lie Type*, Chapter 13.
-/

public section

namespace TauCeti.DynkinType

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
  (hσ : σ ∈ t.diagramSymmetry)

/-- **A node joined to a fixed node.** If the node `i` is joined by a simple bond of the
Dynkin diagram to a node `j` fixed by the diagram symmetry `σ`, then the simple root of `i` has
Cartan pairing `-1` with a root fixed by the permutation of the roots induced by `σ`. -/
theorem exists_diagramRootPerm_eq_and_pairing_simpleIndex_eq_neg_one {i j : Fin t.rank}
    (hj : σ j = j) (h : t.cartanMatrix i j = -1) :
    ∃ β, t.diagramRootPerm ht hσ β = β ∧
      (t.simplyConnectedRootDatum ht).pairing (t.simpleIndex ht i) β = -1 :=
  ⟨t.simpleIndex ht j, by rw [diagramRootPerm_simpleIndex, hj], by rw [pairing_simpleIndex, h]⟩

variable {γ β : Fin t.numRoots}

/-- **A fixed root at Cartan pairing `-1` with a fixed root is a sum of two fixed roots.** Let
`ρ` be the permutation of the roots induced by a diagram symmetry, and let `γ` and `β` be roots
fixed by `ρ` with `⟨γ, β^∨⟩ = -1`. Then `γ` is the sum of two roots fixed by `ρ`. -/
theorem exists_diagramRootPerm_eq_and_root_eq_add_of_pairing_eq_neg_one
    (hγ : t.diagramRootPerm ht hσ γ = γ) (hβ : t.diagramRootPerm ht hσ β = β)
    (h : (t.simplyConnectedRootDatum ht).pairing γ β = -1) :
    ∃ α β' : Fin t.numRoots, t.diagramRootPerm ht hσ α = α ∧ t.diagramRootPerm ht hσ β' = β' ∧
      (t.simplyConnectedRootDatum ht).root γ =
        (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β' := by
  rw [← diagramAut_indexEquiv] at hγ hβ ⊢
  exact RootPairing.exists_indexEquiv_eq_and_root_eq_add_of_pairing_eq_neg_one hγ hβ h

section NonAdjacentCycles

variable (hs : t.IsSimplyLaced)
  (horth : ∀ i j, σ.SameCycle i j → i ≠ j → t.cartanMatrix i j = 0)
include hs horth

/-- **Positive roots fixed by a diagram symmetry.** Let `σ` be a symmetry of the Dynkin diagram of
a simply laced type whose node cycles are pairwise non-adjacent, and `ρ` the permutation of the
roots it induces. Every positive root fixed by `ρ` is the image of the simple root of a node
fixed by `σ` under an element of the Weyl group commuting with the automorphism of the root system
induced by `σ`. -/
theorem exists_weylGroup_comm_and_weylGroupToPerm_simpleIndex_eq_of_isPos
    (hpos : (t.rationalBase ht).IsPos γ) (hγ : t.diagramRootPerm ht hσ γ = γ) :
    ∃ w : (t.rationalRootSystem ht).weylGroup,
      (w : (t.rationalRootSystem ht).Aut) * rationalDiagramAut ht hσ =
        rationalDiagramAut ht hσ * (w : (t.rationalRootSystem ht).Aut) ∧
      ∃ a, σ a = a ∧ (t.rationalRootSystem ht).weylGroupToPerm w (t.simpleIndex ht a) = γ := by
  rw [← rationalDiagramAut_indexEquiv] at hγ
  obtain ⟨w, hw, i, hi, hfix, rfl⟩ :=
    (t.rationalRootSystem ht).exists_weylGroup_comm_and_mem_support_of_isPos_of_indexEquiv_eq
      (t.rationalBase ht) (rationalDiagramAut ht hσ)
      (((hasCartanType_rationalRootSystem t ht).isSimplyLaced_iff_of_valid ht).mpr hs)
      (fun _ => rationalDiagramAut_indexEquiv_mem_support ht hσ)
      (fun _ hi _ => pairing_rationalRootSystem_eq_zero_of_mem_orbitIndices ht hσ horth hi) hpos hγ
  obtain ⟨a, rfl⟩ := exists_simpleIndex_eq_of_mem_support hi
  rw [rationalDiagramAut_indexEquiv, diagramRootPerm_simpleIndex] at hfix
  exact ⟨w, hw, a, t.simpleIndex_injective ht hfix, rfl⟩

/-- **Roots fixed by a diagram symmetry have fixed partners.** Let `σ` be a symmetry of the
Dynkin diagram of a simply laced type whose node cycles are pairwise non-adjacent, and `ρ` the
permutation of the roots it induces. If the simple root of every node fixed by `σ` has Cartan
pairing `-1` with some root fixed by `ρ`, then every root fixed by `ρ` has Cartan pairing `-1`
with some root fixed by `ρ`. -/
theorem exists_diagramRootPerm_eq_and_pairing_eq_neg_one
    (hnode : ∀ i, σ i = i → ∃ β, t.diagramRootPerm ht hσ β = β ∧
      (t.simplyConnectedRootDatum ht).pairing (t.simpleIndex ht i) β = -1)
    (hγ : t.diagramRootPerm ht hσ γ = γ) :
    ∃ β, t.diagramRootPerm ht hσ β = β ∧ (t.simplyConnectedRootDatum ht).pairing γ β = -1 := by
  rw [← rationalDiagramAut_indexEquiv] at hγ
  obtain ⟨β, hβ, h⟩ :=
    (t.rationalRootSystem ht).exists_indexEquiv_eq_and_pairing_eq_neg_one
      (t.rationalBase ht) (rationalDiagramAut ht hσ)
      (((hasCartanType_rationalRootSystem t ht).isSimplyLaced_iff_of_valid ht).mpr hs)
      (fun _ => rationalDiagramAut_indexEquiv_mem_support ht hσ)
      (fun _ hi _ => pairing_rationalRootSystem_eq_zero_of_mem_orbitIndices ht hσ horth hi)
      (fun i hi hfix => by
        -- A simple root fixed by `ρ` is the simple root of a node fixed by `σ`.
        obtain ⟨a, rfl⟩ := exists_simpleIndex_eq_of_mem_support hi
        rw [rationalDiagramAut_indexEquiv, diagramRootPerm_simpleIndex] at hfix
        obtain ⟨β, hβ, h⟩ := hnode a (t.simpleIndex_injective ht hfix)
        exact ⟨β, by rw [rationalDiagramAut_indexEquiv, hβ],
          by rw [pairing_rationalRootSystem, h, Int.cast_neg, Int.cast_one]⟩) hγ
  rw [rationalDiagramAut_indexEquiv] at hβ
  rw [pairing_rationalRootSystem] at h
  exact ⟨β, hβ, mod_cast h⟩

end NonAdjacentCycles

end TauCeti.DynkinType
