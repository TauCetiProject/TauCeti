/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Continuous
import Mathlib.Order.Filter.Finite

/-!
# Gluing a chain of breaks one break at a time

The gluing theorems for broken Morse trajectories glue one break at a time: a point `y` of a
moduli space `S d`, preceded by a trajectory from `c` to `d` through a point `z`, is approximated
by points of `S c` near `y` whose orbits pass near `z`. Iterating this along a chain
`x 0, …, x k` glues a configuration broken `k` times. The tail, from `x 1`, is glued first,
through the interiors of the neighbourhoods; a point close enough to the result passes through the
same neighbourhoods at the same times, since the flows at fixed times are continuous, so the first
break is glued to it inside that set (`TauCeti.exists_mem_forall_mem_of_chain`).

This induction only involves the topology, and serves alike the Morse–Smale pairs of
`TauCeti.Geometry.Manifold.Morse.Gluing.Pair` and the Morse–Smale maps of
`TauCeti.Geometry.Manifold.Morse.Gluing.Map`, at the source and at the target.

## Main results

* `TauCeti.inter_iInter_preimage_mem_nhds`: points close enough to `w` lie in a neighbourhood `U`
  of `w` and are carried by finitely many maps continuous at `w` into neighbourhoods of the images.
* `TauCeti.exists_mem_forall_mem_of_chain`: gluing one break at a time glues a chain of breaks.
-/

public section

open Set Topology

namespace TauCeti

/-- Points close enough to `w` lie in the neighbourhood `U` of `w` and are carried by each of
finitely many maps `g j`, continuous at `w`, into the neighbourhood `N j` of `g j w`. -/
theorem inter_iInter_preimage_mem_nhds {α ι : Type*} {β : ι → Type*} [TopologicalSpace α]
    [∀ j, TopologicalSpace (β j)] [Finite ι] {g : ∀ j, α → β j} {w : α}
    (hg : ∀ j, ContinuousAt (g j) w) {U : Set α} {N : ∀ j, Set (β j)} (hU : U ∈ 𝓝 w)
    (hN : ∀ j, N j ∈ 𝓝 (g j w)) : U ∩ ⋂ j, g j ⁻¹' N j ∈ 𝓝 w :=
  Filter.inter_mem hU <| Filter.iInter_mem.2 fun j ↦ (hg j).preimage_mem_nhds (hN j)

/-- **Gluing a chain of breaks one break at a time.** Let `S c` be sets of points indexed by
`c : γ`, `R c d z` a relation saying that `z` lies on a trajectory from `c` to `d`, and `g s` maps
continuous for every time `s`. Suppose a single break glues: whenever `R c d z` and `y ∈ S d`, for
all neighbourhoods `N` of `z` and `U` of `y` some point `w` of `S c` lies in `U` and `g s w ∈ N`
for some time `s`. Then a chain glues: for a chain `x 0, …, x k` with `R (x j) (x (j + 1)) (z j)`
for each `j` and `y ∈ S (x k)`, and all neighbourhoods `N j` of the `z j` and `U` of `y`, some
point `w` of `S (x 0)` lies in `U` and `g (s j) w ∈ N j` for some times `s j`. -/
theorem exists_mem_forall_mem_of_chain {γ τ α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {S : γ → Set α} {R : γ → γ → β → Prop} {g : τ → α → β}
    (hg : ∀ s, Continuous (g s))
    (hglue : ∀ ⦃c d : γ⦄ ⦃z : β⦄ ⦃y : α⦄, R c d z → y ∈ S d → ∀ ⦃N : Set β⦄ ⦃U : Set α⦄,
      N ∈ 𝓝 z → U ∈ 𝓝 y → ∃ w ∈ S c, w ∈ U ∧ ∃ s, g s w ∈ N)
    {k : ℕ} {x : Fin (k + 1) → γ} {z : Fin k → β} (hz : ∀ j, R (x j.castSucc) (x j.succ) (z j))
    {y : α} (hy : y ∈ S (x (Fin.last k))) {N : Fin k → Set β} (hN : ∀ j, N j ∈ 𝓝 (z j))
    {U : Set α} (hU : U ∈ 𝓝 y) :
    ∃ w ∈ S (x 0), w ∈ U ∧ ∃ s : Fin k → τ, ∀ j, g (s j) w ∈ N j := by
  induction k generalizing y U with
  | zero => exact ⟨y, hy, mem_of_mem_nhds hU, Fin.elim0, fun j ↦ j.elim0⟩
  | succ k ih =>
    -- Glue the tail `z 1, …, z (k + 1)`, from `x 1`, to `y`, through the interiors of the
    -- neighbourhoods.
    obtain ⟨w', hw', hw'U, s', hs'⟩ := ih (x := fun j ↦ x j.succ) (z := fun j ↦ z j.succ)
      (N := fun j ↦ interior (N j.succ)) (fun j ↦ by simpa using hz j.succ) (by simpa using hy)
      (fun j ↦ interior_mem_nhds.2 (hN j.succ)) (interior_mem_nhds.2 hU)
    -- Points close enough to `w'` lie in `U` and pass through the same neighbourhoods at the same
    -- times.
    have hO := inter_iInter_preimage_mem_nhds (g := fun j ↦ g (s' j)) (N := fun j ↦ N j.succ)
      (fun j ↦ (hg (s' j)).continuousAt) (mem_interior_iff_mem_nhds.1 hw'U)
      fun j ↦ mem_interior_iff_mem_nhds.1 (hs' j)
    -- Glue the first break `z 0` to `w'` at `x 1`.
    obtain ⟨w, hw, hwO, σ, hσ⟩ := hglue (hz 0) hw' (hN 0) hO
    refine ⟨w, by simpa using hw, hwO.1, Fin.cases σ s', fun j ↦ ?_⟩
    induction j using Fin.cases with
    | zero => simpa using hσ
    | succ j => simpa using mem_iInter.1 hwO.2 j

end TauCeti
