/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import TauCeti.Combinatorics.Network.Ear.Basic
import TauCeti.Combinatorics.Network.Ear.StrongConnectivity

/-!
# Extending subnetworks by directed ears

Every nonempty proper subnetwork of a strongly connected arrow family admits a directed open or
closed ear. If the subnetwork omits a vertex, some arrow leaves its vertex set; if it contains
every vertex but omits an arrow, that arrow leaves a vertex of it. Either way strong connectivity
returns from the target of that arrow to its source, so some ear traverses it
(`TauCeti.Network.Ear.exists_mem_toSubnetwork_arrowSet`), and adjoining an ear strictly enlarges
the subnetwork (`TauCeti.Network.Ear.lt_adjoin`).

This extension step does not require finiteness. Finiteness is needed only when the step is
iterated to construct a finite ear decomposition.

## References

* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, Section 5.3.
-/

public section

namespace TauCeti

universe u v w

variable {K : Type w} {V : Type u} [LE K] {N : Network K V}

namespace Network

/-- Every nonempty proper subnetwork of a strongly connected arrow family can be strictly
extended by adjoining one directed open or closed ear. -/
theorem _root_.Quiver.IsStronglyConnected.exists_ear_of_lt_top
    (hN : @Quiver.IsStronglyConnected V ⟨N.Hom⟩) {S : N.Subnetwork}
    (hS : S.vertexSet.Nonempty) (hproper : S < ⊤) : ∃ P : N.Ear S, S < P.adjoin := by
  -- Some arrow leaves a vertex of `S` and is not in `S`. An ear traverses it, returning to `S`
  -- along a walk back to its source, and adjoining any ear strictly enlarges `S`.
  suffices h : ∃ (x y : V) (e : N.Hom x y), x ∈ S.vertexSet ∧ ⟨x, y, e⟩ ∉ S.arrowSet by
    obtain ⟨x, y, e, hx, he⟩ := h
    obtain ⟨r⟩ := hN y x
    obtain ⟨P, -⟩ := Ear.exists_mem_toSubnetwork_arrowSet e hx he hx r
    exact ⟨P, P.lt_adjoin⟩
  by_cases hV : S.vertexSet = Set.univ
  · have hA : S.arrowSet ≠ Set.univ := fun hA ↦
      hproper.ne (Subnetwork.ext (hV.trans Subnetwork.vertexSet_top.symm)
        (hA.trans Subnetwork.arrowSet_top.symm))
    obtain ⟨⟨x, y, e⟩, he⟩ := (Set.ne_univ_iff_exists_notMem S.arrowSet).1 hA
    exact ⟨x, y, e, hV.symm ▸ Set.mem_univ x, he⟩
  · obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem S.vertexSet).1 hV
    obtain ⟨s, hs⟩ := hS
    obtain ⟨p⟩ := hN s z
    obtain ⟨x, y, e, -, hx, hy⟩ :=
      ArrowWalk.exists_mem_arrows_source_mem_target_notMem (Q := N.Hom) p hs hz
    exact ⟨x, y, e, hx, fun heS ↦ hy (S.target_mem _ heS)⟩

end Network

end TauCeti
