/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
public import TauCeti.Combinatorics.RibbonGraph.Contraction

/-!
# Chord certificates for permutation triples

A permutation triple whose second permutation is an involution describes a ribbon graph:
the first permutation rotates the darts around vertices, and the second pairs edge ends.
Contracting a spanning tree in a connected component gives a one-vertex chord diagram.
Its bands are noncrossing exactly when that component has Euler characteristic two.

The existential characterization supplies finite certificates without requiring a chosen
spanning tree or numbering as part of a graph. The criterion for a specified contraction
shows that its truth is independent of those choices. Orbit restriction retains the edge
involution, so the certificates also apply componentwise to disconnected graphs.

The construction uses `TauCeti.SpanningTreeContraction` and its noninterleaving criterion,
following Lando and Zvonkin, *Graphs on Surfaces and Their Applications*, §1.3.
-/

public section

namespace TauCeti.PermutationTriple

open Equiv Equiv.Perm

variable {n : ℕ} {t : PermutationTriple n}

/-- A connected ribbon-graph triple admits a spanning-tree contraction. -/
theorem IsConnected.nonempty_spanningTreeContraction (ht : t.IsConnected)
    (hι : Function.Involutive t.σ1) : Nonempty (SpanningTreeContraction t.σ0 t.σ1) := by
  have : NeZero n := ⟨ht.ne_zero⟩
  have hconn := ht.isPretransitive
  rw [← closure_pair_eq_monodromyGroup] at hconn
  exact TauCeti.nonempty_spanningTreeContraction hι hconn

/-- In any cyclic numbering of a spanning-tree contraction, noncrossing bands characterize
Euler characteristic two. No connectedness assumption is needed once the contraction exists. -/
theorem eulerChar_eq_two_iff_isNoncrossingMatching
    (c : SpanningTreeContraction t.σ0 t.σ1) {m : ℕ} (e : Fin n ≃ Fin m)
    (he : e.permCongr c.rotation = finRotate m) :
    t.eulerChar = 2 ↔ (e.permCongr c.matching).IsNoncrossingMatching := by
  have hmn : m = n := by simpa using (Fintype.card_congr e).symm
  rw [c.isNoncrossingMatching_permCongr_matching_iff e he,
    t.σ1_mul_σ0_eq_σinf_inv, orbitCount_inv, eulerChar_def]
  omega

/-- A connected ribbon-graph triple has Euler characteristic two exactly when some
spanning-tree contraction has noncrossing bands in a cyclic numbering. -/
theorem IsConnected.eulerChar_eq_two_iff_exists_noncrossing_contraction
    (ht : t.IsConnected) (hι : Function.Involutive t.σ1) :
    t.eulerChar = 2 ↔ ∃ (c : SpanningTreeContraction t.σ0 t.σ1) (e : Fin n ≃ Fin n),
      e.permCongr c.rotation = finRotate n ∧
        (e.permCongr c.matching).IsNoncrossingMatching := by
  constructor
  · intro hχ
    obtain ⟨c⟩ := ht.nonempty_spanningTreeContraction hι
    obtain ⟨e, he⟩ : ∃ e : Fin n ≃ Fin n, e.permCongr c.rotation = finRotate n := by
      have h := exists_equiv_permCongr_eq_finRotate c.orbitCount_rotation
      rw [Fintype.card_fin] at h
      exact h
    exact ⟨c, e, he, (eulerChar_eq_two_iff_isNoncrossingMatching c e he).mp hχ⟩
  · rintro ⟨c, e, he, hc⟩
    exact (eulerChar_eq_two_iff_isNoncrossingMatching c e he).mpr hc

end TauCeti.PermutationTriple
