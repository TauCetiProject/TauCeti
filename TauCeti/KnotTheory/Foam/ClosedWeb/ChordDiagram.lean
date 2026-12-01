/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.ClosedWeb.Planar
public import TauCeti.Combinatorics.PermutationTriple.ChordDiagram

/-!
# Chord certificates for compatible planarity of closed webs

Contract a spanning tree in each component of the effective rotation system of a closed
web. The resulting one-vertex chord diagrams have noncrossing bands exactly when the web
is compatibly planar. The components are those of the interval edges; vertex-free circles
already satisfy the planar test and require no certificates.

The criterion retains the prescribed rotation at every vertex. In particular it distinguishes
the planar theta web from its nonplanar rotation system even though their abstract graphs
agree. A nonplanar web has a component with two interleaved bands after contraction.

This translates the spanning-tree criterion of `TauCeti.SpanningTreeContraction` through the
web's ribbon-graph and permutation-triple comparisons. For the rotation-system interpretation,
see Lando and Zvonkin, *Graphs on Surfaces and Their Applications*, §1.3.
-/

public section

namespace TauCeti.ClosedWeb

open Equiv Equiv.Perm

variable (W : ClosedWeb) {n : ℕ} (ν : W.End ≃ Fin n)

/-- Compatible planarity is certified by a noncrossing spanning-tree contraction in each
interval-edge component. The initial numbering of web ends is arbitrary. -/
theorem isCompatiblyPlanar_iff_forall_exists_noncrossing_contraction :
    W.IsCompatiblyPlanar ↔
      ∀ O : (W.toRibbonGraph.toPermutationTriple ν).MonodromyOrbit,
        ∃ (c : SpanningTreeContraction
            ((W.toRibbonGraph.toPermutationTriple ν).restrictToOrbit O).σ0
            ((W.toRibbonGraph.toPermutationTriple ν).restrictToOrbit O).σ1)
          (e : Fin O.orbit.ncard ≃ Fin O.orbit.ncard),
          e.permCongr c.rotation = finRotate O.orbit.ncard ∧
            (e.permCongr c.matching).IsNoncrossingMatching := by
  have hι := W.involutive_σ1_toPermutationTriple ν
  rw [W.isCompatiblyPlanar_iff_forall_eulerChar_restrictToOrbit ν]
  exact forall_congr' fun O ↦
    PermutationTriple.IsConnected.eulerChar_eq_two_iff_exists_noncrossing_contraction
      ((W.toRibbonGraph.toPermutationTriple ν).isConnected_restrictToOrbit O)
      ((W.toRibbonGraph.toPermutationTriple ν).involutive_σ1_restrictToOrbit O hι)

/-- A web fails the compatible planar test exactly when one of its components has a
spanning-tree contraction with two interleaved bands in cyclic order. -/
theorem not_isCompatiblyPlanar_iff_exists_interleaved_contraction :
    ¬ W.IsCompatiblyPlanar ↔
      ∃ (O : (W.toRibbonGraph.toPermutationTriple ν).MonodromyOrbit)
        (c : SpanningTreeContraction
          ((W.toRibbonGraph.toPermutationTriple ν).restrictToOrbit O).σ0
          ((W.toRibbonGraph.toPermutationTriple ν).restrictToOrbit O).σ1)
        (e : Fin O.orbit.ncard ≃ Fin O.orbit.ncard),
        e.permCongr c.rotation = finRotate O.orbit.ncard ∧
          ∃ a b, a < b ∧ b < (e.permCongr c.matching) a ∧
            (e.permCongr c.matching) a < (e.permCongr c.matching) b := by
  classical
  have hι := W.involutive_σ1_toPermutationTriple ν
  rw [W.isCompatiblyPlanar_iff_forall_eulerChar_restrictToOrbit ν, not_forall]
  constructor
  · rintro ⟨O, hO⟩
    obtain ⟨c⟩ := PermutationTriple.IsConnected.nonempty_spanningTreeContraction
      ((W.toRibbonGraph.toPermutationTriple ν).isConnected_restrictToOrbit O)
      ((W.toRibbonGraph.toPermutationTriple ν).involutive_σ1_restrictToOrbit O hι)
    obtain ⟨e, he⟩ : ∃ e : Fin O.orbit.ncard ≃ Fin O.orbit.ncard,
        e.permCongr c.rotation = finRotate O.orbit.ncard := by
      have h := exists_equiv_permCongr_eq_finRotate c.orbitCount_rotation
      rw [Fintype.card_fin] at h
      exact h
    exact ⟨O, c, e, he, not_isNoncrossingMatching_iff.mp
      (mt (PermutationTriple.eulerChar_eq_two_iff_isNoncrossingMatching c e he).mpr hO)⟩
  · rintro ⟨O, c, e, he, hab⟩
    exact ⟨O, mt (PermutationTriple.eulerChar_eq_two_iff_isNoncrossingMatching c e he).mp
      (not_isNoncrossingMatching_iff.mpr hab)⟩

end TauCeti.ClosedWeb
