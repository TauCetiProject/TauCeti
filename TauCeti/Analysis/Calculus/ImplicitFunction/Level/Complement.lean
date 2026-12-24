/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Analysis.Calculus.ImplicitFunction.Level.Sectors
import TauCeti.Topology.Connected.FiniteComponents
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.OpenPartialHomeomorph.PathConnectedCover

/-!
# Complementary components of regular and transverse levels

An open partial homeomorphism to a real Banach space transports the path-connected sector
cover to a topological space, giving a local finite bound on complementary components. A compact set
locally defined in such charts by a regular level or two transverse levels has
finitely many complementary components if the frontier of every component meets
the set.

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`): the regular and transverse
chart-neighborhood constructions in `ChartLevel.Neighborhood`, combined here with global
region finiteness.
-/

public section

open Set
open scoped Topology

universe u

variable {M : Type u} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace OpenPartialHomeomorph

/-- If a chart to a real Banach space locally identifies a set
with a regular level, arbitrarily small neighborhoods have finitely many
components in the complement of the set. -/
theorem exists_finite_connectedComponents_sdiff_of_regular_level
    (c : OpenPartialHomeomorph M E)
    {p : M} (hp : p ∈ c.source)
    {f : E → ℝ} {a : E →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f a (c p)) (ha : a ≠ 0)
    {A s : Set M} {N : Set E}
    (hN : N ∈ 𝓝 (c p))
    (hlocal : ∀ z ∈ N ∩ c.target, c.symm z ∈ A ↔ f z = f (c p))
    (hs : s ∈ 𝓝 p) :
    ∃ Z : Set M, IsOpen Z ∧ p ∈ Z ∧ Z ⊆ s ∧
      Finite (ConnectedComponents ((Z \ A) : Set M)) := by
  obtain ⟨Z, U, hZ, hpZ, hZs, hU, _, hcover⟩ :=
    c.exists_isOpen_isPathConnected_cover_sdiff hp hs (B := {z | f z = f (c p)}) hN
      (fun z hz ↦ by simpa only [mem_ofPred_eq] using hlocal z hz)
      (fun _ ht ↦ hf.exists_isOpen_isPathConnected_cover_sdiff_of_regular_level ha ht)
  exact ⟨Z, hZ, hpZ, hZs, TauCeti.finite_connectedComponents_of_isPreconnected_of_iUnion_eq U
    (fun i ↦ (hU i).2.isConnected.isPreconnected) hcover⟩

/-- If a chart to a real Banach space locally identifies a set
with the union of two transverse levels, arbitrarily small neighborhoods have
finitely many components in the complement of the set. -/
theorem exists_finite_connectedComponents_sdiff_of_transverse_levels
    (c : OpenPartialHomeomorph M E)
    {p : M} (hp : p ∈ c.source)
    {f g : E → ℝ} {v : E} {a b : E →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f a (c p)) (hg : HasStrictFDerivAt g b (c p))
    (ha : a ≠ 0) (hav : a v = 0) (hbv : b v ≠ 0)
    {A s : Set M} {N : Set E}
    (hN : N ∈ 𝓝 (c p))
    (hlocal : ∀ z ∈ N ∩ c.target, c.symm z ∈ A ↔ f z = f (c p) ∨ g z = g (c p))
    (hs : s ∈ 𝓝 p) :
    ∃ Z : Set M, IsOpen Z ∧ p ∈ Z ∧ Z ⊆ s ∧
      Finite (ConnectedComponents ((Z \ A) : Set M)) := by
  obtain ⟨Z, U, hZ, hpZ, hZs, hU, _, hcover⟩ :=
    c.exists_isOpen_isPathConnected_cover_sdiff hp hs
      (B := {z | f z = f (c p)} ∪ {z | g z = g (c p)}) hN
      (fun z hz ↦ by simpa only [mem_union, mem_ofPred_eq] using hlocal z hz)
      (fun _ ht ↦
        hf.exists_isOpen_isPathConnected_cover_sdiff_of_transverse_levels hg ha hav hbv ht)
  exact ⟨Z, hZ, hpZ, hZs, TauCeti.finite_connectedComponents_of_isPreconnected_of_iUnion_eq U
    (fun i ↦ (hU i).2.isConnected.isPreconnected) hcover⟩

end OpenPartialHomeomorph

namespace IsCompact

/-- A compact set locally described in Banach space charts by regular levels or two transverse
levels has finitely many complementary components if each such component has frontier
meeting the set. -/
theorem finite_connectedComponents_compl_of_chart_levels
    {A : Set M}
    (hA : IsCompact A)
    (hfront : ∀ x ∈ Aᶜ, (frontier (connectedComponentIn Aᶜ x) ∩ A).Nonempty)
    (hloc : ∀ p ∈ A, ∃ (c : OpenPartialHomeomorph M E)
      (N : Set E) (f : E → ℝ) (a : E →L[ℝ] ℝ),
      p ∈ c.source ∧ N ∈ 𝓝 (c p) ∧ HasStrictFDerivAt f a (c p) ∧ a ≠ 0 ∧
      ((∀ z ∈ N ∩ c.target, c.symm z ∈ A ↔ f z = f (c p)) ∨
        ∃ (g : E → ℝ) (b : E →L[ℝ] ℝ) (v : E),
          HasStrictFDerivAt g b (c p) ∧ a v = 0 ∧ b v ≠ 0 ∧
          ∀ z ∈ N ∩ c.target, c.symm z ∈ A ↔ f z = f (c p) ∨ g z = g (c p))) :
    Finite (ConnectedComponents (Aᶜ : Set M)) := by
  apply hA.finite_connectedComponents_compl_of_finite_connectedComponents_nhds hfront
  intro p hp
  obtain ⟨c, N, f, a, hc, hN, hf, ha, hregular | ⟨g, b, v, hg, hav, hbv, hcross⟩⟩ := hloc p hp
  · obtain ⟨Z, hZ, hpZ, _, hfinite⟩ :=
      c.exists_finite_connectedComponents_sdiff_of_regular_level
        hc hf ha hN hregular (s := univ) Filter.univ_mem
    exact ⟨Z, hZ.mem_nhds hpZ, hfinite⟩
  · obtain ⟨Z, hZ, hpZ, _, hfinite⟩ :=
      c.exists_finite_connectedComponents_sdiff_of_transverse_levels
        hc hf hg ha hav hbv hN hcross (s := univ) Filter.univ_mem
    exact ⟨Z, hZ.mem_nhds hpZ, hfinite⟩

end IsCompact
