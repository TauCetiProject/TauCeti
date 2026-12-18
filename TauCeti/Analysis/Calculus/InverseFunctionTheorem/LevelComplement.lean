/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.LevelSectors
import TauCeti.Topology.Connected.FiniteComponents
import TauCeti.Topology.OpenPartialHomeomorph.FiniteComponents

/-!
# Surface neighborhoods of regular and transverse level curves

Planar neighborhoods with finitely many complementary components transfer
through surface charts. Local defining equations suffice because the
neighborhoods can be chosen inside their domains of validity.

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`): the regular and transverse
chart-neighborhood constructions in `ChartLevel.Neighborhood`, combined here with global
region finiteness.
-/

public section


open Set
open scoped ContDiff Topology

namespace TauCeti

universe u

variable {n : WithTop ℕ∞} {M : Type u} [TopologicalSpace M]

/-- A surface set locally defined by one regular planar level has arbitrarily
small neighborhoods with finitely many complementary components. -/
theorem exists_finite_connectedComponents_sdiff_of_chart_regular_level
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {p : M} (hp : p ∈ c.source)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : n ≠ 0) (hf : ContDiffAt ℝ n f (c p)) (hdf : fderiv ℝ f (c p) ≠ 0)
    {A s : Set M} {N : Set (EuclideanSpace ℝ (Fin 2))}
    (hN : N ∈ 𝓝 (c p))
    (hlocal : ∀ z ∈ N, c.symm z ∈ A ↔ f z = f (c p))
    (hs : s ∈ 𝓝 p) :
    ∃ Z : Set M, IsOpen Z ∧ p ∈ Z ∧ Z ⊆ s ∧
      Finite (ConnectedComponents ((Z \ A) : Set M)) := by
  exact c.exists_finite_connectedComponents_sdiff hp hN hlocal hs
    (fun _ hs' => TauCeti.exists_finite_connectedComponents_sdiff_of_regular_level hn hf hdf hs')

/-- A surface set locally defined by two transverse planar levels has
arbitrarily small neighborhoods with finitely many complementary components. -/
theorem exists_finite_connectedComponents_sdiff_of_chart_transverse_levels
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {p : M} (hp : p ∈ c.source)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hn : n ≠ 0) (hf : ContDiffAt ℝ n f (c p)) (hg : ContDiffAt ℝ n g (c p))
    (hdf : fderiv ℝ f (c p) ≠ 0)
    (hvf : fderiv ℝ f (c p) v = 0) (hvg : fderiv ℝ g (c p) v ≠ 0)
    {A s : Set M} {N : Set (EuclideanSpace ℝ (Fin 2))}
    (hN : N ∈ 𝓝 (c p))
    (hlocal : ∀ z ∈ N, c.symm z ∈ A ↔ f z = f (c p) ∨ g z = g (c p))
    (hs : s ∈ 𝓝 p) :
    ∃ Z : Set M, IsOpen Z ∧ p ∈ Z ∧ Z ⊆ s ∧
      Finite (ConnectedComponents ((Z \ A) : Set M)) := by
  exact c.exists_finite_connectedComponents_sdiff hp hN hlocal hs
    (fun _ hs' => TauCeti.exists_finite_connectedComponents_sdiff_of_transverse_levels
      hn hf hg hdf hvf hvg hs')

/-- A compact set locally described in planar charts by regular levels or two transverse
levels has finitely many complementary components if each such component has frontier
meeting the set. -/
theorem finite_connectedComponents_compl_of_chart_levels {A : Set M}
    (hA : IsCompact A)
    (hfront : ∀ x ∈ Aᶜ, (frontier (connectedComponentIn Aᶜ x) ∩ A).Nonempty)
    (hloc : ∀ p ∈ A, ∃ (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
      (N : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      p ∈ c.source ∧ N ∈ 𝓝 (c p) ∧ ContDiffAt ℝ 1 f (c p) ∧
      fderiv ℝ f (c p) ≠ 0 ∧
      ((∀ z ∈ N, c.symm z ∈ A ↔ f z = f (c p)) ∨
        ∃ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (v : EuclideanSpace ℝ (Fin 2)),
          ContDiffAt ℝ 1 g (c p) ∧ fderiv ℝ f (c p) v = 0 ∧
          fderiv ℝ g (c p) v ≠ 0 ∧
          ∀ z ∈ N, c.symm z ∈ A ↔ f z = f (c p) ∨ g z = g (c p))) :
    Finite (ConnectedComponents (Aᶜ : Set M)) := by
  apply finite_connectedComponents_compl_of_isCompact_of_finite_connectedComponents_nhds hA hfront
  intro p hp
  obtain ⟨c, N, f, hc, hN, hf, hdf, hregular | ⟨g, v, hg, hvf, hvg, hcross⟩⟩ := hloc p hp
  · obtain ⟨Z, hZ, hpZ, _, hfinite⟩ :=
      exists_finite_connectedComponents_sdiff_of_chart_regular_level
      c hc (by simp) hf hdf hN hregular (s := univ) Filter.univ_mem
    exact ⟨Z, hZ, hpZ, hfinite⟩
  · obtain ⟨Z, hZ, hpZ, _, hfinite⟩ :=
      exists_finite_connectedComponents_sdiff_of_chart_transverse_levels
      c hc (by simp) hf hg hdf hvf hvg hN hcross (s := univ) Filter.univ_mem
    exact ⟨Z, hZ, hpZ, hfinite⟩

end TauCeti
