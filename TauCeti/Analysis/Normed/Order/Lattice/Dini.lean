/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Order.Lattice.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Order.Module

/-!
# Dini's theorem in normed lattices

In a real normed lattice, a monotone or antitone net that converges weakly converges in norm to the
same limit. By Mazur's theorem the weak limit `x` of an antitone net `u` is a norm limit of convex
combinations of its terms. Such a combination `y` lies above some term `u i`, and `x ≤ u j ≤ y` for
every later `j`, so solidity of the norm gives `‖u j - x‖ ≤ ‖y - x‖`.

## Main results

* `Antitone.tendsto_of_tendsto_toWeakSpace`: weakly convergent antitone nets converge in norm.
* `Monotone.tendsto_of_tendsto_toWeakSpace`: weakly convergent monotone nets converge in norm.

## References

* P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991, Proposition 1.4.1.
* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Lemma 2.4.
  <https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77>
* P. van den Bosch, the corresponding Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/Dini.lean>
-/

public section

open Filter Set Topology

variable {E ι : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E] [Preorder ι]

/-- **Dini's theorem** in a normed lattice: an antitone net that converges weakly to `x` converges
to `x` in norm. -/
theorem Antitone.tendsto_of_tendsto_toWeakSpace {u : ι → E} {x : E} (hu : Antitone u)
    (h : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto u atTop (𝓝 x) := by
  -- If `ι` is empty or not directed, then `atTop` is the trivial filter.
  obtain hbot | hne := (atTop : Filter ι).eq_or_neBot
  · exact hbot ▸ tendsto_bot
  obtain ⟨_, _⟩ := atTop_neBot_iff.1 hne
  have : PosSMulMono ℝ E := .of_closedIciTopology
  -- By Mazur's theorem, `x` lies in every closed convex set that contains the net eventually.
  have hmem {s : Set E} (hs : Convex ℝ s) (hus : ∀ᶠ i in atTop, u i ∈ s) : x ∈ closure s := by
    have hx := mem_closure_of_tendsto h (hus.mono fun i hi ↦ mem_image_of_mem (toWeakSpace ℝ E) hi)
    rwa [← hs.toWeakSpace_closure ℝ, (toWeakSpace ℝ E).injective.mem_set_image] at hx
  have hxu (i : ι) : x ≤ u i :=
    isClosed_Iic.closure_subset <|
      hmem (convex_Iic (u i)) ((eventually_ge_atTop i).mono fun _ hj ↦ hu hj)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hx : x ∈ closure (convexHull ℝ (range u)) :=
    hmem (convex_convexHull ℝ _) (.of_forall fun i ↦ subset_convexHull ℝ _ (mem_range_self i))
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
  -- A convex combination of terms of the net lies above some term.
  obtain ⟨i, hi⟩ : ∃ i, u i ≤ y := by
    have hconv : Convex ℝ {z | ∃ i, u i ≤ z} := by
      rintro a ⟨i, hi⟩ b ⟨j, hj⟩ s t hs ht hst
      obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
      exact ⟨k, convex_Ici (u k) ((hu hik).trans hi) ((hu hjk).trans hj) hs ht hst⟩
    have hsub : range u ⊆ {z | ∃ i, u i ≤ z} := range_subset_iff.2 fun i ↦ ⟨i, le_rfl⟩
    exact convexHull_min hsub hconv hy
  rw [dist_comm, dist_eq_norm] at hxy
  filter_upwards [eventually_ge_atTop i] with j hj
  rw [dist_eq_norm]
  exact (TauCeti.norm_le_norm_of_le_of_nonneg (sub_le_sub_right ((hu hj).trans hi) x)
    (sub_nonneg.2 (hxu j))).trans_lt hxy

/-- **Dini's theorem** in a normed lattice: a monotone net that converges weakly to `x` converges
to `x` in norm. -/
theorem Monotone.tendsto_of_tendsto_toWeakSpace {u : ι → E} {x : E} (hu : Monotone u)
    (h : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto u atTop (𝓝 x) := by
  have hneg : Tendsto (fun i ↦ toWeakSpace ℝ E (-u i)) atTop (𝓝 (toWeakSpace ℝ E (-x))) := by
    simpa only [map_neg] using h.neg
  simpa only [neg_neg] using (hu.neg.tendsto_of_tendsto_toWeakSpace hneg).neg
