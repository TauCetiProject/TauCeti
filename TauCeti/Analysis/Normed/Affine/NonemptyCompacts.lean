/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The dimension of the affine hull of a compact set is lower semicontinuous

In a finite-dimensional real normed space the dimension of the affine hull of a nonempty compact
set, `finrank ℝ (vectorSpan ℝ K)`, is a lower semicontinuous function of `K` for the Vietoris
topology, the topology of the Hausdorff metric: if `K` contains `j + 1` affinely independent points,
then so does every nearby set, since affine independence is an open condition. The dimension can
drop in the limit: segments of length `1/n` converge to a point.

## Main results

* `TopologicalSpace.NonemptyCompacts.lowerSemicontinuous_finrank_vectorSpan`: the dimension of the
  affine hull is lower semicontinuous.
-/

public section

open Module Set

namespace TopologicalSpace.NonemptyCompacts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The dimension of the affine hull of a nonempty compact set in a finite-dimensional real normed
space is a lower semicontinuous function of the set for the Vietoris topology. -/
theorem lowerSemicontinuous_finrank_vectorSpan :
    LowerSemicontinuous fun K : NonemptyCompacts E ↦ finrank ℝ (vectorSpan ℝ (K : Set E)) := by
  intro K j hj
  -- `K` contains `j + 2` affinely independent points.
  obtain ⟨t, htK, hspan, ht⟩ := exists_affineIndependent ℝ E (K : Set E)
  have := ((finite_vectorSpan_iff_setFinite ℝ ht).1 inferInstance).fintype
  have hne : Nonempty t := by
    by_contra h
    rw [not_nonempty_iff, isEmpty_coe_sort] at h
    rw [h, AffineSubspace.span_empty, eq_comm, affineSpan_eq_bot] at hspan
    exact K.nonempty.ne_empty hspan
  have hcard : j + 2 ≤ Fintype.card t := by
    have h := ht.finrank_vectorSpan_add_one
    rw [Subtype.range_coe, ← direction_affineSpan, hspan, direction_affineSpan] at h
    lia
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (j + 2)) (β := t)
    (by rwa [Fintype.card_fin])
  have hp : AffineIndependent ℝ fun i ↦ (f i : E) := ht.comp_embedding f
  -- Points close to them are affinely independent, and sets close to `K` contain such points.
  obtain ⟨U, hU, hUs⟩ := isOpen_pi_iff'.1
    (isOpen_setOfPred_affineIndependent (𝕜 := ℝ) (E := E) (ι := Fin (j + 2))) _ hp
  have hopen (i) : IsOpen {L : NonemptyCompacts E | ((L : Set E) ∩ U i).Nonempty} :=
    isOpen_inter_nonempty_of_isOpen (hU i).1
  filter_upwards [Filter.eventually_all.2 fun i ↦
    (hopen i).mem_nhds ⟨f i, htK (f i).property, (hU i).2⟩] with L hL
  choose q hqL hqU using hL
  have hq : AffineIndependent ℝ q := hUs fun i _ ↦ hqU i
  calc j < finrank ℝ (vectorSpan ℝ (range q)) := by
        rw [hq.finrank_vectorSpan (n := j + 1) (by simp)]
        exact j.lt_succ_self
    _ ≤ finrank ℝ (vectorSpan ℝ (L : Set E)) :=
        Submodule.finrank_mono (vectorSpan_mono ℝ (range_subset_iff.2 hqL))

end TopologicalSpace.NonemptyCompacts
