/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Group.Torsor
public import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The dimension of the affine hull of a set is lower semicontinuous

In an affine space over a finite-dimensional normed space
over a complete nontrivially normed field `𝕜`, the dimension
of the affine hull of a set `K` is `finrank 𝕜 (vectorSpan 𝕜 K)`. This function
is lower semicontinuous for the Vietoris topology.
If `K` contains `j + 1` affinely independent points,
then so does every nearby set, since affine independence is an open condition. The dimension can
drop in the limit. For example, real segments of length `1/n` converge to a point.

## Main results

* `TopologicalSpace.vietoris.lowerSemicontinuous_finrank_vectorSpan`: the dimension of the
  affine hull is lower semicontinuous.
-/

public section

open Module Set

attribute [local instance] TopologicalSpace.vietoris

namespace TopologicalSpace.vietoris

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {P : Type*} [TopologicalSpace P] [AddTorsor E P] [IsTopologicalAddTorsor P]

/-- The dimension of the affine hull of a set in a finite-dimensional affine
space is a lower semicontinuous function of the set for the Vietoris topology. -/
theorem lowerSemicontinuous_finrank_vectorSpan :
    LowerSemicontinuous fun K : Set P ↦ finrank 𝕜 (vectorSpan 𝕜 K) := by
  intro K j hj
  have hK : K ≠ ∅ := by
    rintro rfl
    change j < finrank 𝕜 (vectorSpan 𝕜 (∅ : Set P)) at hj
    rw [vectorSpan_empty, finrank_bot] at hj
    exact Nat.not_lt_zero _ hj
  -- `K` contains `j + 2` affinely independent points.
  obtain ⟨t, htK, _, ht, hcard⟩ := exists_affineIndependent_of_finiteDimensional 𝕜 E K
  have := ((finite_vectorSpan_iff_setFinite 𝕜 ht).1 inferInstance).fintype
  rw [AffineSubspace.finDim_eq_finrank (by rw [Ne, affineSpan_eq_bot]; exact hK),
    direction_affineSpan, WithBot.succ_natCast] at hcard
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (j + 2)) (β := t)
    (by rw [Fintype.card_fin, Set.fintypeCard_eq_ncard, hcard]; lia)
  have hp : AffineIndependent 𝕜 fun i ↦ (f i : P) := ht.comp_embedding f
  -- Points close to them are affinely independent, and sets close to `K` contain such points.
  have ho : IsOpen {p : Fin (j + 2) → P | AffineIndependent 𝕜 p} := by
    simp_rw [affineIndependent_iff_linearIndependent_vsub 𝕜 _ (0 : Fin (j + 2))]
    exact (isOpen_setOfPred_linearIndependent (𝕜 := 𝕜) (E := E)
      (ι := {i : Fin (j + 2) // i ≠ 0})).preimage
        (f := fun (p : Fin (j + 2) → P) i ↦ p i.val -ᵥ p 0) (by fun_prop)
  obtain ⟨U, hU, hUs⟩ := isOpen_pi_iff'.1 ho _ hp
  have hopen (i) : IsOpen {L : Set P | (L ∩ U i).Nonempty} :=
    isOpen_inter_nonempty_of_isOpen (hU i).1
  filter_upwards [Filter.eventually_all.2 fun i ↦
    (hopen i).mem_nhds ⟨f i, htK (f i).property, (hU i).2⟩] with L hL
  choose q hqL hqU using hL
  have hq : AffineIndependent 𝕜 q := hUs fun i _ ↦ hqU i
  calc j < finrank 𝕜 (vectorSpan 𝕜 (range q)) := by
        rw [hq.finrank_vectorSpan (n := j + 1) (by simp)]
        exact j.lt_succ_self
    _ ≤ finrank 𝕜 (vectorSpan 𝕜 L) :=
        Submodule.finrank_mono (vectorSpan_mono 𝕜 (range_subset_iff.2 hqL))

end TopologicalSpace.vietoris
