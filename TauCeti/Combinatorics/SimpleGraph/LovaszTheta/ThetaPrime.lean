/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.PosSemidef.Compact

/-!
# Schrijver's variant of the Lovász theta function

For a finite simple graph `G`, the number `ϑ′(G)` is defined by the semidefinite program of the
Lovász theta function `ϑ(G)` (`SimpleGraph.lovaszTheta`) with the additional constraint that all
entries of the matrix are nonnegative. It was introduced by McEliece, Rodemich and Rumsey and by
Schrijver. On a nonempty vertex type the supremum is attained, and `ϑ′(G) ≤ ϑ(G)`.

## Main definitions

* `SimpleGraph.thetaPrime G`: Schrijver's variant `ϑ′` of the theta function.

## Main results

* `SimpleGraph.isGreatest_thetaPrime`: on a nonempty vertex type, `ϑ′(G)` is the greatest
  admissible entry sum.
* `SimpleGraph.sum_le_thetaPrime`: every admissible entry sum is at most `ϑ′(G)`.
* `SimpleGraph.thetaPrime_le_lovaszTheta`: `ϑ′(G) ≤ ϑ(G)`.

## References

* A. Schrijver, *A comparison of the Delsarte and Lovász bounds*, IEEE Trans. Inform. Theory 25
  (1979), 425–429.
* R. J. McEliece, E. R. Rodemich and H. C. Rumsey, *The Lovász bound and some generalizations*,
  J. Combin. Inform. System Sci. 3 (1978), 134–152.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- **Schrijver's variant `ϑ′`** of the Lovász theta function: the supremum of the entry sum
`∑ i, ∑ j, B i j` over entrywise nonnegative real positive-semidefinite matrices `B` of trace `1`
with `B i j = 0` whenever `i` and `j` are adjacent. On the empty vertex type no such matrix exists
and the value is `0`. -/
noncomputable def thetaPrime (G : SimpleGraph V) : ℝ :=
  sSup {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
    (∀ i j, G.Adj i j → B i j = 0) ∧ (∀ i j, 0 ≤ B i j) ∧ ∑ i, ∑ j, B i j = s}

/-- The defining equation of `thetaPrime`. -/
theorem thetaPrime_def (G : SimpleGraph V) :
    G.thetaPrime = sSup {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ (∀ i j, 0 ≤ B i j) ∧ ∑ i, ∑ j, B i j = s} :=
  (rfl)

/-- **`ϑ′` is attained.** On a nonempty vertex type, `thetaPrime G` is the greatest entry sum of an
entrywise nonnegative real positive-semidefinite matrix of trace `1` that vanishes on the edges of
`G`. -/
theorem isGreatest_thetaPrime [Nonempty V] (G : SimpleGraph V) :
    IsGreatest {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ (∀ i j, 0 ≤ B i j) ∧ ∑ i, ∑ j, B i j = s}
      G.thetaPrime := by
  classical
  let S : Set (Matrix V V ℝ) := {B | B.PosSemidef ∧ B.trace = 1} ∩
    ({B | ∀ i j, G.Adj i j → B i j = 0} ∩ {B | ∀ i j, 0 ≤ B i j})
  have hS : IsCompact S := by
    refine isCompact_setOf_posSemidef_trace_eq_one.inter_right (IsClosed.inter ?_ ?_) <;>
      simp only [Set.ofPred_forall]
    · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_id.matrix_elem i j) continuous_const
    · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (continuous_id.matrix_elem i j)
  have hne : S.Nonempty := by
    -- A diagonal matrix unit is admissible.
    obtain ⟨i⟩ := ‹Nonempty V›
    have h0 : (0 : V → ℝ) ≤ Pi.single i 1 := Pi.single_nonneg.2 zero_le_one
    refine ⟨diagonal (Pi.single i 1), ⟨PosSemidef.diagonal h0, by simp [trace_diagonal]⟩,
      fun j k hjk ↦ diagonal_apply_ne _ hjk.ne, fun j k ↦ ?_⟩
    rw [diagonal_apply]
    split_ifs
    exacts [h0 j, le_rfl]
  have hf : Continuous fun B : Matrix V V ℝ ↦ ∑ i, ∑ j, B i j :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_id.matrix_elem i j
  have himage : {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ (∀ i j, 0 ≤ B i j) ∧ ∑ i, ∑ j, B i j = s} =
      (fun B : Matrix V V ℝ ↦ ∑ i, ∑ j, B i j) '' S := by
    ext s
    simp [S, and_assoc]
  rw [thetaPrime_def, himage]
  exact (hS.image hf).isGreatest_sSup (hne.image _)

/-- Every entrywise nonnegative real positive-semidefinite matrix of trace `1` that vanishes on the
edges of `G` has entry sum at most `thetaPrime G`. -/
theorem sum_le_thetaPrime {G : SimpleGraph V} {B : Matrix V V ℝ} (hB : B.PosSemidef)
    (htr : B.trace = 1) (hG : ∀ i j, G.Adj i j → B i j = 0) (h0 : ∀ i j, 0 ≤ B i j) :
    ∑ i, ∑ j, B i j ≤ G.thetaPrime := by
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    simp [trace] at htr
  exact (isGreatest_thetaPrime G).2 ⟨B, hB, htr, hG, h0, rfl⟩

/-- On the empty vertex type no matrix has trace `1`, so `thetaPrime G = 0`. -/
@[simp]
theorem thetaPrime_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.thetaPrime = 0 := by
  simp [thetaPrime_def, trace]

/-- Schrijver's variant is at most the Lovász theta function, since its matrices satisfy one more
constraint. -/
theorem thetaPrime_le_lovaszTheta (G : SimpleGraph V) : G.thetaPrime ≤ G.lovaszTheta := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨B, hB, htr, hG, -, hsum⟩ := (isGreatest_thetaPrime G).1
  exact hsum ▸ sum_le_lovaszTheta hB htr hG

end SimpleGraph
