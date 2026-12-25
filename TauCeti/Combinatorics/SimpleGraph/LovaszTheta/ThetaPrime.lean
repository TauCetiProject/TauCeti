/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.PosSemidef.Compact
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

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
* `SimpleGraph.thetaPrime_antitone`: `ϑ′` is antitone in the graph.
* `SimpleGraph.Iso.thetaPrime_eq`: `ϑ′` is invariant under graph isomorphism.
* `SimpleGraph.thetaPrime_bot`, `SimpleGraph.thetaPrime_top`: the edgeless graph on `n` vertices has
  `ϑ′ = n`, and a nonempty complete graph has `ϑ′ = 1`.

## References

* A. Schrijver, *A comparison of the Delsarte and Lovász bounds*, IEEE Trans. Inform. Theory 25
  (1979), 425–429.
* R. J. McEliece, E. R. Rodemich and H. C. Rumsey, *The Lovász bound and some generalizations*,
  J. Combin. Inform. System Sci. 3 (1978), 134–152.
-/

public section

open Matrix

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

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

/-- If `e : V ≃ W` sends edges of `G'` back to edges of `G`, then `ϑ′(G) ≤ ϑ′(G')`: relabelling an
admissible matrix for `G` along `e` gives an admissible matrix for `G'` with the same entry sum. -/
private theorem thetaPrime_le_of_equiv (e : V ≃ W) {G : SimpleGraph V} {G' : SimpleGraph W}
    (h : ∀ i j, G'.Adj (e i) (e j) → G.Adj i j) : G.thetaPrime ≤ G'.thetaPrime := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.symm.isEmpty
    simp
  obtain ⟨B, hB, htr, hG, h0, hsum⟩ := (isGreatest_thetaPrime G).1
  have hle := sum_le_thetaPrime (G := G') (hB.submatrix e.symm)
    (by rw [← htr]; exact trace_reindex_self e B)
    (fun i j hij ↦ hG _ _ (h _ _ (by simpa using hij))) fun _ _ ↦ h0 _ _
  have hsum' : ∑ i, ∑ j, B.submatrix e.symm e.symm i j = ∑ i, ∑ j, B i j := by
    simp only [submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ rfl
  rwa [hsum', hsum] at hle

/-- **Monotonicity.** Adding edges can only decrease `ϑ′`: if every edge of `G` is an edge of `G'`,
then `ϑ′(G') ≤ ϑ′(G)`. -/
theorem thetaPrime_antitone : Antitone (thetaPrime : SimpleGraph V → ℝ) := fun _ _ h ↦
  thetaPrime_le_of_equiv (Equiv.refl V) fun _ _ hij ↦ h hij

/-- Schrijver's variant is invariant under graph isomorphism. -/
theorem Iso.thetaPrime_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.thetaPrime = G'.thetaPrime :=
  le_antisymm (thetaPrime_le_of_equiv e.toEquiv fun _ _ ↦ e.map_adj_iff.1)
    (thetaPrime_le_of_equiv e.symm.toEquiv fun _ _ ↦ e.symm.map_adj_iff.1)

/-- `thetaPrime G` is at most the number of vertices. -/
theorem thetaPrime_le_card (G : SimpleGraph V) : G.thetaPrime ≤ Fintype.card V :=
  (thetaPrime_le_lovaszTheta G).trans (lovaszTheta_le_card G)

/-- The edgeless graph on `n` vertices has `ϑ′ = n`, attained by the constant matrix `J / n`. -/
@[simp]
theorem thetaPrime_bot : (⊥ : SimpleGraph V).thetaPrime = Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  refine (thetaPrime_le_card _).antisymm ?_
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h0 : 0 ≤ (Fintype.card V : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have h := sum_le_thetaPrime (G := ⊥) (B := of fun _ _ ↦ (Fintype.card V : ℝ)⁻¹)
    (TauCeti.posSemidef_const_of_nonneg (α := V) h0) (by simp [trace, hn]) (by simp)
    fun _ _ ↦ h0
  simpa [hn] using h

/-- The complete graph on a nonempty vertex type has `ϑ′ = 1`: an admissible matrix is diagonal,
so its entry sum is its trace. -/
@[simp]
theorem thetaPrime_top [Nonempty V] : (⊤ : SimpleGraph V).thetaPrime = 1 := by
  obtain ⟨B, -, htr, hG, -, hsum⟩ := (isGreatest_thetaPrime (⊤ : SimpleGraph V)).1
  rw [← hsum, ← htr, trace]
  exact Finset.sum_congr rfl fun i _ ↦
    Fintype.sum_eq_single i fun j hj ↦ hG i j ((top_adj _ _).2 (Ne.symm hj))

/-- On a nonempty vertex type, `1 ≤ thetaPrime G`. -/
theorem one_le_thetaPrime [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.thetaPrime :=
  thetaPrime_top.ge.trans (thetaPrime_antitone le_top)

/-- Schrijver's variant is nonnegative. -/
theorem thetaPrime_nonneg (G : SimpleGraph V) : 0 ≤ G.thetaPrime := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · exact zero_le_one.trans (one_le_thetaPrime G)

end SimpleGraph
