/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# The Lovász theta function

For a finite simple graph `G` on a vertex type `V`, the *Lovász theta function* `ϑ(G)` is the
largest value of the sum `∑ i, ∑ j, B i j` of the entries of a real positive-semidefinite matrix
`B` of trace `1` that vanishes on the edges of `G`. This is the semidefinite form of `ϑ`; it is
the real number squeezed between the independence number of `G` and the least number of cliques
covering the vertices of `G` (the sandwich theorem), and it is the starting point for the
orthonormal-representation and eigenvalue descriptions of `ϑ`.

We define `SimpleGraph.lovaszTheta` as the supremum of the admissible entry sums and prove that on
a nonempty vertex type the supremum is attained: the admissible matrices form a nonempty compact
set, since a positive-semidefinite matrix of trace `1` has all entries in `[-1, 1]`. On the empty
vertex type no matrix has trace `1` and `ϑ = 0`.

Schrijver's variant `ϑ′(G)`, `SimpleGraph.thetaPrime`, adds the condition that `B` be entrywise
nonnegative. Its admissible matrices form a closed subset of those of `ϑ`, so it is attained as
well, and `ϑ′(G) ≤ ϑ(G)`. On the class graphs of an association scheme it is Delsarte's
linear-programming bound.

We use the convention in which nonadjacent vertices are unconstrained, so that the edgeless graph
on `n` vertices has `ϑ = n` and the complete graph has `ϑ = 1`; with this convention, adding edges
can only decrease `ϑ`.

## Main definitions

* `SimpleGraph.lovaszTheta G`: the Lovász theta function of a finite simple graph.
* `SimpleGraph.thetaPrime G`: Schrijver's variant `ϑ′(G)`, with entrywise nonnegative matrices.

## Main results

* `SimpleGraph.isGreatest_lovaszTheta`: on a nonempty vertex type, `ϑ(G)` is the greatest
  admissible entry sum.
* `SimpleGraph.sum_le_lovaszTheta`: every admissible entry sum is at most `ϑ(G)`.
* `SimpleGraph.sum_sum_le_lovaszTheta_mul_trace`: the homogeneous form, in which the trace of a
  positive-semidefinite matrix vanishing on the edges is not normalized to `1`.
* `SimpleGraph.lovaszTheta_antitone`: `ϑ` is antitone in the graph.
* `SimpleGraph.Iso.lovaszTheta_eq`: `ϑ` is invariant under graph isomorphism.
* `SimpleGraph.lovaszTheta_bot`, `SimpleGraph.lovaszTheta_top`: the edgeless graph on `n`
  vertices has `ϑ = n`, and the complete graph on a nonempty vertex type has `ϑ = 1`.
* `SimpleGraph.one_le_lovaszTheta`, `SimpleGraph.lovaszTheta_le_card`: `1 ≤ ϑ(G) ≤ n` on a
  nonempty vertex type.
* `SimpleGraph.isGreatest_thetaPrime`, `SimpleGraph.sum_le_thetaPrime`: `ϑ′(G)` is attained on a
  nonempty vertex type and bounds every admissible entry sum.
* `SimpleGraph.thetaPrime_le_lovaszTheta`: `ϑ′(G) ≤ ϑ(G)`.
* `SimpleGraph.thetaPrime_antitone`, `SimpleGraph.Iso.thetaPrime_eq`,
  `SimpleGraph.thetaPrime_bot`, `SimpleGraph.thetaPrime_top`, `SimpleGraph.one_le_thetaPrime`:
  the same monotonicity, invariance, extreme values and lower bound for `ϑ′`.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979).
* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §7, definition (7.1)
  and the matrix form stated after it, p. 10.
* A. Schrijver, *A comparison of the Delsarte and Lovász bounds*, IEEE Trans. Inform. Theory 25
  (1979), 425–429, for `ϑ′`.
* F. Vallentin, *Lecture notes: semidefinite programs and harmonic analysis*, arXiv:0809.2017,
  §2.2, p. 6, for the semidefinite form of `ϑ′` used here.
-/

public section

open Matrix

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The **Lovász theta function** `ϑ(G)` of a finite simple graph `G`, in its semidefinite form:
the supremum of the entry sum `∑ i, ∑ j, B i j` over real positive-semidefinite matrices `B` of
trace `1` with `B i j = 0` whenever `i` and `j` are adjacent. On the empty vertex type no such
matrix exists and the value is `0`. -/
noncomputable def lovaszTheta (G : SimpleGraph V) : ℝ :=
  sSup {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
    (∀ i j, G.Adj i j → B i j = 0) ∧ ∑ i, ∑ j, B i j = s}

/-- The matrices admissible in the definition of `lovaszTheta G`. -/
private def admissible (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {B | B.PosSemidef ∧ B.trace = 1 ∧ ∀ i j, G.Adj i j → B i j = 0}

private theorem values_eq_image (G : SimpleGraph V) :
    {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ ∑ i, ∑ j, B i j = s} =
      (fun B : Matrix V V ℝ ↦ ∑ i, ∑ j, B i j) '' admissible G := by
  ext s
  simp [admissible, and_assoc]

/-- The admissible matrices form a compact set. -/
private theorem isCompact_admissible (G : SimpleGraph V) : IsCompact (admissible G) := by
  have hbox : IsCompact (Set.univ.pi fun _ : V ↦ Set.univ.pi fun _ : V ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun B hB ↦ ?_
  · rw [admissible, Set.ofPred_and, Set.ofPred_and]
    refine isClosed_setOfPred_posSemidef.inter
      ((isClosed_eq (continuous_id (X := Matrix V V ℝ)).matrix_trace continuous_const).inter ?_)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_id.matrix_elem i j) continuous_const
  · -- A positive-semidefinite matrix of trace `1` has diagonal, hence all entries, in `[-1, 1]`.
    refine Set.mem_univ_pi.2 fun i ↦ Set.mem_univ_pi.2 fun j ↦
      abs_le.mp (hB.1.norm_le_of_norm_apply_self_le (fun k ↦ ?_) i j)
    rw [Real.norm_of_nonneg hB.1.diag_nonneg, ← hB.2.1]
    exact Finset.single_le_sum (f := fun l ↦ B l l) (fun l _ ↦ hB.1.diag_nonneg)
      (Finset.mem_univ k)

/-- A diagonal matrix unit is admissible. -/
private theorem diagonal_single_mem_admissible [DecidableEq V] (G : SimpleGraph V) (i : V) :
    diagonal (Pi.single i 1) ∈ admissible G := by
  refine ⟨PosSemidef.diagonal fun j ↦ ?_, by simp [trace_diagonal],
    fun j k hjk ↦ diagonal_apply_ne _ hjk.ne⟩
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- On a nonempty vertex type a diagonal matrix unit is admissible. -/
private theorem admissible_nonempty [Nonempty V] (G : SimpleGraph V) :
    (admissible G).Nonempty := by
  classical
  obtain ⟨i⟩ := ‹Nonempty V›
  exact ⟨_, diagonal_single_mem_admissible G i⟩

/-- **The Lovász theta function is attained.** On a nonempty vertex type, `lovaszTheta G` is the
greatest entry sum `∑ i, ∑ j, B i j` of a real positive-semidefinite matrix `B` of trace `1` with
`B i j = 0` whenever `i` and `j` are adjacent. -/
theorem isGreatest_lovaszTheta [Nonempty V] (G : SimpleGraph V) :
    IsGreatest {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ ∑ i, ∑ j, B i j = s} G.lovaszTheta := by
  rw [lovaszTheta, values_eq_image]
  have hf : Continuous fun B : Matrix V V ℝ ↦ ∑ i, ∑ j, B i j :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_id.matrix_elem i j
  exact ((isCompact_admissible G).image hf).isGreatest_sSup ((admissible_nonempty G).image _)

/-- Every real positive-semidefinite matrix of trace `1` that vanishes on the edges of `G` has
entry sum at most `lovaszTheta G`. -/
theorem sum_le_lovaszTheta {G : SimpleGraph V} {B : Matrix V V ℝ} (hB : B.PosSemidef)
    (htr : B.trace = 1) (hG : ∀ i j, G.Adj i j → B i j = 0) :
    ∑ i, ∑ j, B i j ≤ G.lovaszTheta := by
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    simp [trace] at htr
  exact (isGreatest_lovaszTheta G).2 ⟨B, hB, htr, hG, rfl⟩

/-- **The homogeneous form of the Lovász theta function.** Every positive semidefinite real
matrix `B` that vanishes on the edges of `G` satisfies `∑ i, ∑ j, B i j ≤ ϑ(G) * trace B`. -/
theorem sum_sum_le_lovaszTheta_mul_trace {G : SimpleGraph V} {B : Matrix V V ℝ}
    (hB : B.PosSemidef) (hBG : ∀ i j, G.Adj i j → B i j = 0) :
    ∑ i, ∑ j, B i j ≤ G.lovaszTheta * B.trace := by
  rcases hB.trace_nonneg.eq_or_lt with htr | htr
  · -- A positive semidefinite matrix of trace `0` vanishes.
    simp [hB.trace_eq_zero_iff.1 htr.symm]
  · -- Otherwise `B / trace B` is admissible in the definition of `ϑ(G)`.
    have h := sum_le_lovaszTheta (G := G) (hB.smul (inv_nonneg.2 htr.le))
      (by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']) fun i j hij ↦ by
        simp [hBG i j hij]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
    rwa [inv_mul_le_iff₀ htr, mul_comm] at h

/-- On the empty vertex type no matrix has trace `1`, so `lovaszTheta G = 0`. -/
@[simp]
theorem lovaszTheta_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.lovaszTheta = 0 := by
  have : {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ ∑ i, ∑ j, B i j = s} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, htr, _⟩ ↦ by simp [trace] at htr
  rw [lovaszTheta, this, Real.sSup_empty]

/-- `lovaszTheta G` is at most the number of vertices: the entry sum of a positive-semidefinite
matrix is at most its size times its trace. -/
theorem lovaszTheta_le_card (G : SimpleGraph V) : G.lovaszTheta ≤ Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨B, hB, htr, -, hsum⟩ := (isGreatest_lovaszTheta G).1
  simpa [← hsum, htr] using hB.sum_sum_le_card_mul_trace

/-- If `e : V ≃ W` sends edges of `G'` back to edges of `G`, then `ϑ(G) ≤ ϑ(G')`: relabelling an
admissible matrix for `G` along `e` gives an admissible matrix for `G'` with the same entry sum. -/
private theorem lovaszTheta_le_of_equiv (e : V ≃ W) {G : SimpleGraph V} {G' : SimpleGraph W}
    (h : ∀ i j, G'.Adj (e i) (e j) → G.Adj i j) : G.lovaszTheta ≤ G'.lovaszTheta := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.symm.isEmpty
    simp
  obtain ⟨B, hB, htr, hG, hsum⟩ := (isGreatest_lovaszTheta G).1
  have hle := sum_le_lovaszTheta (G := G') (hB.submatrix e.symm)
    (by rw [← htr]; exact trace_reindex_self e B)
    fun i j hij ↦ hG _ _ (h _ _ (by simpa using hij))
  have hsum' : ∑ i, ∑ j, B.submatrix e.symm e.symm i j = ∑ i, ∑ j, B i j := by
    simp only [submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ rfl
  rwa [hsum', hsum] at hle

/-- **Monotonicity.** Adding edges can only decrease the Lovász theta function: if every edge of
`G` is an edge of `G'`, then `ϑ(G') ≤ ϑ(G)`. -/
theorem lovaszTheta_antitone : Antitone (lovaszTheta : SimpleGraph V → ℝ) := fun _ _ h ↦
  lovaszTheta_le_of_equiv (Equiv.refl V) fun _ _ hij ↦ h hij

/-- The Lovász theta function is invariant under graph isomorphism. -/
theorem Iso.lovaszTheta_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.lovaszTheta = G'.lovaszTheta :=
  le_antisymm (lovaszTheta_le_of_equiv e.toEquiv fun _ _ ↦ e.map_adj_iff.1)
    (lovaszTheta_le_of_equiv e.symm.toEquiv fun _ _ ↦ e.symm.map_adj_iff.1)

/-- The edgeless graph on `n` vertices has `ϑ = n`, attained by the constant matrix `J / n`. -/
@[simp]
theorem lovaszTheta_bot : (⊥ : SimpleGraph V).lovaszTheta = Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  refine (lovaszTheta_le_card _).antisymm ?_
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := sum_le_lovaszTheta (G := ⊥) (B := of fun _ _ ↦ (Fintype.card V : ℝ)⁻¹)
    (TauCeti.posSemidef_const_of_nonneg (α := V) (inv_nonneg.2 (Nat.cast_nonneg _)))
    (by simp [trace, hn]) (by simp)
  simpa [hn] using h

/-- The complete graph on a nonempty vertex type has `ϑ = 1`: an admissible matrix is diagonal,
so its entry sum is its trace. -/
@[simp]
theorem lovaszTheta_top [Nonempty V] : (⊤ : SimpleGraph V).lovaszTheta = 1 := by
  obtain ⟨B, -, htr, hG, hsum⟩ := (isGreatest_lovaszTheta (⊤ : SimpleGraph V)).1
  rw [← hsum, ← htr, trace]
  exact Finset.sum_congr rfl fun i _ ↦
    Fintype.sum_eq_single i fun j hj ↦ hG i j ((top_adj _ _).2 (Ne.symm hj))

/-- On a nonempty vertex type, `1 ≤ lovaszTheta G`. -/
theorem one_le_lovaszTheta [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.lovaszTheta :=
  lovaszTheta_top.ge.trans (lovaszTheta_antitone le_top)

/-- The Lovász theta function is nonnegative. -/
theorem lovaszTheta_nonneg (G : SimpleGraph V) : 0 ≤ G.lovaszTheta := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · exact zero_le_one.trans (one_le_lovaszTheta G)

/-! ### Schrijver's variant `ϑ′` -/

/-- **Schrijver's theta function** `ϑ′(G)` of a finite simple graph `G`: the supremum of the entry
sum `∑ i, ∑ j, B i j` over real positive-semidefinite matrices `B` that are entrywise nonnegative,
have trace `1` and satisfy `B i j = 0` whenever `i` and `j` are adjacent. It is the Lovász theta
function `lovaszTheta G` with the additional constraint `0 ≤ B i j`. On the empty vertex type no
such matrix exists and the value is `0`. -/
noncomputable def thetaPrime (G : SimpleGraph V) : ℝ :=
  sSup {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ (∀ i j, 0 ≤ B i j) ∧ B.trace = 1 ∧
    (∀ i j, G.Adj i j → B i j = 0) ∧ ∑ i, ∑ j, B i j = s}

/-- **Schrijver's theta function is attained.** On a nonempty vertex type, `thetaPrime G` is the
greatest entry sum `∑ i, ∑ j, B i j` of a real positive-semidefinite, entrywise nonnegative matrix
`B` of trace `1` with `B i j = 0` whenever `i` and `j` are adjacent. -/
theorem isGreatest_thetaPrime [Nonempty V] (G : SimpleGraph V) :
    IsGreatest {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ (∀ i j, 0 ≤ B i j) ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ ∑ i, ∑ j, B i j = s} G.thetaPrime := by
  classical
  have hvals : {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ (∀ i j, 0 ≤ B i j) ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ ∑ i, ∑ j, B i j = s} =
      (fun B : Matrix V V ℝ ↦ ∑ i, ∑ j, B i j) '' (admissible G ∩ {B | ∀ i j, 0 ≤ B i j}) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, admissible]
    grind
  -- The nonnegative admissible matrices are a closed subset of the compact admissible set.
  have hclosed : IsClosed {B : Matrix V V ℝ | ∀ i j, 0 ≤ B i j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_id.matrix_elem i j)
  have hf : Continuous fun B : Matrix V V ℝ ↦ ∑ i, ∑ j, B i j :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_id.matrix_elem i j
  -- A diagonal matrix unit is admissible and entrywise nonnegative.
  obtain ⟨i⟩ := ‹Nonempty V›
  have hne : (admissible G ∩ {B | ∀ i j, 0 ≤ B i j}).Nonempty :=
    ⟨_, diagonal_single_mem_admissible G i, fun j k ↦ by
      by_cases hjk : j = k
      · subst hjk
        by_cases hj : j = i <;> simp [hj]
      · simp [diagonal_apply_ne _ hjk]⟩
  rw [thetaPrime, hvals]
  exact (((isCompact_admissible G).inter_right hclosed).image hf).isGreatest_sSup (hne.image _)

/-- Every real positive-semidefinite, entrywise nonnegative matrix of trace `1` that vanishes on
the edges of `G` has entry sum at most `thetaPrime G`. -/
theorem sum_le_thetaPrime {G : SimpleGraph V} {B : Matrix V V ℝ} (hB : B.PosSemidef)
    (hnn : ∀ i j, 0 ≤ B i j) (htr : B.trace = 1) (hG : ∀ i j, G.Adj i j → B i j = 0) :
    ∑ i, ∑ j, B i j ≤ G.thetaPrime := by
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    simp [trace] at htr
  exact (isGreatest_thetaPrime G).2 ⟨B, hB, hnn, htr, hG, rfl⟩

/-- On the empty vertex type no matrix has trace `1`, so `thetaPrime G = 0`. -/
@[simp]
theorem thetaPrime_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.thetaPrime = 0 := by
  have : {s : ℝ | ∃ B : Matrix V V ℝ, B.PosSemidef ∧ (∀ i j, 0 ≤ B i j) ∧ B.trace = 1 ∧
      (∀ i j, G.Adj i j → B i j = 0) ∧ ∑ i, ∑ j, B i j = s} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, htr, _⟩ ↦ by simp [trace] at htr
  rw [thetaPrime, this, Real.sSup_empty]

/-- `ϑ′(G) ≤ ϑ(G)`: Schrijver's program has one constraint more than Lovász's. -/
theorem thetaPrime_le_lovaszTheta (G : SimpleGraph V) : G.thetaPrime ≤ G.lovaszTheta := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨B, hB, -, htr, hG, hsum⟩ := (isGreatest_thetaPrime G).1
  exact hsum ▸ sum_le_lovaszTheta hB htr hG

/-- If `e : V ≃ W` sends edges of `G'` back to edges of `G`, then `ϑ′(G) ≤ ϑ′(G')`: relabelling an
admissible matrix for `G` along `e` keeps it entrywise nonnegative and preserves its entry sum. -/
private theorem thetaPrime_le_of_equiv (e : V ≃ W) {G : SimpleGraph V} {G' : SimpleGraph W}
    (h : ∀ i j, G'.Adj (e i) (e j) → G.Adj i j) : G.thetaPrime ≤ G'.thetaPrime := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.symm.isEmpty
    simp
  obtain ⟨B, hB, hnn, htr, hG, hsum⟩ := (isGreatest_thetaPrime G).1
  have hle := sum_le_thetaPrime (G := G') (hB.submatrix e.symm) (fun i j ↦ hnn _ _)
    (by rw [← htr]; exact trace_reindex_self e B)
    fun i j hij ↦ hG _ _ (h _ _ (by simpa using hij))
  have hsum' : ∑ i, ∑ j, B.submatrix e.symm e.symm i j = ∑ i, ∑ j, B i j := by
    simp only [submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ rfl
  rwa [hsum', hsum] at hle

/-- **Monotonicity.** Adding edges can only decrease Schrijver's theta function: if every edge of
`G` is an edge of `G'`, then `ϑ′(G') ≤ ϑ′(G)`. -/
theorem thetaPrime_antitone : Antitone (thetaPrime : SimpleGraph V → ℝ) := fun _ _ h ↦
  thetaPrime_le_of_equiv (Equiv.refl V) fun _ _ hij ↦ h hij

/-- Schrijver's theta function is invariant under graph isomorphism. -/
theorem Iso.thetaPrime_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.thetaPrime = G'.thetaPrime :=
  le_antisymm (thetaPrime_le_of_equiv e.toEquiv fun _ _ ↦ e.map_adj_iff.1)
    (thetaPrime_le_of_equiv e.symm.toEquiv fun _ _ ↦ e.symm.map_adj_iff.1)

/-- The edgeless graph on `n` vertices has `ϑ′ = n`, attained by the constant matrix `J / n`,
which is entrywise nonnegative. -/
@[simp]
theorem thetaPrime_bot : (⊥ : SimpleGraph V).thetaPrime = Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  refine ((thetaPrime_le_lovaszTheta _).trans_eq lovaszTheta_bot).antisymm ?_
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := sum_le_thetaPrime (G := ⊥) (B := of fun _ _ ↦ (Fintype.card V : ℝ)⁻¹)
    (TauCeti.posSemidef_const_of_nonneg (α := V) (inv_nonneg.2 (Nat.cast_nonneg _)))
    (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)) (by simp [trace, hn]) (by simp)
  simpa [hn] using h

/-- The complete graph on a nonempty vertex type has `ϑ′ = 1`: an admissible matrix is diagonal,
so its entry sum is its trace. -/
@[simp]
theorem thetaPrime_top [Nonempty V] : (⊤ : SimpleGraph V).thetaPrime = 1 := by
  obtain ⟨B, -, -, htr, hG, hsum⟩ := (isGreatest_thetaPrime (⊤ : SimpleGraph V)).1
  rw [← hsum, ← htr, trace]
  exact Finset.sum_congr rfl fun i _ ↦
    Fintype.sum_eq_single i fun j hj ↦ hG i j ((top_adj _ _).2 (Ne.symm hj))

/-- On a nonempty vertex type, `1 ≤ thetaPrime G`. -/
theorem one_le_thetaPrime [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.thetaPrime :=
  thetaPrime_top.ge.trans (thetaPrime_antitone le_top)

/-- Schrijver's theta function is nonnegative. -/
theorem thetaPrime_nonneg (G : SimpleGraph V) : 0 ≤ G.thetaPrime := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · exact zero_le_one.trans (one_le_thetaPrime G)

end SimpleGraph
