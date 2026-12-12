/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.ZMatrix

/-!
# Principal submatrices of the graph Laplacian

Restricting the Laplacian to a vertex set imposes zero boundary values on its complement.
The diagonal correction to the induced graph Laplacian counts neighbours outside the set.
The resulting matrix is positive definite exactly when every connected component meets the
boundary. Its inverse is entrywise nonnegative. These properties of the principal block enter
the trace estimate in the second proof of Proposition 3.10.1 of Brouwer and Haemers,
*Spectra of Graphs* (see also their Lemma 2.10.1).
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A principal Laplacian block is the Laplacian of the induced graph plus the diagonal
counting each vertex's neighbours outside the set. -/
theorem submatrix_lapMatrix_eq_lapMatrix_induce_add_diagonal (R : Type*) [AddCommGroupWithOne R]
    (s : Set V) [DecidablePred (· ∈ s)] :
    (G.lapMatrix R).submatrix ((↑) : s → V) (↑) = (G.induce s).lapMatrix R +
      diagonal (fun v : s ↦ ((G.neighborFinset v \ s.toFinset).card : R)) := by
  ext a b
  rcases eq_or_ne a b with rfl | hab
  · have hd := Finset.card_inter_add_card_sdiff (G.neighborFinset a) s.toFinset
    rw [← G.map_neighborFinset_induce a, Finset.card_map] at hd
    simpa [lapMatrix, degMatrix] using congrArg (Nat.cast : ℕ → R) hd.symm
  · simp [lapMatrix, degMatrix, hab, Subtype.val_injective.ne hab, adjMatrix_apply]

/-- A principal submatrix of the Laplacian is positive definite exactly when its vertex set
contains no whole connected component. -/
theorem posDef_submatrix_lapMatrix_iff (R : Type*) [Field R] [LinearOrder R]
    [IsOrderedRing R] [StarRing R] [TrivialStar R] (s : Set V) :
    ((G.lapMatrix R).submatrix ((↑) : s → V) (↑)).PosDef ↔
      ∀ c : G.ConnectedComponent, ¬ c.supp ⊆ s := by
  classical
  let B := (G.lapMatrix R).submatrix ((↑) : s → V) ((↑) : s → V)
  have hB := (G.posSemidef_lapMatrix R).submatrix ((↑) : s → V)
  -- The restricted energy is the full Laplacian energy of the extension by zero.
  have energy (x : s → R) : x ⬝ᵥ B *ᵥ x = 0 ↔
      ∀ v w, G.Reachable v w →
        Function.extend Subtype.val x 0 v = Function.extend Subtype.val x 0 w := by
    rw [← G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable R,
      toLinearMap₂'_apply', extend_zero_dotProduct Subtype.val_injective,
      mulVec_extend_zero Subtype.val_injective]
    simp only [B, mulVec, dotProduct, Function.comp_apply, submatrix_apply, id_eq]
  constructor
  · intro hd c hc
    let x : s → R := fun v ↦ if (v : V) ∈ c.supp then 1 else 0
    obtain ⟨v, hv⟩ := c.nonempty_supp
    have hx : x ≠ 0 := fun h ↦ one_ne_zero <| by
      simpa only [x, ite_eq_left hv, Pi.zero_apply] using congrFun h ⟨v, hc hv⟩
    have hext (w : V) : Function.extend Subtype.val x 0 w =
        if w ∈ c.supp then 1 else 0 := by
      by_cases hw : w ∈ s
      · simp [Function.extend_val_apply hw, x]
      · simp only [Function.extend_val_apply' hw, Pi.zero_apply, ite_eq_right (fun h ↦ hw (hc h))]
    have hz := (energy x).2 fun a b hab ↦ by
      simp only [hext, ConnectedComponent.mem_supp_iff, ConnectedComponent.sound hab]
    exact (ne_of_gt (hd.dotProduct_mulVec_pos hx)) (by simpa only [star_trivial] using hz)
  · intro hs
    refine PosDef.of_dotProduct_mulVec_pos hB.isHermitian fun x hx ↦ ?_
    refine lt_of_le_of_ne' (hB.dotProduct_mulVec_nonneg x) fun hz ↦ hx ?_
    rw [star_trivial] at hz
    ext v
    obtain ⟨w, hw, hws⟩ := Set.not_subset.mp (hs (G.connectedComponentMk (v : V)))
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw
    simpa only [Subtype.val_injective.extend_apply, Function.extend_val_apply' hws,
      Pi.zero_apply] using (energy x).1 hz v w hw.symm

/-- The inverse Dirichlet Laplacian on any vertex set is entrywise nonnegative,
including the singular case where the nonsingular inverse is zero. -/
theorem inv_submatrix_lapMatrix_apply_nonneg (R : Type*) [Field R] [LinearOrder R]
    [IsOrderedRing R] (s : Set V) [Fintype s] (i j : s) :
    0 ≤ ((G.lapMatrix R).submatrix ((↑) : s → V) (↑))⁻¹ i j := by
  let : StarRing R := starRingOfComm
  let : TrivialStar R := ⟨fun _ ↦ rfl⟩
  apply ((G.posSemidef_lapMatrix R).submatrix ((↑) : s → V)).inv_apply_nonneg_of_offDiag_nonpos
  intro a b hab
  have hne := Subtype.val_injective.ne hab
  simpa [lapMatrix, degMatrix, hne] using neg_nonpos.mpr (G.adjMatrix_apply_nonneg (R := R) a b)

end SimpleGraph
