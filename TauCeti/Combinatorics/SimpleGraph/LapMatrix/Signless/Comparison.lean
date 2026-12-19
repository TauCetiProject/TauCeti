/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# The largest Laplacian and signless Laplacian eigenvalues

For a finite simple graph `G` with Laplacian `L` and signless Laplacian `Q`, the largest
Laplacian eigenvalue `ν₁` is at most the largest signless Laplacian eigenvalue `q₁`. For a
connected graph equality holds exactly when the graph is bipartite. Without connectivity the
equality case fails: the disjoint union of the `4`-cycle and the triangle has `ν₁ = q₁ = 4` and is
not bipartite.

The comparison rests on the quadratic forms `uᵀ L u = ∑_{xy ∈ E} (u_x - u_y)²` and
`|u|ᵀ Q |u| = ∑_{xy ∈ E} (|u_x| + |u_y|)²`, whose difference is a sum of nonnegative edge terms
that vanish exactly on the edges with `u_x u_y ≤ 0`. For a unit eigenvector `u` of `L` for `ν₁`
this gives `ν₁ ≤ |u|ᵀ Q |u| ≤ q₁`. If `G` is connected and `ν₁ = q₁`, then `|u|` is an
eigenvector of the irreducible nonnegative matrix `Q`, so it is strictly positive by the
Perron–Frobenius theorem, and the sign of `u` is a proper `2`-colouring. Conversely, for a
bipartite graph `L` and `Q` are conjugate by a diagonal sign matrix, so they have the same sorted
eigenvalues.

## Main results

* `SimpleGraph.dotProduct_mulVec_signlessLapMatrix_abs`: the identity
  `|u|ᵀ Q |u| = uᵀ L u + 2 ∑_{xy ∈ E} (|u_x u_y| + u_x u_y)`.
* `SimpleGraph.dotProduct_mulVec_lapMatrix_le_signlessLapMatrix_abs`: `uᵀ L u ≤ |u|ᵀ Q |u|`.
* `SimpleGraph.dotProduct_mulVec_lapMatrix_eq_signlessLapMatrix_abs_iff`: equality holds exactly
  when `u_x u_y ≤ 0` along every edge `xy`.
* `SimpleGraph.dotProduct_mulVec_signlessLapMatrix_le`: the Rayleigh bound
  `uᵀ Q u ≤ q₁ uᵀ u`.
* `SimpleGraph.IsBipartite.lapEigenvalues_eq_signlessLapEigenvalues`: a bipartite graph has the
  same sorted Laplacian and signless Laplacian eigenvalues.
* `SimpleGraph.largestLapEigenvalue_le_signlessLapEigenvalues`: `ν₁ ≤ q₁`, with equality for a
  connected graph if and only if it is bipartite.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 3.9.1(i), p. 50.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Quadratic forms at the absolute value -/

section Abs

variable {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]

/-- The signless Laplacian form at the entrywise absolute value: `|u|ᵀ Q |u|` is the Laplacian
form `uᵀ L u` plus `2 ∑_{xy ∈ E} (|u_x u_y| + u_x u_y)`. -/
theorem dotProduct_mulVec_signlessLapMatrix_abs (u : V → R) :
    |u| ⬝ᵥ (G.signlessLapMatrix R *ᵥ |u|) = u ⬝ᵥ (G.lapMatrix R *ᵥ u) +
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ |u x * u y| + u x * u y,
        fun _ _ ↦ by dsimp only; rw [mul_comm]⟩ e := by
  rw [dotProduct_mulVec_signlessLapMatrix_self, dotProduct_mulVec_lapMatrix_self, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.lift_mk, Pi.abs_apply, abs_mul]
    linear_combination sq_abs (u x) + sq_abs (u y)

omit [Fintype V] [DecidableEq V] in
/-- Each edge term `|u_x u_y| + u_x u_y` of `SimpleGraph.dotProduct_mulVec_signlessLapMatrix_abs`
is nonnegative. -/
private theorem lift_abs_mul_add_mul_nonneg (u : V → R) (e : Sym2 V) :
    0 ≤ Sym2.lift ⟨fun x y ↦ |u x * u y| + u x * u y,
      fun _ _ ↦ by dsimp only; rw [mul_comm]⟩ e := by
  induction e using Sym2.ind with | _ x y =>
    exact neg_le_iff_add_nonneg'.mp (neg_abs_le _)

/-- The Laplacian form is at most the signless Laplacian form at the entrywise absolute value:
`uᵀ L u ≤ |u|ᵀ Q |u|`. -/
theorem dotProduct_mulVec_lapMatrix_le_signlessLapMatrix_abs (u : V → R) :
    u ⬝ᵥ (G.lapMatrix R *ᵥ u) ≤ |u| ⬝ᵥ (G.signlessLapMatrix R *ᵥ |u|) := by
  rw [dotProduct_mulVec_signlessLapMatrix_abs, le_add_iff_nonneg_right]
  exact mul_nonneg zero_le_two (sum_nonneg fun e _ ↦ lift_abs_mul_add_mul_nonneg u e)

/-- `uᵀ L u = |u|ᵀ Q |u|` exactly when `u_x u_y ≤ 0` along every
edge `xy`. -/
theorem dotProduct_mulVec_lapMatrix_eq_signlessLapMatrix_abs_iff (u : V → R) :
    u ⬝ᵥ (G.lapMatrix R *ᵥ u) = |u| ⬝ᵥ (G.signlessLapMatrix R *ᵥ |u|) ↔
      ∀ ⦃x y⦄, G.Adj x y → u x * u y ≤ 0 := by
  have hs := fun e (_ : e ∈ G.edgeFinset) ↦ lift_abs_mul_add_mul_nonneg u e
  rw [dotProduct_mulVec_signlessLapMatrix_abs, left_eq_add, two_mul,
    add_eq_zero_iff_of_nonneg (sum_nonneg hs) (sum_nonneg hs), and_self,
    sum_eq_zero_iff_of_nonneg hs]
  refine ⟨fun h x y hxy ↦ ?_, fun h e he ↦ ?_⟩
  · have hxy := h s(x, y) (mem_edgeFinset.2 hxy)
    rw [Sym2.lift_mk] at hxy
    exact abs_eq_neg_self.mp (eq_neg_of_add_eq_zero_left hxy)
  · induction e using Sym2.ind with | _ x y =>
      simp only [Sym2.lift_mk]
      rw [abs_of_nonpos (h (mem_edgeFinset.1 he)), neg_add_cancel]

end Abs

/-! ### Comparison of the spectra -/

/-- **The variational upper bound for the largest signless Laplacian eigenvalue.** For every real
vector `x`, the quadratic form `xᵀ Q x` is at most `q₁ · xᵀ x`. -/
theorem dotProduct_mulVec_signlessLapMatrix_le [Nonempty V] (x : V → ℝ) :
    x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) ≤
      G.signlessLapEigenvalues ⟨0, Fintype.card_pos⟩ * (x ⬝ᵥ x) := by
  simpa [signlessLapEigenvalues_def] using
    ((G.isHermitian_signlessLapMatrix ℝ).re_star_dotProduct_mulVec_mem_Icc x).2

variable {G} in
/-- **Bipartite graphs are Laplacian–signless cospectral.** A bipartite graph has the same sorted
Laplacian and signless Laplacian eigenvalues, since `L` and `Q` are conjugate by the diagonal
sign matrix of a proper `2`-colouring. -/
theorem IsBipartite.lapEigenvalues_eq_signlessLapEigenvalues (hG : G.IsBipartite) :
    G.lapEigenvalues = G.signlessLapEigenvalues := by
  obtain ⟨c⟩ := hG
  let c' : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c
  have hS : diagonal (fun x ↦ if c' x then (-1 : ℝ) else 1) *
      diagonal (fun x ↦ if c' x then (-1 : ℝ) else 1) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext x
    split_ifs <;> norm_num
  rw [lapEigenvalues_def, signlessLapEigenvalues_def, IsHermitian.eigenvalues₀_eq_eigenvalues₀_iff,
    ← G.signDiagonal_mul_lapMatrix_mul_signDiagonal ℝ c', charpoly_mul_comm, ← Matrix.mul_assoc,
    hS, Matrix.one_mul]

variable {G} in
/-- A connected graph is bipartite if it carries a nonzero vector `u` with `u_x u_y ≤ 0` along
every edge whose entrywise absolute value is an eigenvector of `Q`: by the Perron–Frobenius
theorem `|u|` is strictly positive, so the sign of `u` is a proper `2`-colouring. -/
private theorem isBipartite_of_signlessLapMatrix_mulVec_abs_eq_smul (hG : G.Connected)
    {u : V → ℝ} (hu0 : u ≠ 0) {μ : ℝ} (hQ : G.signlessLapMatrix ℝ *ᵥ |u| = μ • |u|)
    (hedge : ∀ ⦃x y⦄, G.Adj x y → u x * u y ≤ 0) : G.IsBipartite := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨Coloring.mk (fun _ ↦ 0) fun {a b} hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩
  -- `Q` is irreducible, so its nonnegative eigenvector `|u|` is strictly positive.
  have hirr : (G.signlessLapMatrix ℝ).IsIrreducible :=
    (isIrreducible_adjMatrix_iff.2 hG).mono G.signlessLapMatrix_apply_nonneg fun i j h ↦ by
      have hij : i ≠ j := by rintro rfl; simp at h
      rwa [signlessLapMatrix_apply_of_ne _ hij]
  have hne (x : V) : u x ≠ 0 := by
    simpa using (hirr.pos_of_mulVec_eq_smul (abs_nonneg u)
      (fun h ↦ hu0 (funext fun x ↦ by simpa using congrFun h x)) hQ x).ne'
  refine ⟨Coloring.mk (fun x ↦ if 0 < u x then 0 else 1) fun {a b} hab ↦ ?_⟩
  rcases (hne a).lt_or_gt with ha | ha <;> rcases (hne b).lt_or_gt with hb | hb
  · exact absurd (hedge hab) (mul_pos_of_neg_of_neg ha hb).not_ge
  · simp [ha.not_gt, hb]
  · simp [ha, hb.not_gt]
  · exact absurd (hedge hab) (mul_pos ha hb).not_ge

/-- **Comparison with the signless Laplacian.** The largest Laplacian eigenvalue `ν₁` is at most
the largest signless Laplacian eigenvalue `q₁`; for a connected graph, `ν₁ = q₁` if and only if
the graph is bipartite. -/
theorem largestLapEigenvalue_le_signlessLapEigenvalues [Nonempty V] :
    G.largestLapEigenvalue ≤ G.signlessLapEigenvalues ⟨0, Fintype.card_pos⟩ ∧
    (G.Connected → (G.largestLapEigenvalue = G.signlessLapEigenvalues ⟨0, Fintype.card_pos⟩ ↔
      G.IsBipartite)) := by
  -- A nonzero eigenvector `u` of `L` for `ν₁`.
  obtain ⟨b, hb⟩ := (G.isHermitian_lapMatrix ℝ).exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  set u : V → ℝ := (b ⟨0, Fintype.card_pos⟩).ofLp
  have hu0 : u ≠ 0 := fun h ↦ b.orthonormal.ne_zero _ (by ext i; simpa using congrFun h i)
  have hform : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = G.largestLapEigenvalue * (u ⬝ᵥ u) := by
    have hu := hb ⟨0, Fintype.card_pos⟩
    simp only [RCLike.ofReal_real_eq_id, id] at hu
    rw [hu, largestLapEigenvalue_def, lapEigenvalues_def, dotProduct_smul, smul_eq_mul]
  have habs : |u| ⬝ᵥ |u| = u ⬝ᵥ u := sum_congr rfl fun x _ ↦ abs_mul_abs_self (u x)
  have hpos : 0 < u ⬝ᵥ u := (sum_nonneg fun x _ ↦ mul_self_nonneg (u x)).lt_of_ne
    (Ne.symm (dotProduct_self_eq_zero.not.2 hu0))
  -- The chain `ν₁ uᵀu = uᵀLu ≤ |u|ᵀQ|u| ≤ q₁ uᵀu`.
  have h₁ := G.dotProduct_mulVec_lapMatrix_le_signlessLapMatrix_abs u
  have h₂ := G.dotProduct_mulVec_signlessLapMatrix_le |u|
  rw [habs] at h₂
  refine ⟨le_of_mul_le_mul_right (hform ▸ h₁.trans h₂) hpos,
    fun hG ↦ ⟨fun heq ↦ isBipartite_of_signlessLapMatrix_mulVec_abs_eq_smul hG hu0
      (μ := G.signlessLapEigenvalues ⟨0, Fintype.card_pos⟩) ?_ ?_,
      fun hbip ↦ ?_⟩⟩
  -- If `ν₁ = q₁`, equality holds at both steps of the chain.
  · refine ((G.isHermitian_signlessLapMatrix ℝ).re_star_dotProduct_mulVec_eq_mul_iff_of_forall_le
      (fun y ↦ by simpa only [star_trivial, RCLike.re_to_real] using
        G.dotProduct_mulVec_signlessLapMatrix_le y) |u|).1 ?_
    simpa only [star_trivial, RCLike.re_to_real, habs] using
      le_antisymm h₂ (by rw [← heq, ← hform]; exact h₁)
  · exact (G.dotProduct_mulVec_lapMatrix_eq_signlessLapMatrix_abs_iff u).1
      (le_antisymm h₁ (h₂.trans (by rw [← heq, hform])))
  · rw [largestLapEigenvalue_def, hbip.lapEigenvalues_eq_signlessLapEigenvalues]

end SimpleGraph
