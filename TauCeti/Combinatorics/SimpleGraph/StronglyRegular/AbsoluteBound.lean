/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Multiplicity
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Spectrum
public import TauCeti.LinearAlgebra.Matrix.Rank.Hadamard

/-!
# The absolute bound for strongly regular graphs

A strongly regular graph with parameters `(n, k, ℓ, μ)` that is not complete and has
`0 < μ < k` satisfies `2 n ≤ f (f + 3)` and `2 n ≤ g (g + 3)`, where `f` and `g` are the
multiplicities of its restricted eigenvalues `r` and `s` (Seidel's absolute bound).

Let `A` be the real adjacency matrix and `J` the all-ones matrix. For `θ = r` and `θ' = s`, or
`θ = s` and `θ' = r`, we have `(A - θ I)(A - θ' I) = μ J`, so the columns of
`M = (A - k I)(A - θ' I) = μ J + (θ - k)(A - θ' I)` lie in the `θ`-eigenspace, of dimension `m`,
and `rk M ≤ m`. The matrix `M` is symmetric with `M² = (θ - k)(θ - θ') M`, its diagonal entries
are all equal and its off-diagonal entries take two values, one on edges and one on non-edges,
both different from the diagonal value. The absolute bound for such two-distance matrices,
`Matrix.two_mul_card_le_rank_mul_rank_add_three`, gives `2 n ≤ rk M (rk M + 3) ≤ m (m + 3)`.

## Main results

* `SimpleGraph.two_mul_card_le_of_isSRGWith`: Seidel's absolute bound.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §9.1.8,
  Theorem 10.6.7 and Corollary 10.6.8.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, Proposition 1.3.14.
-/

public section

noncomputable section

open Finset Matrix Module TauCeti

namespace SimpleGraph

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {k : ℕ} {θ θ' μ : ℝ}

/-- Two scalar shifts of the same matrix commute. -/
private lemma commute_sub_smul_one {R : Type*} [CommRing R] (A : Matrix V V R) (c d : R) :
    Commute (A - c • 1) (A - d • 1) :=
  ((Commute.refl A).sub_right ((Commute.one_right A).smul_right d)).sub_left
    (((Commute.one_left A).sub_right ((Commute.one_left 1).smul_right d)).smul_left c)

/-- If `(A - θ I)(A - θ' I) = μ J`, the columns of `(A - k I)(A - θ' I)` lie in the
`θ`-eigenspace. -/
private lemma adjMatrix_mul_eq_smul (hreg : G.IsRegularOfDegree k)
    (hθ : (G.adjMatrix ℝ - θ • 1) * (G.adjMatrix ℝ - θ' • 1) = μ • Matrix.of (fun _ _ ↦ 1)) :
    G.adjMatrix ℝ * ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) =
      θ • ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) := by
  have h := congrArg ((G.adjMatrix ℝ - (k : ℝ) • 1) * ·) hθ
  rw [mul_smul_comm, hreg.adjMatrix_sub_smul_one_mul_of_one, smul_zero, ← Matrix.mul_assoc,
    (commute_sub_smul_one _ _ _).eq, Matrix.mul_assoc, sub_mul, smul_mul_assoc, Matrix.one_mul,
    sub_eq_zero] at h
  exact h

/-- The matrix `M = (A - k I)(A - θ' I)` satisfies `M² = (θ - k)(θ - θ') M`. -/
private lemma mul_self_eq_smul (hreg : G.IsRegularOfDegree k)
    (hθ : (G.adjMatrix ℝ - θ • 1) * (G.adjMatrix ℝ - θ' • 1) = μ • Matrix.of (fun _ _ ↦ 1)) :
    ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) *
        ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) =
      ((θ - k) * (θ - θ')) • ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) := by
  have hAM := adjMatrix_mul_eq_smul hreg hθ
  set M := (G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1) with hM
  have h1 (t : ℝ) : (G.adjMatrix ℝ - t • 1) * M = (θ - t) • M := by
    rw [sub_mul, smul_mul_assoc, Matrix.one_mul, hAM, sub_smul]
  rw [hM, Matrix.mul_assoc, ← hM, h1, mul_smul_comm, h1, smul_smul, mul_comm]

/-- The entries of `(A - k I)(A - θ' I) = μ J + (θ - k)(A - θ' I)`. -/
private lemma mul_apply_eq (hθ : (G.adjMatrix ℝ - θ • 1) * (G.adjMatrix ℝ - θ' • 1) =
    μ • Matrix.of (fun _ _ ↦ 1)) (x z : V) :
    ((G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)) x z =
      μ + (θ - k) * (G.adjMatrix ℝ x z - θ' * (1 : Matrix V V ℝ) x z) := by
  have hM : (G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1) =
      μ • Matrix.of (fun _ _ ↦ 1) + (θ - k) • (G.adjMatrix ℝ - θ' • 1) := by
    rw [← hθ]
    simp only [sub_mul, smul_mul_assoc, Matrix.one_mul]
    module
  rw [hM]
  simp

/-- The bound `2 n ≤ m (m + 3)` for the multiplicity `m` of an eigenvalue `θ` of a regular graph
with `(A - θ I)(A - θ' I) = μ J`, under the nondegeneracy conditions of the matrix
`(A - k I)(A - θ' I)`. -/
private lemma two_mul_card_le_of_mul_eq (hreg : G.IsRegularOfDegree k)
    (hθ : (G.adjMatrix ℝ - θ • 1) * (G.adjMatrix ℝ - θ' • 1) = μ • Matrix.of (fun _ _ ↦ 1))
    (hθk : θ ≠ k) (hθθ' : θ ≠ θ') (h0 : θ' ≠ 0) (h1 : θ' ≠ -1) (hμ : (θ - k) * θ' ≠ μ) :
    2 * Fintype.card V ≤ G.adjEigenMultiplicity θ * (G.adjEigenMultiplicity θ + 3) := by
  have hAM := adjMatrix_mul_eq_smul hreg hθ
  have hMM := mul_self_eq_smul hreg hθ
  have hent := mul_apply_eq (k := k) hθ
  set M := (G.adjMatrix ℝ - (k : ℝ) • 1) * (G.adjMatrix ℝ - θ' • 1)
  have hθk' : θ - k ≠ 0 := sub_ne_zero.2 hθk
  have hdiag (x : V) : M x x = μ - (θ - k) * θ' := by
    rw [hent, adjMatrix_apply, ite_eq_right (G.irrefl (v := x)), one_apply_eq]
    ring
  have hsymm (x z : V) : M z x = M x z := by
    rw [hent, hent, (G.isSymm_adjMatrix (α := ℝ)).apply, (isSymm_one (n := V) (α := ℝ)).apply]
  have hrank : M.rank ≤ G.adjEigenMultiplicity θ := by
    rw [adjEigenMultiplicity_def, ← finrank_range_mulVecLin]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨y, rfl⟩
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hAM,
      smul_mulVec]
  have hbound := two_mul_card_le_rank_mul_rank_add_three hdiag
    (a := μ + (θ - k)) (b := μ) (e := (θ - k) * (θ - θ') * (μ - (θ - k) * θ'))
    (fun x z hxz ↦ by
      by_cases hadj : G.Adj x z
      · exact Or.inl (by simp [hent, hadj, hxz])
      · exact Or.inr (by simp [hent, hadj, hxz]))
    (fun h ↦ h1 (by
      have : (θ - k) * (θ' + 1) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hθk']))
    (fun h ↦ h0 (by
      have : (θ - k) * θ' = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hθk'))
    (fun z ↦ by
      have h := congr_fun₂ hMM z z
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hdiag z] at h
      rw [← h]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [sq, hsymm])
    (mul_ne_zero (mul_ne_zero hθk' (sub_ne_zero.2 hθθ')) (sub_ne_zero.2 hμ.symm))
  exact hbound.trans (Nat.mul_le_mul hrank (Nat.add_le_add_right hrank 3))

end Graph

variable {V : Type*} [Fintype V]

/-- **Seidel's absolute bound.** For a strongly regular graph with parameters `(n, k, ℓ, μ)` that
is not complete and has `0 < μ < k`, the multiplicities `f` of `r` and `g` of `s` satisfy
`2 n ≤ f (f + 3)` and `2 n ≤ g (g + 3)`. -/
theorem two_mul_card_le_of_isSRGWith {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hμk : μ < k) (hG : G ≠ ⊤) :
    2 * n ≤ adjEigenMultiplicity G (srgEigenvalueR k ℓ μ) *
        (adjEigenMultiplicity G (srgEigenvalueR k ℓ μ) + 3) ∧
      2 * n ≤ adjEigenMultiplicity G (srgEigenvalueS k ℓ μ) *
        (adjEigenMultiplicity G (srgEigenvalueS k ℓ μ) + 3) := by
  classical
  have hbot := h.ne_bot hμ hG
  have hΔ := srgDiscriminant_nonneg (ℓ := ℓ) hμk.le
  have hrs := h.adjMatrix_sub_srgEigenvalueR_mul_sub_srgEigenvalueS hΔ
  have hsr := (commute_sub_smul_one (G.adjMatrix ℝ) (srgEigenvalueS k ℓ μ)
    (srgEigenvalueR k ℓ μ)).eq.trans hrs
  have hlt := h.srgEigenvalueS_lt_srgEigenvalueR hG hbot
  have hrk := h.srgEigenvalueR_lt hμ hbot
  have hprod := srgEigenvalueR_mul_srgEigenvalueS hΔ
  have hk : (μ : ℝ) < k := by exact_mod_cast hμk
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hr : 0 < srgEigenvalueR k ℓ μ := by nlinarith
  have hs : srgEigenvalueS k ℓ μ < 0 := by nlinarith
  -- `s = -1` would force `ℓ = k - 1`, hence `n = k + 1`, but a noncomplete graph has more vertices.
  have hs1 : srgEigenvalueS k ℓ μ ≠ -1 := by
    intro hs1
    have hq := (sq_eq_iff_eq_srgEigenvalueR_or_eq_srgEigenvalueS hΔ).2 (Or.inr rfl)
    rw [hs1] at hq
    obtain ⟨u, -, -, -⟩ := ne_top_iff_exists_not_adj.1 hG
    have hp := h.param_eq_cast (R := ℝ) (h.card ▸ Fintype.card_pos_iff.2 ⟨u⟩)
    have h2 := h.two_mul_sub_add_two_le_of_ne_top hG
    have : (k : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : k + 2 ≤ n)
    nlinarith
  rw [← h.card]
  constructor
  · refine two_mul_card_le_of_mul_eq h.regular hrs hrk.ne hlt.ne' hs.ne hs1 fun he => hs1 ?_
    have : (k : ℝ) * (1 + srgEigenvalueS k ℓ μ) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left (by linarith : (0 : ℝ) < k).ne']
  · refine two_mul_card_le_of_mul_eq h.regular hsr (hlt.trans hrk).ne hlt.ne hr.ne'
      (by linarith) fun he => ?_
    nlinarith

end SimpleGraph
