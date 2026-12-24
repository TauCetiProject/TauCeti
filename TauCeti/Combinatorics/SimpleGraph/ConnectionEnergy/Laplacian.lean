/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Defect
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Signless.Basic

/-!
# Connection energies, vertex degrees and graph Laplacians

Let `A` be a family of links on the edges of a finite simple graph `G`
(`SimpleGraph.IsLinkFamily`), with real or complex entries. The connection energy `E₋` and the
opposite energy `E₊` of a field `D` of vertex matrices generalize the quadratic forms of the
Laplacian `L` and of the signless Laplacian `Q` of `G`. Their sum does not depend on the links:

  `E₋ + E₊ = 2 ∑ i, deg(i) ‖D i‖ ^ 2`,

by the parallelogram law on each edge, just as `L + Q` is twice the degree matrix.

A field of real scalar matrices `D i = d i • 1` is not changed by unitary conjugation, so its
energies do not depend on the links either: they are `dᵀ L d` and `dᵀ Q d`, times the size of the
fibre. In particular, for one-dimensional fibres every Hermitian field is of this form, and `E₋`
and `E₊` are the quadratic forms of `L` and `Q`.

## Main results

* `SimpleGraph.IsLinkFamily.connectionEnergy_add_oppositeEnergy`: the two energies of a field add
  up to `2 ∑ i, deg(i) ‖D i‖ ^ 2`.
* `SimpleGraph.IsLinkFamily.connectionEnergy_ofReal_smul_one`,
  `SimpleGraph.IsLinkFamily.oppositeEnergy_ofReal_smul_one`: the energies of a field of real scalar
  matrices are the quadratic forms of `L` and `Q`, times the size of the fibre.
* `SimpleGraph.IsLinkFamily.connectionEnergy_eq_dotProduct_mulVec_lapMatrix`,
  `SimpleGraph.IsLinkFamily.oppositeEnergy_eq_dotProduct_mulVec_signlessLapMatrix`: for
  one-dimensional fibres, the energies of a Hermitian field are the quadratic forms of `L` and `Q`.

## References

* J. Beasley, *Non-Normality Is Connection Energy*, v15, https://zenodo.org/records/23787997,
  and its Lean companion `dicipler-pixel/nonnormality-connection-energy-lean`, commit `b6d82acd`
  (`connectionEnergy_add_oppositeEnergy_eq_degree`).
* A. S. Bandeira, A. Singer and D. A. Spielman, *A Cheeger inequality for the graph connection
  Laplacian*, SIAM J. Matrix Anal. Appl. 34 (2013): the connection quadratic form.
-/

public section

open Matrix Finset
open scoped Matrix Matrix.Norms.Frobenius

namespace SimpleGraph.IsLinkFamily

variable {V n 𝕜 : Type*} [Fintype V] [Fintype n] [DecidableEq n] [RCLike 𝕜] {G : SimpleGraph V}
  [DecidableRel G.Adj] {A : Matrix V V (Matrix n n 𝕜)}

/-- **The degree budget.** The connection energy and the opposite energy of any field `D` of
vertex matrices add up to `2 ∑ i, deg(i) ‖D i‖ ^ 2`, whatever the links. -/
theorem connectionEnergy_add_oppositeEnergy (hA : G.IsLinkFamily A) (D : V → Matrix n n 𝕜) :
    G.connectionEnergy A D + G.oppositeEnergy A D = 2 * ∑ i, (G.degree i : ℝ) * ‖D i‖ ^ 2 := by
  classical
  have hterm (i j : V) :
      ((if G.Adj i j then ‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2 else 0) +
        if G.Adj i j then ‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2 else 0) =
        2 * if G.Adj i j then ‖D i‖ ^ 2 + ‖D j‖ ^ 2 else 0 := by
    split_ifs with h
    · have := parallelogram_law_with_norm 𝕜 (D i) (A i j * D j * (A i j)ᴴ)
      rw [hA.frobenius_norm_conj h] at this
      linarith
    · simp
  have hdeg := G.sum_sum_ite_adj_sq_add_sq fun i ↦ ‖D i‖
  rw [dotProduct_mulVec_degMatrix] at hdeg
  rw [connectionEnergy_def, oppositeEnergy_def, ← add_div]
  simp_rw [← sum_add_distrib, hterm, ← mul_sum, hdeg]
  simp only [sq, mul_assoc]
  ring

section Scalar

variable [DecidableEq V]

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
/-- The links on an edge act trivially on the scalar matrices. -/
private theorem mul_smul_one_mul_conjTranspose (hA : G.IsLinkFamily A) {i j : V} (h : G.Adj i j)
    (c : 𝕜) : A i j * (c • 1) * (A i j)ᴴ = c • 1 := by
  rw [mul_smul_one, smul_mul_assoc, hA.mul_conjTranspose_self h]

/-- The squared Frobenius norm of a real scalar matrix. -/
private theorem frobenius_norm_sq_ofReal_smul_one (c : ℝ) :
    ‖(c : 𝕜) • (1 : Matrix n n 𝕜)‖ ^ 2 = Fintype.card n * c ^ 2 := by
  simp [frobenius_norm_sq_eq_sum_norm_sq, Matrix.one_apply, apply_ite]

/-- The connection energy of a field of real scalar matrices `d i • 1` is the quadratic form
`dᵀ L d` of the Laplacian, times the size of the fibre. -/
theorem connectionEnergy_ofReal_smul_one (hA : G.IsLinkFamily A) (d : V → ℝ) :
    G.connectionEnergy A (fun i ↦ (d i : 𝕜) • 1) =
      Fintype.card n * (d ⬝ᵥ (G.lapMatrix ℝ *ᵥ d)) := by
  rw [dotProduct_mulVec_lapMatrix_self, mul_sum]
  refine hA.connectionEnergy_eq_sum_edgeFinset _ fun i j h ↦ .inl ?_
  rw [hA.mul_smul_one_mul_conjTranspose h, ← sub_smul, ← RCLike.ofReal_sub,
    frobenius_norm_sq_ofReal_smul_one, Sym2.lift_mk]

/-- The opposite energy of a field of real scalar matrices `d i • 1` is the quadratic form
`dᵀ Q d` of the signless Laplacian, times the size of the fibre. -/
theorem oppositeEnergy_ofReal_smul_one (hA : G.IsLinkFamily A) (d : V → ℝ) :
    G.oppositeEnergy A (fun i ↦ (d i : 𝕜) • 1) =
      Fintype.card n * (d ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ d)) := by
  rw [dotProduct_mulVec_signlessLapMatrix_self, mul_sum]
  refine hA.oppositeEnergy_eq_sum_edgeFinset _ fun i j h ↦ .inl ?_
  rw [hA.mul_smul_one_mul_conjTranspose h, ← add_smul, ← RCLike.ofReal_add,
    frobenius_norm_sq_ofReal_smul_one, Sym2.lift_mk]

variable [Unique n] {D : V → Matrix n n 𝕜}

omit [Fintype V] [Fintype n] [DecidableEq V] in
/-- A Hermitian field with one-dimensional fibres is the field of scalar matrices of the real
parts of its entries. -/
private theorem eq_ofReal_re_smul_one (hD : ∀ i, (D i).IsHermitian) :
    D = fun i ↦ (RCLike.re (D i default default) : 𝕜) • 1 := by
  funext i
  ext a b
  rw [Unique.eq_default a, Unique.eq_default b, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
    mul_one, (hD i).coe_re_apply_self]

/-- **The Laplacian form as a connection energy.** For one-dimensional fibres, the connection
energy of a Hermitian field with entries `d i` is `dᵀ L d`, whatever the links. -/
theorem connectionEnergy_eq_dotProduct_mulVec_lapMatrix (hA : G.IsLinkFamily A)
    (hD : ∀ i, (D i).IsHermitian) :
    G.connectionEnergy A D =
      (fun i ↦ RCLike.re (D i default default)) ⬝ᵥ
        (G.lapMatrix ℝ *ᵥ fun i ↦ RCLike.re (D i default default)) := by
  conv_lhs => rw [eq_ofReal_re_smul_one hD]
  rw [hA.connectionEnergy_ofReal_smul_one, Fintype.card_unique, Nat.cast_one, one_mul]

/-- **The signless Laplacian form as an opposite energy.** For one-dimensional fibres, the
opposite energy of a Hermitian field with entries `d i` is `dᵀ Q d`, whatever the links. -/
theorem oppositeEnergy_eq_dotProduct_mulVec_signlessLapMatrix (hA : G.IsLinkFamily A)
    (hD : ∀ i, (D i).IsHermitian) :
    G.oppositeEnergy A D =
      (fun i ↦ RCLike.re (D i default default)) ⬝ᵥ
        (G.signlessLapMatrix ℝ *ᵥ fun i ↦ RCLike.re (D i default default)) := by
  conv_lhs => rw [eq_ofReal_re_smul_one hD]
  rw [hA.oppositeEnergy_ofReal_smul_one, Fintype.card_unique, Nat.cast_one, one_mul]

end Scalar

end SimpleGraph.IsLinkFamily
