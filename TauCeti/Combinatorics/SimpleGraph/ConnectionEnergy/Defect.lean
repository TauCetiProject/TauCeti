/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Basic
import TauCeti.Combinatorics.SimpleGraph.Dart.Basic

/-!
# The connection energies of a field and the defects of the connection matrix

Let `A` be a family of links on the edges of a finite simple graph `G`
(`SimpleGraph.IsLinkFamily`) and `D` a field of `n × n` vertex matrices. Transport along an edge
`i ~ j` sends `D j` to `A i j * D j * (A i j)ᴴ`. The *connection energy* `E₋` and the *opposite
energy* `E₊` of `D` sum, over the edges of `G`, the squared Frobenius norms
`‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2` and `‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2`: they measure how
far `D` is from being invariant, respectively anti-invariant, under transport.

For real or complex entries (`RCLike`) and a Hermitian field, both energies are read off the
connection matrix `H = Matrix.blockDiagonal D + A` (`TauCeti.connectionMatrix`): its
self-commutator and the Hermitian defect `H ^ 2 - Hᴴ ^ 2` of its square have squared Frobenius
norms

  `‖H * Hᴴ - Hᴴ * H‖ ^ 2 = 8 E₋`,  `‖H ^ 2 - Hᴴ ^ 2‖ ^ 2 = 8 E₊`.

Indeed `Hᴴ = Δ - A`, so the two defects are `2 (A Δ - Δ A)` and `2 (Δ A + A Δ)`. On an edge their
blocks are `2 (A i j * D j * (A i j)ᴴ ∓ D i) * A i j`, whose norm is unchanged by the unitary
`A i j`; every edge is counted once in each orientation. So `H` is normal exactly when `D` is
invariant under transport, and `H ^ 2` is Hermitian exactly when `D` is anti-invariant.

## Main definitions

* `SimpleGraph.connectionEnergy G A D`: the connection energy `E₋`, half the sum over ordered
  adjacent pairs of `‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2`.
* `SimpleGraph.oppositeEnergy G A D`: the opposite energy `E₊`, half the sum over ordered adjacent
  pairs of `‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2`.

## Main results

* `SimpleGraph.IsLinkFamily.connectionEnergy_eq_sum_edgeFinset`,
  `SimpleGraph.IsLinkFamily.oppositeEnergy_eq_sum_edgeFinset`: for `RCLike` entries, each energy
  is a sum of one term per edge, computed in either orientation.
* `TauCeti.connectionMatrix_mul_conjTranspose_sub_conjTranspose_mul`,
  `TauCeti.connectionMatrix_sq_sub_conjTranspose_sq`: the self-commutator and the Hermitian
  defect `H ^ 2 - Hᴴ ^ 2` of the square of the connection matrix are `2 (A Δ - Δ A)` and
  `2 (Δ A + A Δ)`.
* `‖H * Hᴴ - Hᴴ * H‖ ^ 2 = 8 E₋` for `RCLike` entries (in the namespace `SimpleGraph`):
  `IsLinkFamily.frobenius_norm_sq_connectionMatrix_mul_conjTranspose_sub_conjTranspose_mul`.
* `SimpleGraph.IsLinkFamily.frobenius_norm_sq_connectionMatrix_sq_sub_conjTranspose_sq`:
  `‖H ^ 2 - Hᴴ ^ 2‖ ^ 2 = 8 E₊` for `RCLike` entries.

## References

* J. Beasley, *Non-Normality Is Connection Energy*, v15, https://zenodo.org/records/23787997,
  and its Lean companion `dicipler-pixel/nonnormality-connection-energy-lean`, commit `b6d82acd`
  (`norm_sq_selfCommutator_div_eight` and
  `norm_sq_mul_self_sub_conjTranspose_mul_self_div_eight`).
* A. S. Bandeira, A. Singer and D. A. Spielman, *A Cheeger inequality for the graph connection
  Laplacian*, SIAM J. Matrix Anal. Appl. 34 (2013): the connection quadratic form.
-/

public section

noncomputable section

open Matrix Finset
open scoped Matrix Matrix.Norms.Frobenius

namespace TauCeti

variable {V n α : Type*} [Fintype V] [DecidableEq V] [Fintype n]

/-- **The self-commutator of a connection matrix.** For a Hermitian field `D` and skew-Hermitian
links `A`, the self-commutator of the connection matrix `H = Δ + A` is `2 (A Δ - Δ A)`: its block
over `(i, j)` is `2 (A i j * D j - D i * A i j)`. -/
theorem connectionMatrix_mul_conjTranspose_sub_conjTranspose_mul [NonUnitalNonAssocRing α]
    [StarAddMonoid α] {D : V → Matrix n n α}
    {A : Matrix V V (Matrix n n α)} (hD : ∀ i, (D i).IsHermitian) (hA : Aᴴ = -A) :
    connectionMatrix D A * (connectionMatrix D A)ᴴ -
        (connectionMatrix D A)ᴴ * connectionMatrix D A =
      connectionMatrix 0 (2 • (A * diagonal D - diagonal D * A)) := by
  have hD' : (fun i ↦ (D i)ᴴ) = D := funext fun i ↦ (hD i).eq
  rw [conjTranspose_connectionMatrix, hD', hA, connectionMatrix_mul, connectionMatrix_mul,
    ← connectionMatrix_sub, sub_self]
  congr 1
  simp only [mul_neg, neg_mul, two_nsmul]
  abel

/-- **The Hermitian defect of the square of a connection matrix.** For a Hermitian field `D`
and skew-Hermitian links `A`, `H ^ 2 - Hᴴ ^ 2 = 2 (Δ A + A Δ)` for the connection matrix
`H = Δ + A`: its block over `(i, j)` is `2 (D i * A i j + A i j * D j)`. -/
theorem connectionMatrix_sq_sub_conjTranspose_sq [Ring α] [StarAddMonoid α] [DecidableEq n]
    {D : V → Matrix n n α}
    {A : Matrix V V (Matrix n n α)} (hD : ∀ i, (D i).IsHermitian) (hA : Aᴴ = -A) :
    connectionMatrix D A ^ 2 - (connectionMatrix D A)ᴴ ^ 2 =
      connectionMatrix 0 (2 • (diagonal D * A + A * diagonal D)) := by
  have hD' : (fun i ↦ (D i)ᴴ) = D := funext fun i ↦ (hD i).eq
  rw [conjTranspose_connectionMatrix, hD', hA, sq, sq, connectionMatrix_mul, connectionMatrix_mul,
    ← connectionMatrix_sub, sub_self]
  congr 1
  noncomm_ring

end TauCeti

namespace SimpleGraph

open TauCeti

section Energy

variable {V n 𝕜 : Type*} [Fintype V] [Fintype n] [NonUnitalSeminormedRing 𝕜] [Star 𝕜]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The *connection energy* `E₋` of a field `D` of vertex matrices for the links `A`: half the
sum, over the ordered pairs of adjacent vertices, of `‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2`. For a
family of links with real or complex (`RCLike`) entries this is one term per edge
(`SimpleGraph.IsLinkFamily.connectionEnergy_eq_sum_edgeFinset`). -/
def connectionEnergy (A : Matrix V V (Matrix n n 𝕜)) (D : V → Matrix n n 𝕜) : ℝ :=
  (∑ i, ∑ j, if G.Adj i j then ‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2 else 0) / 2

/-- The *opposite energy* `E₊` of a field `D` of vertex matrices for the links `A`: half the sum,
over the ordered pairs of adjacent vertices, of `‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2`. For a
family of links with real or complex (`RCLike`) entries this is one term per edge
(`SimpleGraph.IsLinkFamily.oppositeEnergy_eq_sum_edgeFinset`). -/
def oppositeEnergy (A : Matrix V V (Matrix n n 𝕜)) (D : V → Matrix n n 𝕜) : ℝ :=
  (∑ i, ∑ j, if G.Adj i j then ‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2 else 0) / 2

/-- The connection energy is half the sum of `‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2` over the ordered
pairs of adjacent vertices. -/
theorem connectionEnergy_def (A : Matrix V V (Matrix n n 𝕜)) (D : V → Matrix n n 𝕜) :
    G.connectionEnergy A D =
      (∑ i, ∑ j, if G.Adj i j then ‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2 else 0) / 2 := (rfl)

/-- The opposite energy is half the sum of `‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2` over the ordered
pairs of adjacent vertices. -/
theorem oppositeEnergy_def (A : Matrix V V (Matrix n n 𝕜)) (D : V → Matrix n n 𝕜) :
    G.oppositeEnergy A D =
      (∑ i, ∑ j, if G.Adj i j then ‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2 else 0) / 2 := (rfl)

/-- Twice the connection energy is the sum of `‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2` over the ordered
pairs of adjacent vertices. -/
theorem two_mul_connectionEnergy (A : Matrix V V (Matrix n n 𝕜)) (D : V → Matrix n n 𝕜) :
    2 * G.connectionEnergy A D =
      ∑ i, ∑ j, if G.Adj i j then ‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2 else 0 := by
  rw [connectionEnergy_def, mul_div_cancel₀ _ two_ne_zero]

/-- Twice the opposite energy is the sum of `‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2` over the ordered
pairs of adjacent vertices. -/
theorem two_mul_oppositeEnergy (A : Matrix V V (Matrix n n 𝕜)) (D : V → Matrix n n 𝕜) :
    2 * G.oppositeEnergy A D =
      ∑ i, ∑ j, if G.Adj i j then ‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2 else 0 := by
  rw [oppositeEnergy_def, mul_div_cancel₀ _ two_ne_zero]

/-- The connection energy is nonnegative. -/
theorem connectionEnergy_nonneg (A : Matrix V V (Matrix n n 𝕜)) (D : V → Matrix n n 𝕜) :
    0 ≤ G.connectionEnergy A D := by
  rw [connectionEnergy_def]
  exact div_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    zero_le_two

/-- The opposite energy is nonnegative. -/
theorem oppositeEnergy_nonneg (A : Matrix V V (Matrix n n 𝕜)) (D : V → Matrix n n 𝕜) :
    0 ≤ G.oppositeEnergy A D := by
  rw [oppositeEnergy_def]
  exact div_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    zero_le_two

end Energy

variable {V n 𝕜 : Type*} [Fintype V] [Fintype n] [RCLike 𝕜] {G : SimpleGraph V}
  [DecidableRel G.Adj]

namespace IsLinkFamily

variable [DecidableEq n] {A : Matrix V V (Matrix n n 𝕜)}

/-- **The connection energy as a sum over edges.** The connection energy is the sum over the
edges `s(i, j)` of `‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2`, computed in either orientation `i → j`
or `j → i` (the two agree by `SimpleGraph.IsLinkFamily.frobenius_norm_sub_conj_swap`): `f` may
choose the orientation edge by edge. -/
theorem connectionEnergy_eq_sum_edgeFinset (hA : G.IsLinkFamily A) (D : V → Matrix n n 𝕜)
    {f : Sym2 V → ℝ}
    (hf : ∀ ⦃i j⦄, G.Adj i j → f s(i, j) = ‖D i - A i j * D j * (A i j)ᴴ‖ ^ 2 ∨
      f s(i, j) = ‖D j - A j i * D i * (A j i)ᴴ‖ ^ 2) :
    G.connectionEnergy A D = ∑ e ∈ G.edgeFinset, f e := by
  rw [connectionEnergy_def]
  exact sum_sum_ite_adj_div_two_eq_sum_edgeFinset
    (fun _ _ h ↦ by rw [hA.frobenius_norm_sub_conj_swap h]) hf

/-- **The opposite energy as a sum over edges.** The opposite energy is the sum over the edges
`s(i, j)` of `‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2`, computed in either orientation `i → j` or
`j → i` (the two agree by `SimpleGraph.IsLinkFamily.frobenius_norm_add_conj_swap`): `f` may
choose the orientation edge by edge. -/
theorem oppositeEnergy_eq_sum_edgeFinset (hA : G.IsLinkFamily A) (D : V → Matrix n n 𝕜)
    {f : Sym2 V → ℝ}
    (hf : ∀ ⦃i j⦄, G.Adj i j → f s(i, j) = ‖D i + A i j * D j * (A i j)ᴴ‖ ^ 2 ∨
      f s(i, j) = ‖D j + A j i * D i * (A j i)ᴴ‖ ^ 2) :
    G.oppositeEnergy A D = ∑ e ∈ G.edgeFinset, f e := by
  rw [oppositeEnergy_def]
  exact sum_sum_ite_adj_div_two_eq_sum_edgeFinset
    (fun _ _ h ↦ by rw [hA.frobenius_norm_add_conj_swap h]) hf

/-- The squared Frobenius norm of the flattening of `2 • B` is eight times half the sum of
`‖B i j‖ ^ 2`, when `B` vanishes off the edges and its edge blocks have norm `g i j`. -/
private theorem frobenius_norm_sq_connectionMatrix_two_smul [DecidableEq V]
    {B : Matrix V V (Matrix n n 𝕜)}
    {g : V → V → ℝ} (hB : ∀ ⦃i j⦄, ¬G.Adj i j → B i j = 0)
    (hg : ∀ ⦃i j⦄, G.Adj i j → ‖B i j‖ = g i j) :
    ‖connectionMatrix 0 (2 • B)‖ ^ 2 =
      8 * ((∑ i, ∑ j, if G.Adj i j then g i j ^ 2 else 0) / 2) := by
  have hterm (i j : V) :
      ‖(diagonal (0 : V → Matrix n n 𝕜) + 2 • B) i j‖ ^ 2 =
        4 * if G.Adj i j then g i j ^ 2 else 0 := by
    rw [diagonal_zero', zero_add, Matrix.smul_apply, RCLike.norm_nsmul 𝕜, nsmul_eq_mul, mul_pow]
    split_ifs with h
    · rw [hg h]
      norm_num
    · rw [hB h, norm_zero]
      norm_num
  simp_rw [frobenius_norm_sq_connectionMatrix, hterm, ← mul_sum]
  ring

variable [DecidableEq V] {D : V → Matrix n n 𝕜}

/-- **The self-commutator measures the connection energy.** For a family of links `A` with
`RCLike` entries and a Hermitian field `D`, the connection matrix `H = Δ + A` satisfies
`‖H * Hᴴ - Hᴴ * H‖ ^ 2 = 8 E₋`. -/
theorem frobenius_norm_sq_connectionMatrix_mul_conjTranspose_sub_conjTranspose_mul
    (hA : G.IsLinkFamily A) (hD : ∀ i, (D i).IsHermitian) :
    ‖connectionMatrix D A * (connectionMatrix D A)ᴴ -
        (connectionMatrix D A)ᴴ * connectionMatrix D A‖ ^ 2 = 8 * G.connectionEnergy A D := by
  rw [connectionMatrix_mul_conjTranspose_sub_conjTranspose_mul hD hA.conjTranspose_eq_neg,
    connectionEnergy_def]
  refine frobenius_norm_sq_connectionMatrix_two_smul (fun i j h ↦ ?_) fun i j h ↦ ?_
  · rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, hA.apply_eq_zero h, Matrix.zero_mul,
      Matrix.mul_zero, sub_zero]
  · rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, hA.frobenius_norm_mul_sub_mul h]

/-- **The Hermitian defect of the square measures the opposite energy.** For a family of links
`A` with `RCLike` entries and a Hermitian field `D`, the connection matrix `H = Δ + A` satisfies
`‖H ^ 2 - Hᴴ ^ 2‖ ^ 2 = 8 E₊`. -/
theorem frobenius_norm_sq_connectionMatrix_sq_sub_conjTranspose_sq (hA : G.IsLinkFamily A)
    (hD : ∀ i, (D i).IsHermitian) :
    ‖connectionMatrix D A ^ 2 - (connectionMatrix D A)ᴴ ^ 2‖ ^ 2 = 8 * G.oppositeEnergy A D := by
  rw [connectionMatrix_sq_sub_conjTranspose_sq hD hA.conjTranspose_eq_neg, oppositeEnergy_def]
  refine frobenius_norm_sq_connectionMatrix_two_smul (fun i j h ↦ ?_) fun i j h ↦ ?_
  · rw [Matrix.add_apply, mul_diagonal, diagonal_mul, hA.apply_eq_zero h, Matrix.zero_mul,
      Matrix.mul_zero, add_zero]
  · rw [Matrix.add_apply, mul_diagonal, diagonal_mul, hA.frobenius_norm_mul_add_mul h]

end IsLinkFamily

end SimpleGraph
