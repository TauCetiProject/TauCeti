/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Weighted
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sandwich
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThreeForms

/-!
# The ratio bound for the Lovász theta function

For a `d`-regular finite simple graph `G` on `n` vertices with smallest adjacency eigenvalue
`λₙ = SimpleGraph.smallestEigenvalue G`, Lovász's ratio bound states that

`ϑ(G) * (d - λₙ) ≤ n * (-λₙ)`,

and hence `ϑ(G) ≤ n * (-λₙ) / (d - λₙ)` when `d ≠ 0`. By the sandwich theorem
(`SimpleGraph.indepNum_le_lovaszTheta`), `α(G) ≤ ϑ(G)`, so this strengthens Hoffman's ratio bound on
the independence number (`SimpleGraph.indepNum_mul_le`). Combined with the complement inequality
`n ≤ ϑ(G) * ϑ(Gᶜ)` (`SimpleGraph.card_le_lovaszTheta_mul_compl`), it yields the dual lower bound
`d - λₙ ≤ (-λₙ) * ϑ(Gᶜ)`, and hence `1 + d / (-λₙ) ≤ ϑ(Gᶜ)` for every `d`-regular graph,
strengthening Hoffman's eigenvalue lower bound on the chromatic number.

The proof works more generally for any weighted adjacency matrix `B` of `G`
(`SimpleGraph.IsWeightedAdjMatrix`) with constant row sums `b` and Rayleigh lower bound
`θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)`. Whenever `θ < b`, setting `x = -n / (b - θ)` and
`t = n * (-θ) / (b - θ)` produces the matrix `A = J + x • B`, which equals `1` at every nonadjacent
pair since `B` vanishes there. Decomposing any `y : V → ℝ` into its mean part `c • 1` and its
zero-sum orthogonal component `z` gives

`y ⬝ᵥ ((t • 1 - A) *ᵥ y) = (n / (b - θ)) * (z ⬝ᵥ (B *ᵥ z) - θ * (z ⬝ᵥ z)) ≥ 0`,

so `t • 1 - A` is positive semidefinite and `ϑ(G) ≤ t` by the eigenvalue form of `ϑ`
(`SimpleGraph.lovaszTheta_le_of_posSemidef_smul_one_sub`).

## Main results

* `SimpleGraph.IsWeightedAdjMatrix.lovaszTheta_mul_le_of_rowSum`: the weighted ratio bound
  `ϑ(G) * (b - θ) ≤ n * (-θ)` for any weighted adjacency matrix with constant row sums `b` and
  Rayleigh lower bound `θ`.
* `SimpleGraph.IsWeightedAdjMatrix.lovaszTheta_le_of_rowSum`,
  `SimpleGraph.IsWeightedAdjMatrix.lovaszTheta_le_of_rowSum_eigenvalues`: divided forms when
  `θ < b`.
* `SimpleGraph.IsWeightedAdjMatrix.sub_le_neg_mul_lovaszTheta_compl_of_rowSum`: the dual complement
  bound `b - θ ≤ (-θ) * ϑ(Gᶜ)`.
* `SimpleGraph.lovaszTheta_mul_le_of_le_smallestEigenvalue`, `SimpleGraph.lovaszTheta_mul_le`: the
  ratio bound `ϑ(G) * (d - λₙ) ≤ n * (-λₙ)` for `d`-regular graphs.
* `SimpleGraph.lovaszTheta_le_of_isRegularOfDegree`: the divided form
  `ϑ(G) ≤ n * (-λₙ) / (d - λₙ)` for `d ≠ 0`.
* `SimpleGraph.sub_smallestEigenvalue_le_neg_mul_lovaszTheta_compl`,
  `SimpleGraph.one_add_div_le_lovaszTheta_compl_of_isRegularOfDegree`: the dual lower bounds on
  `ϑ(Gᶜ)` for `d`-regular graphs.

## References

* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §24, Lemma 24, (24.2),
  pp. 27–28.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7,
  Theorem 9.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V]

namespace IsWeightedAdjMatrix

variable {G : SimpleGraph V} {B : Matrix V V ℝ}

/-- Every Rayleigh lower bound of a weighted adjacency matrix on a nonempty vertex type is
nonpositive, since the diagonal vanishes. -/
private theorem rayleigh_nonpos [Nonempty V] (hB : G.IsWeightedAdjMatrix B) {θ : ℝ}
    (hθ : ∀ x : V → ℝ, θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x) : θ ≤ 0 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h := hθ (Pi.single v₀ 1)
  simpa [dotProduct, mulVec, Pi.single_apply, hB.diag_eq_zero v₀] using h

/-- For a matrix with constant row sums `b` on a nonempty vertex type, every Rayleigh lower bound
satisfies `θ ≤ b`. -/
private theorem rayleigh_le_rowSum [Nonempty V] {b θ : ℝ} (hrow : ∀ v, ∑ w, B v w = b)
    (hθ : ∀ x : V → ℝ, θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x) : θ ≤ b := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have h := hθ 1
  have hB1 : B *ᵥ (1 : V → ℝ) = fun _ ↦ b := by
    ext v
    simp [mulVec, dotProduct, hrow v]
  have h1 : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by simp [dotProduct]
  have h2 : (1 : V → ℝ) ⬝ᵥ (B *ᵥ 1) = Fintype.card V * b := by
    simp [hB1, dotProduct]
  rw [h1, h2] at h
  exact le_of_mul_le_mul_right (by linarith) hn

/-- Orthogonal decomposition of the quadratic form of `t • 1 - (J + x • B)` along the all-ones
vector `1` and its zero-sum orthogonal complement `z = y - c • 1`. -/
private theorem ratioBound_quadForm [Nonempty V] [DecidableEq V]
    (hB : B.IsHermitian) {b t x : ℝ} (hrow : ∀ v, ∑ w, B v w = b) (y : V → ℝ) :
    let n : ℝ := Fintype.card V
    let c : ℝ := (∑ v, y v) / n
    let z : V → ℝ := y - c • (1 : V → ℝ)
    y ⬝ᵥ ((t • (1 : Matrix V V ℝ) - ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) + x • B)) *ᵥ y) =
      c ^ 2 * n * (t - n - x * b) + (t * (z ⬝ᵥ z) - x * (z ⬝ᵥ (B *ᵥ z))) := by
  intro n c z
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB1 : B *ᵥ (1 : V → ℝ) = b • (1 : V → ℝ) := by
    ext v; simp [mulVec, dotProduct, hrow v]
  have h1z : (1 : V → ℝ) ⬝ᵥ z = 0 := by
    have hsum : ∑ v, z v = 0 := by
      simp only [z, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, c]
      exact sub_eq_zero.2 (mul_div_cancel₀ _ hn).symm
    simpa [dotProduct] using hsum
  have hz1 : z ⬝ᵥ (1 : V → ℝ) = 0 := by rw [dotProduct_comm, h1z]
  have hBT : Bᵀ = B := by simpa [conjTranspose_eq_transpose_of_trivial] using hB.eq
  have h1Bz : (1 : V → ℝ) ⬝ᵥ (B *ᵥ z) = 0 := by
    rw [dotProduct_mulVec, show (1 : V → ℝ) ᵥ* B = B *ᵥ 1 by rw [← vecMul_transpose, hBT],
      hB1, smul_dotProduct, h1z, smul_zero]
  have hy_eq : y = c • (1 : V → ℝ) + z := (add_sub_cancel _ _).symm
  have h11 : (1 : V → ℝ) ⬝ᵥ 1 = n := by simp [dotProduct, n]
  have hyy : y ⬝ᵥ y = c ^ 2 * n + z ⬝ᵥ z := by
    conv_lhs => rw [hy_eq]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h11, h1z, hz1]
    ring
  have hyJy : y ⬝ᵥ ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ y) = c ^ 2 * n ^ 2 := by
    have hJy : (Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ y = (c * n) • (1 : V → ℝ) := by
      ext v; simp [mulVec, dotProduct, c, div_mul_cancel₀ _ hn]
    rw [hJy, dotProduct_smul, dotProduct_one, smul_eq_mul,
      show ∑ v, y v = c * n by simp [c, div_mul_cancel₀ _ hn]]
    ring
  have hyBy : y ⬝ᵥ (B *ᵥ y) = c ^ 2 * n * b + z ⬝ᵥ (B *ᵥ z) := by
    conv_lhs => rw [hy_eq]
    simp only [mulVec_add, mulVec_smul, hB1, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h11, hz1, h1Bz]
    ring
  simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul, hyy, hyJy, hyBy]
  ring

/-- **Spectral certificate for the weighted ratio bound.** For a weighted adjacency matrix `B` of
`G` with constant row sums `b` and Rayleigh lower bound `θ < b`, the matrix
`t • 1 - (J + x • B)` with `t = n (-θ) / (b - θ)` and `x = -n / (b - θ)` is positive
semidefinite. -/
private theorem posSemidef_ratioBound_smul_one_sub [Nonempty V] [DecidableEq V]
    (hB : G.IsWeightedAdjMatrix B) {b θ : ℝ} (hrow : ∀ v, ∑ w, B v w = b)
    (hθ : ∀ x : V → ℝ, θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x) (hθb : θ < b) :
    let n : ℝ := Fintype.card V
    let t : ℝ := n * (-θ) / (b - θ)
    let x : ℝ := -n / (b - θ)
    (t • (1 : Matrix V V ℝ) - ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) + x • B)).PosSemidef := by
  intro n t x
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hd : 0 < b - θ := sub_pos.2 hθb
  have hJ : (Matrix.of fun _ _ : V ↦ (1 : ℝ)).IsHermitian := by ext i j; simp
  have hM : (t • (1 : Matrix V V ℝ) - ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) + x • B)).IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.all t)).sub
      (hJ.add (hB.isHermitian.smul (IsSelfAdjoint.all x)))
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM, fun y ↦ ?_⟩
  set z : V → ℝ := y - ((∑ v, y v) / n) • (1 : V → ℝ)
  have hform : y ⬝ᵥ ((t • (1 : Matrix V V ℝ) -
      ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) + x • B)) *ᵥ y) =
      (n / (b - θ)) * (z ⬝ᵥ (B *ᵥ z) - θ * (z ⬝ᵥ z)) := by
    rw [ratioBound_quadForm hB.isHermitian hrow y]
    simp only [t, x, z]
    field_simp [hd.ne']
    ring
  simpa only [star_trivial, hform] using mul_nonneg (div_nonneg hn.le hd.le) (sub_nonneg.2 (hθ z))

/-- **Weighted ratio bound for the Lovász theta function.** If a weighted adjacency matrix `B` of
`G` has constant row sums `b` and Rayleigh lower bound `θ`, then
`ϑ(G) * (b - θ) ≤ n * (-θ)`, where `n` is the number of vertices. -/
theorem lovaszTheta_mul_le_of_rowSum (hB : G.IsWeightedAdjMatrix B) {b θ : ℝ}
    (hrow : ∀ v, ∑ w, B v w = b) (hθ : ∀ x : V → ℝ, θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x) :
    G.lovaszTheta * (b - θ) ≤ Fintype.card V * -θ := by
  by_cases hV : IsEmpty V
  · rw [G.lovaszTheta_of_isEmpty, Fintype.card_eq_zero]
    simp
  have : Nonempty V := not_isEmpty_iff.1 hV
  have hθ0 : θ ≤ 0 := hB.rayleigh_nonpos hθ
  have hθb : θ ≤ b := rayleigh_le_rowSum hrow hθ
  rcases hθb.eq_or_lt with rfl | hlt
  · simp only [sub_self, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.2 hθ0)
  · classical
    set n : ℝ := (Fintype.card V : ℝ)
    set t : ℝ := n * (-θ) / (b - θ)
    set x : ℝ := -n / (b - θ)
    have hpsd := hB.posSemidef_ratioBound_smul_one_sub hrow hθ hlt
    have hAG : ∀ i j, ¬G.Adj i j → ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) + x • B) i j = 1 := by
      intro i j hij
      simp [hB.apply_eq_zero_of_not_adj hij]
    have hle : G.lovaszTheta ≤ t := G.lovaszTheta_le_of_posSemidef_smul_one_sub hAG hpsd
    exact (le_div_iff₀ (sub_pos.2 hlt)).1 hle

/-- **Weighted ratio bound for `ϑ` (divided form).** If a weighted adjacency matrix `B` of `G` has
constant row sums `b` and Rayleigh lower bound `θ < b`, then `ϑ(G) ≤ n * (-θ) / (b - θ)`. -/
theorem lovaszTheta_le_of_rowSum (hB : G.IsWeightedAdjMatrix B) {b θ : ℝ}
    (hrow : ∀ v, ∑ w, B v w = b) (hθ : ∀ x : V → ℝ, θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x) (hθb : θ < b) :
    G.lovaszTheta ≤ Fintype.card V * (-θ) / (b - θ) :=
  (le_div_iff₀ (sub_pos.2 hθb)).2 (hB.lovaszTheta_mul_le_of_rowSum hrow hθ)

/-- **Weighted ratio bound for `ϑ` via the least eigenvalue.** If a weighted adjacency matrix `B`
of `G` has constant row sums `b` and least eigenvalue `θ < b`, then
`ϑ(G) ≤ n * (-θ) / (b - θ)`. -/
theorem lovaszTheta_le_of_rowSum_eigenvalues [Nonempty V] [DecidableEq V]
    (hB : G.IsWeightedAdjMatrix B) {b : ℝ} (hrow : ∀ v, ∑ w, B v w = b)
    (hθb : hB.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < b) :
    G.lovaszTheta ≤ Fintype.card V *
        (-hB.isHermitian.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) /
      (b - hB.isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :=
  hB.lovaszTheta_le_of_rowSum hrow
    (fun x ↦ by simpa using (hB.isHermitian.re_star_dotProduct_mulVec_mem_Icc x).1) hθb

/-- **Dual complement bound for weighted adjacency matrices.** On a nonempty vertex type, if a
weighted adjacency matrix `B` of `G` has constant row sums `b` and Rayleigh lower bound `θ`, then
`b - θ ≤ (-θ) * ϑ(Gᶜ)`. -/
theorem sub_le_neg_mul_lovaszTheta_compl_of_rowSum [Nonempty V] (hB : G.IsWeightedAdjMatrix B)
    {b θ : ℝ} (hrow : ∀ v, ∑ w, B v w = b) (hθ : ∀ x : V → ℝ, θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x) :
    b - θ ≤ -θ * Gᶜ.lovaszTheta := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hθb : 0 ≤ b - θ := sub_nonneg.2 (rayleigh_le_rowSum hrow hθ)
  have hcompl : (Fintype.card V : ℝ) ≤ G.lovaszTheta * Gᶜ.lovaszTheta :=
    G.card_le_lovaszTheta_mul_compl
  have hratio : G.lovaszTheta * (b - θ) ≤ Fintype.card V * -θ :=
    hB.lovaszTheta_mul_le_of_rowSum hrow hθ
  have hϑc : 0 ≤ Gᶜ.lovaszTheta := zero_le_one.trans Gᶜ.one_le_lovaszTheta
  refine le_of_mul_le_mul_left ?_ hn
  calc (Fintype.card V : ℝ) * (b - θ)
      ≤ G.lovaszTheta * Gᶜ.lovaszTheta * (b - θ) := mul_le_mul_of_nonneg_right hcompl hθb
    _ = (G.lovaszTheta * (b - θ)) * Gᶜ.lovaszTheta := by ring
    _ ≤ (Fintype.card V * -θ) * Gᶜ.lovaszTheta := mul_le_mul_of_nonneg_right hratio hϑc
    _ = Fintype.card V * (-θ * Gᶜ.lovaszTheta) := by ring

end IsWeightedAdjMatrix

/-! ### Regular graphs -/

section Regular

variable [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Ratio bound for `ϑ` from a lower bound on the smallest adjacency eigenvalue.** If `G` is
`d`-regular and `c ≤ G.smallestEigenvalue`, then `ϑ(G) * (d - c) ≤ n * (-c)`. -/
theorem lovaszTheta_mul_le_of_le_smallestEigenvalue {d : ℕ} (hd : G.IsRegularOfDegree d)
    {c : ℝ} (hc : c ≤ G.smallestEigenvalue) :
    G.lovaszTheta * (d - c) ≤ Fintype.card V * -c :=
  (isWeightedAdjMatrix_adjMatrix G).lovaszTheta_mul_le_of_rowSum hd.sum_adjMatrix_apply fun x ↦
    (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (x v))).trans
      (G.le_dotProduct_mulVec_adjMatrix x)

/-- **Lovász's ratio bound for `ϑ`.** For a `d`-regular graph `G` on a nonempty finite vertex type
with smallest adjacency eigenvalue `λₙ`, `ϑ(G) * (d - λₙ) ≤ n * (-λₙ)` (Knuth, Lemma 24, (24.2)).
-/
theorem lovaszTheta_mul_le {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.lovaszTheta * (d - G.smallestEigenvalue) ≤ Fintype.card V * -G.smallestEigenvalue :=
  G.lovaszTheta_mul_le_of_le_smallestEigenvalue hd le_rfl

/-- **Lovász's ratio bound for `ϑ` (divided form).** For a `d`-regular graph `G` with `d ≠ 0` and
smallest adjacency eigenvalue `λₙ`, `ϑ(G) ≤ n * (-λₙ) / (d - λₙ)`. -/
theorem lovaszTheta_le_of_isRegularOfDegree {d : ℕ} (hd : G.IsRegularOfDegree d) (hd0 : d ≠ 0) :
    G.lovaszTheta ≤ Fintype.card V * -G.smallestEigenvalue / (d - G.smallestEigenvalue) := by
  have hpos : (0 : ℝ) < (d : ℝ) - G.smallestEigenvalue := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0)
    linarith [G.smallestEigenvalue_nonpos]
  exact (le_div_iff₀ hpos).2 (G.lovaszTheta_mul_le hd)

/-- **Dual eigenvalue lower bound on `ϑ(Gᶜ)` for regular graphs.** For a `d`-regular graph `G` on a
nonempty finite vertex type with smallest adjacency eigenvalue `λₙ`,
`d - λₙ ≤ (-λₙ) * ϑ(Gᶜ)`. -/
theorem sub_smallestEigenvalue_le_neg_mul_lovaszTheta_compl {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (d : ℝ) - G.smallestEigenvalue ≤ -G.smallestEigenvalue * Gᶜ.lovaszTheta :=
  (isWeightedAdjMatrix_adjMatrix G).sub_le_neg_mul_lovaszTheta_compl_of_rowSum
    hd.sum_adjMatrix_apply G.le_dotProduct_mulVec_adjMatrix

/-- **Hoffman–Lovász lower bound on `ϑ(Gᶜ)`.** For a `d`-regular graph `G` on a nonempty finite
vertex type with smallest adjacency eigenvalue `λₙ`, `1 + d / (-λₙ) ≤ ϑ(Gᶜ)`. -/
theorem one_add_div_le_lovaszTheta_compl_of_isRegularOfDegree {d : ℕ}
    (hd : G.IsRegularOfDegree d) :
    1 + (d : ℝ) / -G.smallestEigenvalue ≤ Gᶜ.lovaszTheta := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [Gᶜ.one_le_lovaszTheta]
  have hG : G ≠ ⊥ := by
    rintro rfl
    obtain ⟨v⟩ := ‹Nonempty V›
    exact hd0 (by simpa using (hd v).symm)
  have hneg : 0 < -G.smallestEigenvalue := neg_pos.2 (G.smallestEigenvalue_neg_iff.2 hG)
  have hne : G.smallestEigenvalue ≠ 0 := by linarith
  have h := G.sub_smallestEigenvalue_le_neg_mul_lovaszTheta_compl hd
  rw [show 1 + (d : ℝ) / -G.smallestEigenvalue =
      ((d : ℝ) - G.smallestEigenvalue) / -G.smallestEigenvalue by
    field_simp [hne]
    ring]
  exact (div_le_iff₀' hneg).2 h

end Regular

end SimpleGraph
