/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.UnshiftedConvergence
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Matrix.QR
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Data.Matrix.Mul

/-!
# The unshifted QR algorithm for a real symmetric matrix

Let `A = Q₀ * diagonal λ * Q₀ᵀ` be real symmetric with `Q₀` orthogonal, `|λ 0| > |λ 1| > ⋯`, and
the proper leading principal minors of `Q₀` nonzero. This file proves that every QR iteration
`B k = Q k * R k`, `B (k + 1) = R k * Q k` started at `A` converges to `diagonal λ` at the rate
`c ^ k`, where `c = maxᵢ |λ (i + 1)| / |λ i|`, and that the accumulated orthogonal factors
`P k = Q 0 * ⋯ * Q (k - 1)` converge to `Q₀` at the same rate after sign changes of their columns,
both in the spectral norm. The smallest eigenvalue may be `0`; the rate is not better than `c ^ k`
in general, for the entries next to the diagonal.

The argument follows the convergence proof in
`TauCeti.IsQRIteration.exists_tendsto_accumulatedQ_mul_diagonal` with `X = U = Q₀` and `T = 1`:
with the LU factorization `Q₀ᵀ = L * Y`, the accumulated orthogonal factor `P k` is an orthogonal
QR factor of `Q₀ * M k`, where `M k = Matrix.diagonalPowConj λ L k` is within a multiple of `c ^ k`
of `1` (`Matrix.IsLowerTriangular.norm_diagonalPowConj_sub_diagonal_diag_le`). Orthogonal QR
factors are Lipschitz at the identity up to signs
(`TauCeti.exists_forall_exists_norm_mul_diagonal_sub_le`), and sign changes do not move the
diagonal matrix `diagonal λ`.

## Main results

* `TauCeti.IsQRIteration.exists_norm_accumulatedQ_mul_diagonal_sub_le`: for a real symmetric `A`
  with every eigenvalue but the last nonzero and `Q₀ᵀ = L * Y` an LU factorization, after sign
  changes `‖P k * S k - Q₀‖ ≤ C * ‖Matrix.diagonalPowConj λ L k - 1‖`, and
  `‖B k - diagonal λ‖ ≤ 2 * ‖A‖ * ‖P k * S k - Q₀‖`.
* `TauCeti.IsQRIteration.norm_sub_diagonal_le_of_isSymm`: `‖B k - diagonal λ‖ ≤ C * c ^ k` and,
  after sign changes, `‖P k * S k - Q₀‖ ≤ C * c ^ k`.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorem 28.4, p. 218.
-/

public section

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace TauCeti

namespace IsQRIteration

/-- **The accumulated orthogonal factors of the QR algorithm for a symmetric matrix.** Let
`A = Q₀ * diagonal d * Q₀ᵀ` be real symmetric with `Q₀` orthogonal and every entry of `d` but
the last nonzero, and let `Q₀ᵀ = L * Y` be an LU factorization. Then for every QR iteration
started at `A` there are a constant `C ≥ 0` and signs `σ k` with
`‖P k * diagonal (σ k) - Q₀‖ ≤ C * ‖diagonalPowConj d L k - 1‖` and
`‖B k - diagonal d‖ ≤ 2 * ‖A‖ * ‖P k * diagonal (σ k) - Q₀‖` for every `k` in the spectral norm,
where `P k = Q 0 * ⋯ * Q (k - 1)`. -/
theorem exists_norm_accumulatedQ_mul_diagonal_sub_le {n : Type*} [Fintype n] [LinearOrder n]
    {A : Matrix n n ℝ} {B Q R : ℕ → Matrix n n ℝ} (h : IsQRIteration A B Q R) {d : n → ℝ}
    (hd : ∀ j, ¬ IsMax j → d j ≠ 0) {Q₀ : Matrix n n ℝ} (hQ₀ : Q₀ ∈ orthogonalGroup n ℝ)
    (hA : A = Q₀ * diagonal d * Q₀ᵀ) {L Y : Matrix n n ℝ} (hLU : IsLU Q₀ᵀ L Y) :
    ∃ C, 0 ≤ C ∧ ∃ σ : ℕ → n → ℝ, (∀ k i, ‖σ k i‖ = 1) ∧ ∀ k,
      ‖accumulatedQ Q k * diagonal (σ k) - Q₀‖ ≤ C * ‖diagonalPowConj d L k - 1‖ ∧
        ‖B k - diagonal d‖ ≤ 2 * ‖A‖ * ‖accumulatedQ Q k * diagonal (σ k) - Q₀‖ := by
  have hinv : Q₀⁻¹ = Q₀ᵀ := by
    refine inv_eq_left_inv ?_
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact Unitary.star_mul_self_of_mem hQ₀
  have hX : Q₀.det ≠ 0 :=
    ((isUnit_iff_isUnit_det Q₀).mp (Unitary.toUnits ⟨Q₀, hQ₀⟩).isUnit).ne_zero
  -- conjugation by signs `S = diagonal u` fixes `diagonal d = Q₀ᴴ * A * Q₀`
  have hB (k : ℕ) {u : n → ℝ} (hu : ∀ i, ‖u i‖ = 1) :
      ‖B k - diagonal d‖ ≤ 2 * ‖A‖ * ‖accumulatedQ Q k * diagonal u - Q₀‖ := by
    have hS : diagonal u ∈ orthogonalGroup n ℝ :=
      diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i ↦
        TauCeti.RCLike.mem_unitary_iff_norm_eq_one.mpr (hu i))
    have hSS : diagonal u * star (diagonal u) = 1 := Unitary.mul_star_self_of_mem hS
    have hQQ : star Q₀ * Q₀ = 1 := Unitary.star_mul_self_of_mem hQ₀
    have h1 : diagonal u * (star (accumulatedQ Q k * diagonal u) * A *
        (accumulatedQ Q k * diagonal u)) * star (diagonal u) = B k := by
      rw [h.eq_conjTranspose_mul_mul k, star_mul, ← star_eq_conjTranspose]
      simp only [← Matrix.mul_assoc, hSS, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hSS, Matrix.mul_one]
    have h2 : diagonal u * (star Q₀ * A * Q₀) * star (diagonal u) = diagonal d := by
      rw [hA, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
      simp only [← Matrix.mul_assoc, hQQ, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hQQ, Matrix.mul_one]
      rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
        diagonal_mul_diagonal]
      congr 1
      funext i
      have hui : u i * u i = 1 := by rw [← abs_mul_abs_self, ← Real.norm_eq_abs, hu i, one_mul]
      rw [Pi.star_apply, star_trivial]
      linear_combination d i * hui
    rw [← h1, ← h2, CStarRing.norm_unitary_conj_sub ⟨_, hS⟩]
    exact CStarRing.norm_star_mul_mul_sub_star_mul_mul_le
      (mul_mem (h.accumulatedQ_mem_unitary k) hS) hQ₀ A
  rw [← hinv] at hA hLU
  obtain ⟨C, hC, hCb⟩ := exists_forall_exists_norm_mul_diagonal_sub_le (n := n)
  choose σ hσ hP using fun k ↦ hCb hQ₀ (h.accumulatedQ_mem_unitary k)
    (h.isUpperTriangular_conjTranspose_accumulatedQ_mul hd (isUnit_iff_ne_zero.mpr hX) hA
      hLU.isUpperTriangular hLU.mul_eq.symm
      (hLU.isLowerTriangular.diagonal_pow_mul_eq_diagonalPowConj_mul hd k)) (by
        rw [← star_eq_conjTranspose, Matrix.mul_mul_of_mul_eq
          (Unitary.mul_star_self_of_mem (h.accumulatedQ_mem_unitary k)), Matrix.one_mul])
  exact ⟨C, hC, σ, hσ, fun k ↦ ⟨hP k, hB k (hσ k)⟩⟩

/-- **The unshifted QR algorithm for a real symmetric matrix, with its rate.** Let
`A = Q₀ * diagonal λ * Q₀ᵀ` with `Q₀` orthogonal, `|λ 0| > |λ 1| > ⋯ > |λ n|`, and the leading
principal minors of `Q₀` of orders at most `n` nonzero, and let `c = maxᵢ |λ (i + 1)| / |λ i|`
(`c = 0` for `n = 0`). Then for every QR iteration started at `A` there are a constant `C` and
signs `σ k i = ±1` with `‖B k - diagonal λ‖ ≤ C * c ^ k` and
`‖P k * diagonal (σ k) - Q₀‖ ≤ C * c ^ k` for every `k` in the spectral norm, where
`P k = Q 0 * ⋯ * Q (k - 1)`. The smallest eigenvalue `λ n` may be `0`. -/
theorem norm_sub_diagonal_le_of_isSymm {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {B Q R : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (h : IsQRIteration A B Q R)
    (eigs : Fin (n + 1) → ℝ) (hord : StrictAnti fun i ↦ |eigs i|)
    (Q₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hQ₀ : Q₀ ∈ orthogonalGroup (Fin (n + 1)) ℝ)
    (hA : A = Q₀ * diagonal eigs * Q₀ᵀ)
    (hminor : ∀ (k : ℕ) (hk : k < n + 1), (leadingBlock Q₀ k hk.le).det ≠ 0)
    (c : ℝ) (hc : c = ⨆ i : Fin n, |eigs i.succ| / |eigs i.castSucc|) :
    ∃ C : ℝ, ∃ σ : ℕ → Fin (n + 1) → ℝ, (∀ k i, σ k i = 1 ∨ σ k i = -1) ∧ ∀ k,
      ‖B k - diagonal eigs‖ ≤ C * c ^ k ∧
        ‖accumulatedQ Q k * diagonal (σ k) - Q₀‖ ≤ C * c ^ k := by
  obtain ⟨L, Y, hLU⟩ := exists_isLU_of_isUnit_det_leadingBlock Q₀ᵀ fun k hk ↦ by
    rw [leadingBlock_transpose, det_transpose]
    exact isUnit_iff_ne_zero.mpr (hminor k hk)
  have hd : StrictAnti fun i ↦ ‖eigs i‖ := by simpa only [Real.norm_eq_abs] using hord
  obtain ⟨C, hC, σ, hσ, hPB⟩ := h.exists_norm_accumulatedQ_mul_diagonal_sub_le
    (fun j hj ↦ ne_zero_of_strictAnti_norm_of_not_isMax hd hj) hQ₀ hA hLU
  have hc0 : 0 ≤ c := hc ▸ Real.iSup_nonneg fun i ↦ by positivity
  -- `|λ i| ≤ c * |λ j|` for `j < i`, from the ratio of `λ i` to its predecessor
  have hdc (i j : Fin (n + 1)) (hji : j < i) : ‖eigs i‖ ≤ c * ‖eigs j‖ := by
    obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.zero_le j).trans_lt hji).ne'
    have hpos : 0 < |eigs m.castSucc| :=
      (abs_nonneg _).trans_lt (hord (Fin.castSucc_lt_succ (i := m)))
    have hle : |eigs m.succ| / |eigs m.castSucc| ≤ c :=
      hc ▸ le_ciSup (f := fun i : Fin n ↦ |eigs i.succ| / |eigs i.castSucc|)
        (Set.finite_range _).bddAbove m
    rw [div_le_iff₀ hpos] at hle
    simp only [Real.norm_eq_abs]
    exact hle.trans (mul_le_mul_of_nonneg_left (hord.antitone (Fin.le_castSucc_iff.mpr hji)) hc0)
  have hL1 : diagonal L.diag = 1 := by
    rw [show L.diag = 1 from funext hLU.left_apply_self, diagonal_one']
  set K := C * (Fintype.card (Fin (n + 1)) * ‖L‖)
  have hPk (k : ℕ) : ‖accumulatedQ Q k * diagonal (σ k) - Q₀‖ ≤ K * c ^ k := by
    refine (hPB k).1.trans ?_
    have hM := hLU.isLowerTriangular.norm_diagonalPowConj_sub_diagonal_diag_le hc0 hdc k
    rw [hL1] at hM
    calc C * ‖diagonalPowConj eigs L k - 1‖ ≤ C * (Fintype.card (Fin (n + 1)) * (‖L‖ * c ^ k)) :=
          mul_le_mul_of_nonneg_left hM hC
      _ = K * c ^ k := by ring
  refine ⟨(1 + 2 * ‖A‖) * K, σ, fun k i ↦ ?_, fun k ↦ ?_⟩
  · rw [← abs_eq zero_le_one, ← Real.norm_eq_abs]
    exact hσ k i
  have hK : 0 ≤ K * c ^ k := (norm_nonneg _).trans (hPk k)
  have hB := (hPB k).2.trans (mul_le_mul_of_nonneg_left (hPk k) (by positivity : 0 ≤ 2 * ‖A‖))
  constructor <;> nlinarith [hPk k, norm_nonneg A]

end IsQRIteration

end TauCeti
