/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Multiplicity

/-!
# Simple eigenvalues of Jacobi matrices

A Jacobi (tridiagonal) matrix `J_{n+1}` whose entries `a₀, …, a_{n-1}` above the diagonal do not
vanish has eigenspaces of dimension at most one: an eigenvector is determined by its first
coordinate, since the rows `0, …, n - 1` of `J_{n+1} v = μ v` express each coordinate `v_{i+1}`
through `v_i` and `v_{i-1}`. A Hermitian such matrix therefore has `n + 1` distinct real
eigenvalues.

Applied to the symmetric Jacobi matrix with off-diagonal entries `√β_k`, this gives the classical
fact that the monic polynomials of a three-term recurrence
`p_{k+2} = (X - α_{k+1}) p_{k+1} - β_{k+1} p_k` with real `α_k` and positive `β_k` have real and
simple zeros. This is how the eigenvalue problems of tridiagonal matrices with positive off-diagonal
products (as for orthogonal polynomials, or for the polynomial solutions of Heun's
equation) are shown to have real simple eigenvalues.

## Main results

* `TauCeti.finrank_eigenspace_jacobiMatrix_le_one`: the eigenspaces of such a Jacobi matrix have
  dimension at most one (by `TauCeti.eq_zero_of_jacobiMatrix_mulVec_eq_zero`).
* `TauCeti.isHermitian_jacobiMatrix_sqrt`, `TauCeti.charpoly_jacobiMatrix_sqrt`: the real Jacobi
  matrix with diagonal `α_k` and off-diagonal entries `√β_k` is Hermitian, with characteristic
  polynomial `monicThreeTerm α β n` when the `β_k` are nonnegative.
* `Matrix.IsHermitian.eigenvalues₀_strictAnti_of_jacobiMatrix`: a Hermitian such Jacobi matrix has
  strictly decreasing sorted eigenvalues, so its eigenvalues are simple.
* `Polynomial.exists_strictMono_monicThreeTerm_eq_prod`: for real `α_k` and `β_k > 0`
  (`1 ≤ k < n`), the recurrence polynomial `p_n` is `∏ (X - e_i)` with real `e₀ < ⋯ < e_{n-1}`.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  §4 (Favard's theorem) and §5 (the zeros of orthogonal polynomials are real and simple).
-/

public section

open Finset Module Polynomial
open scoped Matrix

namespace TauCeti

/-- **The eigenspaces of a Jacobi matrix are at most one-dimensional** when the entries
`a₀, …, a_{n-1}` above its diagonal do not vanish: evaluation at the first coordinate is
injective on each eigenspace of `J_{n+1}`. -/
theorem finrank_eigenspace_jacobiMatrix_le_one {K : Type*} [Field K] (a b c : ℕ → K) {n : ℕ}
    (ha : ∀ i < n, a i ≠ 0) (μ : K) :
    finrank K (End.eigenspace (jacobiMatrix a b c (n + 1)).mulVecLin μ) ≤ 1 := by
  set E := End.eigenspace (jacobiMatrix a b c (n + 1)).mulVecLin μ
  let f : E →ₗ[K] K := (LinearMap.proj (φ := fun _ : Fin (n + 1) ↦ K) 0).comp E.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hmem : (jacobiMatrix a b c (n + 1)).mulVecLin v = μ • (v : Fin (n + 1) → K) :=
      End.mem_eigenspace_iff.1 v.property
    refine Subtype.ext (eq_zero_of_jacobiMatrix_mulVec_eq_zero a (fun k ↦ b k - μ) c ha ?_ hv)
    rw [← jacobiMatrix_sub_smul_one, Matrix.sub_mulVec, ← Matrix.mulVecLin_apply, hmem,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- The real Jacobi matrix with diagonal `α_k` and entries `√β_{k+1}` next to the diagonal in
rows `k` and `k + 1` is symmetric, hence Hermitian. -/
theorem isHermitian_jacobiMatrix_sqrt (α β : ℕ → ℝ) (n : ℕ) :
    (jacobiMatrix (fun k ↦ √(β (k + 1))) α (fun k ↦ √(β k)) n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 ((isSymm_jacobiMatrix_iff _ _ _).2 fun k hk _ ↦ by
    simp [Nat.sub_add_cancel hk])

/-- The characteristic polynomial of the symmetric Jacobi matrix with diagonal `α_k` and
off-diagonal entries `√β_k` is the recurrence polynomial `p_n = monicThreeTerm α β n`, provided
`β_k ≥ 0` for `1 ≤ k < n`. -/
theorem charpoly_jacobiMatrix_sqrt (α β : ℕ → ℝ) {n : ℕ} (hβ : ∀ k, 0 < k → k < n → 0 ≤ β k) :
    (jacobiMatrix (fun k ↦ √(β (k + 1))) α (fun k ↦ √(β k)) n).charpoly =
      monicThreeTerm α β n := by
  rw [charpoly_jacobiMatrix]
  refine monicThreeTerm_congr (fun _ _ ↦ rfl) fun k hk hkn ↦ ?_
  simp only [Nat.sub_add_cancel hk]
  exact Real.mul_self_sqrt (hβ k hk hkn)

end TauCeti

namespace Matrix.IsHermitian

open TauCeti

/-- **A Hermitian Jacobi matrix has simple eigenvalues** when the entries `a₀, …, a_{n-1}` above
its diagonal do not vanish: its sorted eigenvalues `hJ.eigenvalues₀` are strictly decreasing.
The multiplicity of an eigenvalue of a Hermitian matrix is the dimension of its eigenspace, which
is at most one by `TauCeti.finrank_eigenspace_jacobiMatrix_le_one`. -/
theorem eigenvalues₀_strictAnti_of_jacobiMatrix {𝕜 : Type*} [RCLike 𝕜] {a b c : ℕ → 𝕜} {n : ℕ}
    (hJ : (jacobiMatrix a b c (n + 1)).IsHermitian) (ha : ∀ i < n, a i ≠ 0) :
    StrictAnti hJ.eigenvalues₀ := by
  refine hJ.eigenvalues₀_antitone.strictAnti_of_injective fun i j hij ↦ ?_
  by_contra hne
  have hcard : 1 < #{k | hJ.eigenvalues₀ k = hJ.eigenvalues₀ i} :=
    one_lt_card.2 ⟨i, by simp, j, by simp [hij], hne⟩
  have := finrank_eigenspace_jacobiMatrix_le_one a b c ha (hJ.eigenvalues₀ i : 𝕜)
  rw [← hJ.card_filter_eigenvalues₀_eq] at this
  omega

end Matrix.IsHermitian

namespace Polynomial

open TauCeti

/-- **The zeros of the recurrence polynomials are real and simple** (compare Chihara, Ch. I,
§5). If `α_k` is real and `β_k > 0` for `1 ≤ k < n`, then
`p_n = monicThreeTerm α β n` is `∏ (X - e_i)` with real `e₀ < e₁ < ⋯ < e_{n-1}`: it is the
characteristic polynomial of the symmetric Jacobi matrix with diagonal `α_k` and off-diagonal
entries `√β_k`, whose eigenvalues are real and simple. -/
theorem exists_strictMono_monicThreeTerm_eq_prod (α β : ℕ → ℝ) {n : ℕ}
    (hβ : ∀ k, 0 < k → k < n → 0 < β k) :
    ∃ e : Fin n → ℝ, StrictMono e ∧ monicThreeTerm α β n = ∏ i, (X - C (e i)) := by
  cases n with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ n =>
  have hJ := isHermitian_jacobiMatrix_sqrt α β (n + 1)
  have hcp := (charpoly_jacobiMatrix_sqrt α β fun k hk hkn ↦ (hβ k hk hkn).le).symm
  have hanti := hJ.eigenvalues₀_strictAnti_of_jacobiMatrix fun i hi ↦
    (Real.sqrt_pos.2 (hβ (i + 1) (by omega) (by omega))).ne'
  -- Reverse the decreasing enumeration `eigenvalues₀`, indexed by `Fin (card (Fin (n + 1)))`.
  let σ : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin _).symm)
  refine ⟨hJ.eigenvalues₀ ∘ σ, fun i j hij ↦ hanti ?_, ?_⟩
  · simpa [σ, Fin.lt_def] using Fin.rev_lt_rev.2 hij
  · rw [hcp, hJ.charpoly_eq_prod_eigenvalues₀]
    exact (Fintype.prod_equiv σ _ _ fun i ↦ by simp).symm

end Polynomial
