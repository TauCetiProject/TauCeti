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
import TauCeti.Analysis.Matrix.SymmetrizeJacobi
import TauCeti.LinearAlgebra.Matrix.Gershgorin

/-!
# Simple eigenvalues of Jacobi matrices

Over a field, a Jacobi (tridiagonal) matrix `J_{n+1}` whose entries `a₀, …, a_{n-1}` above the
diagonal do not vanish has eigenspaces of dimension at most one. Each eigenvector is determined
by its first coordinate, since the rows `0, …, n - 1` of `J_{n+1} v = μ v` express each
coordinate `v_{i+1}` through `v_i` and `v_{i-1}`. Over `ℝ` or `ℂ`, if the matrix is Hermitian,
it has `n + 1` distinct real eigenvalues.

Applied to the symmetric Jacobi matrix with off-diagonal entries `√β_k`, this gives the classical
fact that the monic polynomials of a three-term recurrence
`p_{k+2} = (X - α_{k+1}) p_{k+1} - β_{k+1} p_k` with real `α_k` and positive `β_k` have real and
simple zeros. This is how the eigenvalue problems of tridiagonal matrices with positive off-diagonal
products (as for orthogonal polynomials, or for the polynomial solutions of Heun's
equation) are shown to have real simple eigenvalues.

## Main results

* `TauCeti.finrank_eigenspace_jacobiMatrix_le_one`: the eigenspaces of such a Jacobi matrix have
  dimension at most one (by `TauCeti.eq_zero_of_jacobiMatrix_mulVec_eq_smul`).
* `TauCeti.hasEigenvector_jacobiMatrix_of_recurrence`: a solution `w` of the three-term recurrence
  at `x` with `w (n + 1) = 0` and `w 0 ≠ 0` gives an eigenvector `(w₀, …, wₙ)` of `J_{n+1}`.
* `TauCeti.jacobiMatrix_mulVec_eq_smul_iff`: when `c n = 0`, the solutions `w` of the three-term
  recurrence with `w k = 0` for `k ≥ n` are the solutions of `J_n v = x v`.
* `TauCeti.isHermitian_jacobiMatrix_sqrt`, `TauCeti.charpoly_jacobiMatrix_sqrt`: the real Jacobi
  matrix with diagonal `α_k` and off-diagonal entries `√β_k` is Hermitian, with characteristic
  polynomial `monicThreeTerm α β n` when the `β_k` are nonnegative.
* `TauCeti.sum_comp_jacobiMatrix_apply_le`: a sum of `φ ≥ 0` with `φ 0 = 0` over a row of a real
  Jacobi matrix is bounded by the values of `φ` at the three entries of that row.
* `Matrix.IsHermitian.eigenvalues₀_strictAnti_of_jacobiMatrix`: a Hermitian such Jacobi matrix has
  strictly decreasing sorted eigenvalues, so its eigenvalues are simple.
* `Matrix.IsHermitian.eigenvalues₀_rev_strictMono_of_jacobiMatrix`: the same eigenvalues, read in
  increasing order, are strictly increasing.
* `Polynomial.monicThreeTerm_eq_prod_eigenvalues₀_rev`: for real `α_k` and `β_k ≥ 0`
  (`1 ≤ k < n`), `monicThreeTerm α β n = ∏ (X - e_i)`, where `e_0 ≤ ⋯ ≤ e_{n-1}` are the
  eigenvalues `eigenvalues₀`, read backwards, of the symmetric Jacobi matrix with diagonal `α_k`
  and off-diagonal entries `√β_k`.
* `Polynomial.exists_strictMono_monicThreeTerm_eq_prod`: for real `α_k` and `β_k > 0`
  (`1 ≤ k < n`), the recurrence polynomial `p_n` is `∏ (X - e_i)` with real `e₀ < ⋯ < e_{n-1}`.
* `Polynomial.abs_le_of_mem_roots_monicThreeTerm`: if `|α_k| ≤ A` for `k < n`, `0 ≤ β_k` and
  `√β_k ≤ B` for `1 ≤ k < n`, and `0 ≤ B`, the real zeros of `p_n` have absolute value at most
  `A + 2 B`.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  §4 (Favard's theorem) and §5 (the zeros of orthogonal polynomials are real and simple).
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, (1.3.18).
-/

public section

open Finset Module Polynomial
open scoped Matrix

namespace TauCeti

/-- **The eigenspaces of a Jacobi matrix have rank at most one** over a nontrivial commutative
ring when multiplication by each superdiagonal entry reflects zero. Evaluation at the first
coordinate is injective on each eigenspace of `J_{n+1}`. -/
theorem finrank_eigenspace_jacobiMatrix_le_one {K : Type*} [CommRing K] [Nontrivial K]
    (a b c : ℕ → K) {n : ℕ} (ha : ∀ i < n, ∀ x : K, x * a i = 0 → x = 0) (μ : K) :
    finrank K (End.eigenspace (jacobiMatrix a b c (n + 1)).mulVecLin μ) ≤ 1 := by
  set E := End.eigenspace (jacobiMatrix a b c (n + 1)).mulVecLin μ
  let f : E →ₗ[K] K := (LinearMap.proj (φ := fun _ : Fin (n + 1) ↦ K) 0).comp E.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hmem : (jacobiMatrix a b c (n + 1)).mulVecLin v = μ • (v : Fin (n + 1) → K) :=
      End.mem_eigenspace_iff.1 v.property
    rw [Matrix.mulVecLin_apply] at hmem
    exact Subtype.ext (eq_zero_of_jacobiMatrix_mulVec_eq_smul a b c ha hmem hv)
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- **A solution of the recurrence vanishing at `n + 1` is an eigenvector** (compare Gautschi,
(1.3.18)). If `w : ℕ → R` satisfies the three-term recurrence at `x` up to the index `n` (as in
`TauCeti.jacobiMatrix_mulVec_eq_smul_sub_single`), `w (n + 1) = 0` and `w 0 ≠ 0`, then
`(w₀, …, wₙ)` is an eigenvector of `J_{n+1}` with eigenvalue `x`. -/
theorem hasEigenvector_jacobiMatrix_of_recurrence {R : Type*} [CommRing R] (a b c : ℕ → R)
    {w : ℕ → R} {x : R} {n : ℕ} (h₀ : x * w 0 = a 0 * w 1 + b 0 * w 0)
    (h₁ : ∀ m < n,
      x * w (m + 1) = a (m + 1) * w (m + 2) + b (m + 1) * w (m + 1) + c (m + 1) * w m)
    (hn : w (n + 1) = 0) (hw₀ : w 0 ≠ 0) :
    End.HasEigenvector (jacobiMatrix a b c (n + 1)).mulVecLin x (fun i ↦ w i) := by
  refine ⟨End.mem_eigenspace_iff.2 ?_, fun h ↦ hw₀ ?_⟩
  · rw [Matrix.mulVecLin_apply, jacobiMatrix_mulVec_eq_smul_sub_single a b c h₀ h₁, hn, mul_zero,
      Pi.single_zero, sub_zero]
  · simpa using congrFun h 0

/-- **Finitely supported solutions of a three-term recurrence are eigenvectors.** If `w k = 0` for
`k ≥ n` and `c n = 0`, then `(w₀, …, w_{n-1})` satisfies `J_n v = x v` if and only if `w` satisfies
the three-term recurrence with the coefficients `a`, `b`, `c` at every index. -/
theorem jacobiMatrix_mulVec_eq_smul_iff {R : Type*} [CommRing R] (a b c : ℕ → R) {w : ℕ → R}
    {x : R} {n : ℕ} (hw : ∀ k, n ≤ k → w k = 0) (hc : c n = 0) :
    jacobiMatrix a b c n *ᵥ (fun i ↦ w i) = x • (fun i : Fin n ↦ w i) ↔
      b 0 * w 0 + a 0 * w 1 = x * w 0 ∧
      ∀ k, c (k + 1) * w k + b (k + 1) * w (k + 1) + a (k + 1) * w (k + 2) = x * w (k + 1) := by
  have hn := hw n le_rfl
  refine ⟨fun h ↦ ⟨?_, fun k ↦ ?_⟩, fun h ↦ funext fun ⟨i, hi⟩ ↦ ?_⟩
  · rcases n.eq_zero_or_pos with rfl | h₀
    · simp [hn, hw 1 zero_le_one]
    · simpa [jacobiMatrix_mulVec_apply_zero a b c hn h₀] using congrFun h ⟨0, h₀⟩
  · rcases lt_or_ge (k + 1) n with hk | hk
    · simpa [jacobiMatrix_mulVec_apply_succ a b c hn hk] using congrFun h ⟨k + 1, hk⟩
    · have hck : c (k + 1) * w k = 0 := by
        rcases hk.eq_or_lt with rfl | hk
        · rw [hc, zero_mul]
        · rw [hw k (by omega), mul_zero]
      rw [hck, hw (k + 1) hk, hw (k + 2) (by omega)]
      simp
  · cases i with
    | zero => simpa [jacobiMatrix_mulVec_apply_zero a b c hn hi] using h.1
    | succ k => simpa [jacobiMatrix_mulVec_apply_succ a b c hn hi] using h.2 k

/-- The real Jacobi matrix with diagonal `α_k` and entries `√β_{k+1}` next to the diagonal in
rows `k` and `k + 1` is symmetric, hence Hermitian. -/
theorem isHermitian_jacobiMatrix_sqrt (α β : ℕ → ℝ) (n : ℕ) :
    (jacobiMatrix (fun k ↦ √(β (k + 1))) α (fun k ↦ √(β k)) n).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (isSymm_jacobiMatrix_shift α (fun k ↦ √(β k)) n)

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

/-- For `φ ≥ 0` with `φ 0 = 0`, the sum of `φ` over row `i` of a real Jacobi matrix is at most
`φ (b i) + φ (a i) + φ (c i)`. -/
theorem sum_comp_jacobiMatrix_apply_le {a b c : ℕ → ℝ} {n : ℕ} (φ : ℝ → ℝ)
    (hφ₀ : φ 0 = 0) (hφ : ∀ x, 0 ≤ φ x) (i : Fin n) :
    ∑ j, φ (jacobiMatrix a b c n i j) ≤ φ (b i) + φ (a i) + φ (c i) := by
  have hone (p : Fin n → Prop) [DecidablePred p] (hp : ∀ j k, p j → p k → j = k) {x : ℝ}
      (hx : 0 ≤ x) : ∑ j, (if p j then x else 0) ≤ x := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left hx ?_
    exact_mod_cast card_le_one.2 fun j hj k hk ↦ hp j k (mem_filter.1 hj).2 (mem_filter.1 hk).2
  calc ∑ j, φ (jacobiMatrix a b c n i j)
      ≤ ∑ j : Fin n, ((if (j : ℕ) = i then φ (b i) else 0) +
          (if (j : ℕ) = i + 1 then φ (a i) else 0) + (if (i : ℕ) = j + 1 then φ (c i) else 0)) := by
        refine sum_le_sum fun j _ ↦ ?_
        have := hφ (a i)
        have := hφ (b i)
        have := hφ (c i)
        rw [jacobiMatrix_apply]
        split_ifs <;> first | omega | linarith
    _ ≤ φ (b i) + φ (a i) + φ (c i) := by
        rw [sum_add_distrib, sum_add_distrib]
        gcongr
        · exact hone _ (fun j k hj hk ↦ Fin.ext (hj.trans hk.symm)) (hφ _)
        · exact hone _ (fun j k hj hk ↦ Fin.ext (by omega)) (hφ _)
        · exact hone _ (fun j k hj hk ↦ Fin.ext (by omega)) (hφ _)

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
  have := finrank_eigenspace_jacobiMatrix_le_one a b c
    (fun k hk _ hx ↦ (mul_eq_zero.mp hx).resolve_right (ha k hk)) (hJ.eigenvalues₀ i : 𝕜)
  rw [← hJ.card_filter_eigenvalues₀_eq] at this
  omega

/-- The sorted eigenvalues `hJ.eigenvalues₀` of a Hermitian Jacobi matrix `J_n` whose entries
`a₀, …, a_{n-2}` above the diagonal do not vanish, read backwards, are strictly increasing. -/
theorem eigenvalues₀_rev_strictMono_of_jacobiMatrix {𝕜 : Type*} [RCLike 𝕜] {a b c : ℕ → 𝕜}
    {n : ℕ} (hJ : (jacobiMatrix a b c n).IsHermitian) (ha : ∀ i, i + 1 < n → a i ≠ 0) :
    StrictMono fun i : Fin n ↦ hJ.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev) := by
  cases n with
  | zero => exact fun i ↦ i.elim0
  | succ n =>
  refine fun i j hij ↦ hJ.eigenvalues₀_strictAnti_of_jacobiMatrix (fun k hk ↦ ha k (by omega)) ?_
  simpa [Fin.lt_def] using Fin.rev_lt_rev.2 hij

end Matrix.IsHermitian

namespace Polynomial

open TauCeti

/-- **The recurrence polynomial from the eigenvalues of its symmetric Jacobi matrix.** If `α_k`
is real and `β_k ≥ 0` for `1 ≤ k < n`, then `monicThreeTerm α β n` is `∏ (X - e_i)`, where
`e_i` is the entry of index `n - 1 - i` of the decreasing enumeration `hJ.eigenvalues₀` of the
eigenvalues of the symmetric Jacobi matrix with diagonal `α_k` and off-diagonal entries `√β_k`. -/
theorem monicThreeTerm_eq_prod_eigenvalues₀_rev (α β : ℕ → ℝ) {n : ℕ}
    (hβ : ∀ k, 0 < k → k < n → 0 ≤ β k)
    (hJ : (jacobiMatrix (fun k ↦ √(β (k + 1))) α (fun k ↦ √(β k)) n).IsHermitian) :
    monicThreeTerm α β n =
      ∏ i : Fin n, (X - C (hJ.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev))) := by
  rw [← charpoly_jacobiMatrix_sqrt α β hβ, hJ.charpoly_eq_prod_eigenvalues₀]
  exact (Fintype.prod_equiv (Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)) _ _
    fun i ↦ by simp).symm

/-- **The zeros of the recurrence polynomials are real and simple** (compare Chihara, Ch. I,
§5). If `α_k` is real and `β_k > 0` for `1 ≤ k < n`, then
`p_n = monicThreeTerm α β n` is `∏ (X - e_i)` with real `e₀ < e₁ < ⋯ < e_{n-1}`: it is the
characteristic polynomial of the symmetric Jacobi matrix with diagonal `α_k` and off-diagonal
entries `√β_k`, whose eigenvalues are real and simple. -/
theorem exists_strictMono_monicThreeTerm_eq_prod (α β : ℕ → ℝ) {n : ℕ}
    (hβ : ∀ k, 0 < k → k < n → 0 < β k) :
    ∃ e : Fin n → ℝ, StrictMono e ∧ monicThreeTerm α β n = ∏ i, (X - C (e i)) := by
  have hJ := isHermitian_jacobiMatrix_sqrt α β n
  exact ⟨_, hJ.eigenvalues₀_rev_strictMono_of_jacobiMatrix fun k hk ↦
      (Real.sqrt_pos.2 (hβ (k + 1) k.succ_pos hk)).ne',
    monicThreeTerm_eq_prod_eigenvalues₀_rev α β (fun k hk hkn ↦ (hβ k hk hkn).le) hJ⟩

/-- **The zeros of a recurrence polynomial are bounded by its coefficients.** If `|α_k| ≤ A` for
`k < n`, `0 ≤ β_k` and `√β_k ≤ B` for `1 ≤ k < n`, and `0 ≤ B`, every real zero of
`p_n = monicThreeTerm α β n` has absolute value at most `A + 2 B`. -/
theorem abs_le_of_mem_roots_monicThreeTerm {α β : ℕ → ℝ} {n : ℕ} {A B : ℝ}
    (hβ : ∀ k, 0 < k → k < n → 0 ≤ β k) (hA : ∀ k < n, |α k| ≤ A) (hB₀ : 0 ≤ B)
    (hB : ∀ k, 0 < k → k < n → √(β k) ≤ B) {x : ℝ}
    (hx : x ∈ (monicThreeTerm α β n).roots) : |x| ≤ A + 2 * B := by
  -- Replace the `β_k` that do not enter `p_n` by `0`, so that `√β'_k ≤ B` for all `k`.
  set β' : ℕ → ℝ := fun k ↦ if 0 < k ∧ k < n then β k else 0
  have hβ' : monicThreeTerm α β n = monicThreeTerm α β' n :=
    monicThreeTerm_congr (fun _ _ ↦ rfl) fun k hk hkn ↦ by simp [β', hk, hkn]
  have hB' (k : ℕ) : √(β' k) ≤ B := by
    simp only [β']
    split_ifs with h
    exacts [hB k h.1 h.2, by simpa using hB₀]
  -- `x` is an eigenvalue of the symmetric Jacobi matrix of `p_n`, to which Gershgorin's theorem
  -- applies.
  set J := jacobiMatrix (fun k ↦ √(β' (k + 1))) α (fun k ↦ √(β' k)) n
  have hroot : J.charpoly.IsRoot x := by
    rw [charpoly_jacobiMatrix_sqrt α β' fun k hk hkn ↦ by simp [β', hk, hkn, hβ k hk hkn], ← hβ']
    exact (mem_roots'.1 hx).2
  obtain ⟨k, hk⟩ := Matrix.exists_mem_closedBall_of_isRoot_charpoly hroot
  have hkk : J k k = α k := jacobiMatrix_apply_self _ _ _ k
  have hrow : ∑ j, |J k j| ≤ |α k| + |√(β' (k + 1))| + |√(β' k)| :=
    sum_comp_jacobiMatrix_apply_le _ abs_zero abs_nonneg k
  rw [← add_sum_erase _ _ (mem_univ k), hkk, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)] at hrow
  rw [Metric.mem_closedBall, hkk, Real.dist_eq] at hk
  simp only [Real.norm_eq_abs] at hk
  calc |x| ≤ |α k| + |x - α k| := by simpa using abs_add_le (α k) (x - α k)
    _ ≤ A + 2 * B := by linarith [hA k k.isLt, hB' (k + 1), hB' k]

end Polynomial
