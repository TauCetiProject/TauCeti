/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The CMV matrix

For a sequence `α : ℕ → ℂ` and `ρ = √(1 - |α|²)`, let `Θ(α) = [[conj α, ρ], [ρ, -α]]`. The CMV
matrix of `α` is the product `C = L M` of the two block diagonal infinite matrices
`L = Θ(α₀) ⊕ Θ(α₂) ⊕ Θ(α₄) ⊕ ⋯` and `M = 1 ⊕ Θ(α₁) ⊕ Θ(α₃) ⊕ ⋯`, where in `M` the blocks sit on
the index pairs `{1, 2}, {3, 4}, …`. Infinite matrices are functions `ℕ → ℕ → ℂ`. Every row and
every column of `L` and of `M` has at most two nonzero entries, so the product is a finite sum.

The CMV representation theorem says that when `α` is the sequence of Verblunsky coefficients of a
nontrivial probability measure `μ` on the unit circle, `C` is the matrix of multiplication by `z`
in the orthonormal basis of `L²(μ)` obtained from `1, z, z⁻¹, z², z⁻², …`, the unit circle
analogue of the Jacobi matrix of a measure on the real line. This file develops only the
algebraic side, for an arbitrary sequence `α`, and does not involve measures.

For coefficients in the closed unit disc each block `Θ(α)` is a symmetric unitary matrix, so `L`
and `M` are symmetric with orthonormal columns and rows. Consequently `C` has orthonormal columns
and orthonormal rows, and it is five-diagonal: `C i k = 0` when `|i - k| > 2`. Sums over all rows
or columns are written as sums over `Finset.range N` for every `N` beyond the last index at which
the summand can be nonzero.

## Main definitions

* `TauCeti.cmvTheta a`: the `2 × 2` block `[[conj a, ρ], [ρ, -a]]`.
* `TauCeti.cmvL α`, `TauCeti.cmvM α`: the block diagonal factors `L` and `M`.
* `TauCeti.cmvMatrix α`: the CMV matrix `L M`.

## Main statements

* `TauCeti.cmvTheta_mem_unitaryGroup`: `Θ(a)` is unitary for `‖a‖ ≤ 1`.
* `TauCeti.sum_range_conj_cmvMatrix_mul_cmvMatrix`: the columns of the CMV matrix are orthonormal.
* `TauCeti.sum_range_cmvMatrix_mul_conj_cmvMatrix`: the rows of the CMV matrix are orthonormal.
* `TauCeti.cmvMatrix_eq_zero_of_add_two_lt_or_add_two_lt`: the CMV matrix is five-diagonal.
* `TauCeti.cmvMatrix_unitary`: the three statements above, bundled.

## References

* M. J. Cantero, L. Moral, L. Velázquez, *Five-diagonal matrices and zeros of orthogonal
  polynomials on the unit circle*, Linear Algebra Appl. 362 (2003), 29-56.
* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), (5.5)-(5.8), §5 of the preprint
  arXiv:math/0502485v1.
* L. Golinskii, *Orthogonal polynomials on the unit circle*, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, *Encyclopedia of Special Functions: The Askey-Bateman Project*,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; (9.5.1)-(9.5.3), p. 221.
-/

public section

noncomputable section

open ComplexConjugate Finset

namespace TauCeti

/-! ### The `2 × 2` blocks -/

/-- The `2 × 2` block `Θ(a) = [[conj a, ρ], [ρ, -a]]` of the CMV matrix, with
`ρ = √(1 - |a|²)`. -/
def cmvTheta (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![conj a, (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ); (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ), -a]

@[simp]
theorem cmvTheta_apply_zero_zero (a : ℂ) : cmvTheta a 0 0 = conj a := (rfl)

@[simp]
theorem cmvTheta_apply_zero_one (a : ℂ) :
    cmvTheta a 0 1 = (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) := (rfl)

@[simp]
theorem cmvTheta_apply_one_zero (a : ℂ) :
    cmvTheta a 1 0 = (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) := (rfl)

@[simp]
theorem cmvTheta_apply_one_one (a : ℂ) : cmvTheta a 1 1 = -a := (rfl)

/-- The block `Θ(a)` is symmetric. -/
@[simp]
theorem cmvTheta_transpose (a : ℂ) : (cmvTheta a).transpose = cmvTheta a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- For `‖a‖ ≤ 1` the block `Θ(a)` is unitary. -/
theorem cmvTheta_mem_unitaryGroup {a : ℂ} (ha : ‖a‖ ≤ 1) :
    cmvTheta a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hρ : (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) * (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) = 1 - (‖a‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith [norm_nonneg a])]
    push_cast
    ring
  have ha' : a * conj a = (‖a‖ : ℂ) ^ 2 := Complex.mul_conj' a
  have ha'' : conj a * a = (‖a‖ : ℂ) ^ 2 := by rw [mul_comm, ha']
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.conj_ofReal, hρ, ha',
      ha''] <;> ring

/-- The entries of `Θ(a)` for `‖a‖ ≤ 1` satisfy the column orthonormality relations. -/
private theorem sum_conj_cmvTheta_mul_cmvTheta {a : ℂ} (ha : ‖a‖ ≤ 1) (s t : Fin 2) :
    conj (cmvTheta a 0 s) * cmvTheta a 0 t + conj (cmvTheta a 1 s) * cmvTheta a 1 t =
      if s = t then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 (cmvTheta_mem_unitaryGroup ha)) s) t
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h
  simpa [Matrix.star_apply] using h

/-! ### The factor `L` -/

/-- The factor `L = Θ(α₀) ⊕ Θ(α₂) ⊕ Θ(α₄) ⊕ ⋯` of the CMV matrix: the block `Θ(α₂ₘ)` occupies
rows and columns `2m` and `2m + 1`. -/
def cmvL (α : ℕ → ℂ) (i j : ℕ) : ℂ :=
  if i / 2 = j / 2 then cmvTheta (α (2 * (i / 2))) (Fin.ofNat 2 i) (Fin.ofNat 2 j) else 0

theorem cmvL_of_div_eq {α : ℕ → ℂ} {i j : ℕ} (h : i / 2 = j / 2) :
    cmvL α i j = cmvTheta (α (2 * (i / 2))) (Fin.ofNat 2 i) (Fin.ofNat 2 j) := ite_eq_left h

theorem cmvL_of_div_ne {α : ℕ → ℂ} {i j : ℕ} (h : i / 2 ≠ j / 2) : cmvL α i j = 0 := ite_eq_right h

private theorem fin_ofNat_two_mul (m : ℕ) : Fin.ofNat 2 (2 * m) = 0 := by
  ext; simp

private theorem fin_ofNat_two_mul_add_one (m : ℕ) : Fin.ofNat 2 (2 * m + 1) = 1 := by
  ext; simp [Nat.add_mod]

@[simp]
theorem cmvL_two_mul_two_mul (α : ℕ → ℂ) (m : ℕ) : cmvL α (2 * m) (2 * m) = conj (α (2 * m)) := by
  rw [cmvL_of_div_eq rfl, fin_ofNat_two_mul]
  simp

@[simp]
theorem cmvL_two_mul_two_mul_add_one (α : ℕ → ℂ) (m : ℕ) :
    cmvL α (2 * m) (2 * m + 1) = (Real.sqrt (1 - ‖α (2 * m)‖ ^ 2) : ℂ) := by
  rw [cmvL_of_div_eq (by omega), fin_ofNat_two_mul, fin_ofNat_two_mul_add_one]
  simp

@[simp]
theorem cmvL_two_mul_add_one_two_mul (α : ℕ → ℂ) (m : ℕ) :
    cmvL α (2 * m + 1) (2 * m) = (Real.sqrt (1 - ‖α (2 * m)‖ ^ 2) : ℂ) := by
  rw [cmvL_of_div_eq (by omega), fin_ofNat_two_mul, fin_ofNat_two_mul_add_one,
    show (2 * m + 1) / 2 = m by omega]
  simp

@[simp]
theorem cmvL_two_mul_add_one_two_mul_add_one (α : ℕ → ℂ) (m : ℕ) :
    cmvL α (2 * m + 1) (2 * m + 1) = -α (2 * m) := by
  rw [cmvL_of_div_eq rfl, fin_ofNat_two_mul_add_one, show (2 * m + 1) / 2 = m by omega]
  simp

@[simp]
theorem cmvL_zero_zero (α : ℕ → ℂ) : cmvL α 0 0 = conj (α 0) := by
  simpa using cmvL_two_mul_two_mul α 0

@[simp]
theorem cmvL_zero_one (α : ℕ → ℂ) : cmvL α 0 1 = (Real.sqrt (1 - ‖α 0‖ ^ 2) : ℂ) := by
  simpa using cmvL_two_mul_two_mul_add_one α 0

@[simp]
theorem cmvL_one_zero (α : ℕ → ℂ) : cmvL α 1 0 = (Real.sqrt (1 - ‖α 0‖ ^ 2) : ℂ) := by
  simpa using cmvL_two_mul_add_one_two_mul α 0

@[simp]
theorem cmvL_one_one (α : ℕ → ℂ) : cmvL α 1 1 = -α 0 := by
  simpa using cmvL_two_mul_add_one_two_mul_add_one α 0

/-- Removing the first block of `L` gives the factor `L` of the sequence `n ↦ α (n + 2)`. -/
theorem cmvL_add_two_add_two (α : ℕ → ℂ) (i j : ℕ) :
    cmvL α (i + 2) (j + 2) = cmvL (fun n ↦ α (n + 2)) i j := by
  simp only [cmvL, show (i + 2) / 2 = i / 2 + 1 by omega, show (j + 2) / 2 = j / 2 + 1 by omega,
    add_left_inj, show 2 * (i / 2 + 1) = 2 * (i / 2) + 2 by ring]
  congr 2 <;> ext <;> simp only [Fin.val_ofNat] <;> omega

/-- The factor `L` is symmetric. -/
theorem cmvL_comm (α : ℕ → ℂ) (i j : ℕ) : cmvL α j i = cmvL α i j := by
  by_cases h : i / 2 = j / 2
  · rw [cmvL_of_div_eq h, cmvL_of_div_eq h.symm, h, ← Matrix.transpose_apply (cmvTheta _),
      cmvTheta_transpose]
  · rw [cmvL_of_div_ne h, cmvL_of_div_ne (Ne.symm h)]

/-- The factor `L` is tridiagonal. -/
theorem cmvL_eq_zero_of_add_one_lt_or_add_one_lt (α : ℕ → ℂ) {i j : ℕ}
    (h : i + 1 < j ∨ j + 1 < i) : cmvL α i j = 0 :=
  cmvL_of_div_ne (by omega)

/-- The columns of `L` are orthonormal when its coefficients `α₂ₘ` lie in the closed unit disc.
Column `p` vanishes beyond row `p + 1`, so the sum over `Finset.range N` is the sum over all rows
as soon as `min p q + 2 ≤ N`. -/
theorem sum_range_conj_cmvL_mul_cmvL {α : ℕ → ℂ} (hα : ∀ m, ‖α (2 * m)‖ ≤ 1) {N p q : ℕ}
    (hN : min p q + 2 ≤ N) :
    ∑ l ∈ range N, conj (cmvL α l p) * cmvL α l q = if p = q then 1 else 0 := by
  by_cases hpq : p / 2 = q / 2
  · set m := p / 2
    have hsub : ({2 * m, 2 * m + 1} : Finset ℕ) ⊆ range N := by
      intro l hl
      simp only [mem_insert, mem_singleton] at hl
      simp only [mem_range]
      omega
    rw [← sum_subset hsub (fun l _ hl ↦ ?_), sum_pair (by omega),
      cmvL_of_div_eq (show (2 * m) / 2 = p / 2 by omega),
      cmvL_of_div_eq (show (2 * m) / 2 = q / 2 by omega),
      cmvL_of_div_eq (show (2 * m + 1) / 2 = p / 2 by omega),
      cmvL_of_div_eq (show (2 * m + 1) / 2 = q / 2 by omega),
      show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega, fin_ofNat_two_mul,
      fin_ofNat_two_mul_add_one, sum_conj_cmvTheta_mul_cmvTheta (hα m)]
    · congr 1
      apply propext
      simp only [Fin.ext_iff, Fin.val_ofNat]
      omega
    · simp only [mem_insert, mem_singleton, not_or] at hl
      rw [cmvL_of_div_ne (show l / 2 ≠ p / 2 by omega), map_zero, zero_mul]
  · rw [ite_eq_right (by rintro rfl; exact hpq rfl)]
    refine sum_eq_zero fun l _ ↦ ?_
    by_cases hlp : l / 2 = p / 2
    · rw [cmvL_of_div_ne (show l / 2 ≠ q / 2 by omega), mul_zero]
    · rw [cmvL_of_div_ne hlp, map_zero, zero_mul]

/-- Conjugating an orthonormality relation `∑ conj (f l) * g l = δ` gives
`∑ f l * conj (g l) = δ`. -/
private theorem sum_mul_conj_eq_ite {s : Finset ℕ} {f g : ℕ → ℂ} {c : Prop} [Decidable c]
    (h : ∑ l ∈ s, conj (f l) * g l = if c then 1 else 0) :
    ∑ l ∈ s, f l * conj (g l) = if c then 1 else 0 := by
  have h' := congrArg conj h
  simp only [map_sum, map_mul, Complex.conj_conj] at h'
  rw [h']
  split_ifs <;> simp

/-- Row orthonormality follows from column orthonormality for a symmetric infinite matrix. -/
private theorem sum_range_mul_conj_of_comm {A : ℕ → ℕ → ℂ} (hA : ∀ i j, A j i = A i j)
    {N p q : ℕ} (h : ∑ l ∈ range N, conj (A l p) * A l q = if p = q then 1 else 0) :
    ∑ l ∈ range N, A p l * conj (A q l) = if p = q then 1 else 0 := by
  simpa only [hA _ p, hA _ q] using sum_mul_conj_eq_ite h

/-- The rows of `L` are orthonormal when its coefficients `α₂ₘ` lie in the closed unit disc. -/
theorem sum_range_cmvL_mul_conj_cmvL {α : ℕ → ℂ} (hα : ∀ m, ‖α (2 * m)‖ ≤ 1) {N p q : ℕ}
    (hN : min p q + 2 ≤ N) :
    ∑ l ∈ range N, cmvL α p l * conj (cmvL α q l) = if p = q then 1 else 0 :=
  sum_range_mul_conj_of_comm (cmvL_comm α) (sum_range_conj_cmvL_mul_cmvL hα hN)

/-! ### The factor `M` -/

/-- The factor `M = 1 ⊕ Θ(α₁) ⊕ Θ(α₃) ⊕ ⋯` of the CMV matrix: the entry `1` sits at `(0, 0)` and
the block `Θ(α₂ₘ₊₁)` occupies rows and columns `2m + 1` and `2m + 2`. Away from row and column
`0` it is the factor `L` of the shifted sequence `n ↦ α (n + 1)`. -/
def cmvM (α : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | i + 1, j + 1 => cmvL (fun n ↦ α (n + 1)) i j
  | _, _ => 0

@[simp]
theorem cmvM_zero_zero (α : ℕ → ℂ) : cmvM α 0 0 = 1 := (rfl)

@[simp]
theorem cmvM_zero_succ (α : ℕ → ℂ) (j : ℕ) : cmvM α 0 (j + 1) = 0 := (rfl)

@[simp]
theorem cmvM_succ_zero (α : ℕ → ℂ) (i : ℕ) : cmvM α (i + 1) 0 = 0 := (rfl)

@[simp]
theorem cmvM_succ_succ (α : ℕ → ℂ) (i j : ℕ) :
    cmvM α (i + 1) (j + 1) = cmvL (fun n ↦ α (n + 1)) i j := (rfl)

/-- The factor `M` written as a single `if`-expression in the entries of the blocks `Θ(α₂ₘ₊₁)`. -/
theorem cmvM_eq_ite (α : ℕ → ℂ) (i j : ℕ) :
    cmvM α i j =
      if i = 0 ∧ j = 0 then 1
      else if i ≠ 0 ∧ j ≠ 0 ∧ (i + 1) / 2 = (j + 1) / 2 then
        cmvTheta (α (2 * ((i + 1) / 2) - 1)) (Fin.ofNat 2 (i + 1)) (Fin.ofNat 2 (j + 1))
      else 0 := by
  cases i with
  | zero => cases j <;> simp
  | succ i =>
    cases j with
    | zero => simp
    | succ j =>
      rw [cmvM_succ_succ, cmvL]
      simp only [Nat.add_one_ne_zero, and_false, ite_false, ne_eq, not_false_eq_true, true_and,
        show (i + 1 + 1) / 2 = i / 2 + 1 by omega, show (j + 1 + 1) / 2 = j / 2 + 1 by omega,
        add_left_inj, show 2 * (i / 2 + 1) - 1 = 2 * (i / 2) + 1 by omega]
      congr 2 <;> ext <;> simp only [Fin.val_ofNat] <;> omega

/-- The entries of `M` outside its diagonal blocks vanish. -/
theorem cmvM_of_div_ne {α : ℕ → ℂ} {i j : ℕ} (h : (i + 1) / 2 ≠ (j + 1) / 2) : cmvM α i j = 0 := by
  cases i <;> cases j
  · omega
  · simp
  · simp
  · rw [cmvM_succ_succ]
    exact cmvL_of_div_ne (by omega)

/-- The factor `M` is symmetric. -/
theorem cmvM_comm (α : ℕ → ℂ) (i j : ℕ) : cmvM α j i = cmvM α i j := by
  cases i <;> cases j <;> simp [cmvL_comm]

/-- The factor `M` is tridiagonal. -/
theorem cmvM_eq_zero_of_add_one_lt_or_add_one_lt (α : ℕ → ℂ) {i j : ℕ}
    (h : i + 1 < j ∨ j + 1 < i) : cmvM α i j = 0 := by
  cases i <;> cases j
  · omega
  · simp
  · simp
  · rw [cmvM_succ_succ]
    exact cmvL_eq_zero_of_add_one_lt_or_add_one_lt _ (by omega)

/-- The columns of `M` are orthonormal when its coefficients `α₂ₘ₊₁` lie in the closed unit
disc. Column `p` vanishes beyond row `p + 1`, so the sum over `Finset.range N` is the sum over all
rows as soon as `min p q + 2 ≤ N`. -/
theorem sum_range_conj_cmvM_mul_cmvM {α : ℕ → ℂ} (hα : ∀ m, ‖α (2 * m + 1)‖ ≤ 1) {N p q : ℕ}
    (hN : min p q + 2 ≤ N) :
    ∑ l ∈ range N, conj (cmvM α l p) * cmvM α l q = if p = q then 1 else 0 := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ']
  cases p <;> cases q
  · simp
  · simp
  · simp
  · simpa using sum_range_conj_cmvL_mul_cmvL (α := fun n ↦ α (n + 1)) hα (by omega)

/-- The rows of `M` are orthonormal when its coefficients `α₂ₘ₊₁` lie in the closed unit disc. -/
theorem sum_range_cmvM_mul_conj_cmvM {α : ℕ → ℂ} (hα : ∀ m, ‖α (2 * m + 1)‖ ≤ 1) {N p q : ℕ}
    (hN : min p q + 2 ≤ N) :
    ∑ l ∈ range N, cmvM α p l * conj (cmvM α q l) = if p = q then 1 else 0 :=
  sum_range_mul_conj_of_comm (cmvM_comm α) (sum_range_conj_cmvM_mul_cmvM hα hN)

/-! ### The CMV matrix -/

/-- The CMV matrix `C = L M` of the sequence `α`. Row `i` of `L` vanishes beyond column `i + 1`,
so the product is the finite sum over `l < i + 2`. -/
def cmvMatrix (α : ℕ → ℂ) (i k : ℕ) : ℂ :=
  ∑ l ∈ range (i + 2), cmvL α i l * cmvM α l k

/-- The entry `C i k` is the sum `∑ₗ L i l M l k` over any range of `l` containing the support
`l ≤ i + 1` of row `i` of `L`. -/
theorem cmvMatrix_eq_sum_range (α : ℕ → ℂ) {i N : ℕ} (k : ℕ) (hN : i + 2 ≤ N) :
    cmvMatrix α i k = ∑ l ∈ range N, cmvL α i l * cmvM α l k := by
  refine sum_subset (range_subset_range.2 hN) fun l _ hl ↦ ?_
  rw [cmvL_eq_zero_of_add_one_lt_or_add_one_lt α (by simp at hl; omega), zero_mul]

/-- The entry `C i k` is the sum of the two products through the block of `L` containing row
`i`. -/
theorem cmvMatrix_apply (α : ℕ → ℂ) (i k : ℕ) :
    cmvMatrix α i k = cmvL α i (2 * (i / 2)) * cmvM α (2 * (i / 2)) k +
      cmvL α i (2 * (i / 2) + 1) * cmvM α (2 * (i / 2) + 1) k := by
  rw [cmvMatrix, ← sum_pair (show 2 * (i / 2) ≠ 2 * (i / 2) + 1 by omega)
    (f := fun l ↦ cmvL α i l * cmvM α l k)]
  symm
  refine sum_subset (fun l hl ↦ ?_) fun l _ hl ↦ ?_
  · simp only [mem_insert, mem_singleton] at hl
    simp only [mem_range]
    omega
  · simp only [mem_insert, mem_singleton, not_or] at hl
    rw [cmvL_of_div_ne (by omega), zero_mul]

/-! The entries of the CMV matrix inside its band, in the form of Simon's (5.8): rows `2m` and
`2m + 1` at columns `2m + 1` and `2m + 2`, rows `2m + 2` and `2m + 3` at columns `2m + 1` and
`2m + 2`, the entries of column `0`, and the two vanishing entries at distance `2` from the
diagonal. Since `simp` cannot match `2 * m + 1` against a numeral, the instances at `m = 0` are
stated separately, so that `simp` evaluates every entry of the top-left `3 × 3` block. -/

@[simp]
theorem cmvMatrix_zero_zero (α : ℕ → ℂ) : cmvMatrix α 0 0 = conj (α 0) := by
  simp [cmvMatrix_apply]

@[simp]
theorem cmvMatrix_one_zero (α : ℕ → ℂ) : cmvMatrix α 1 0 = (Real.sqrt (1 - ‖α 0‖ ^ 2) : ℂ) := by
  simp [cmvMatrix_apply]

@[simp]
theorem cmvMatrix_two_mul_two_mul_add_one (α : ℕ → ℂ) (m : ℕ) :
    cmvMatrix α (2 * m) (2 * m + 1) =
      conj (α (2 * m + 1)) * (Real.sqrt (1 - ‖α (2 * m)‖ ^ 2) : ℂ) := by
  rw [cmvMatrix_apply, show 2 * (2 * m / 2) = 2 * m by omega,
    cmvM_of_div_ne (i := 2 * m) (j := 2 * m + 1) (by omega)]
  simp
  ring

@[simp]
theorem cmvMatrix_two_mul_two_mul_add_two (α : ℕ → ℂ) (m : ℕ) :
    cmvMatrix α (2 * m) (2 * m + 2) =
      (Real.sqrt (1 - ‖α (2 * m + 1)‖ ^ 2) : ℂ) * (Real.sqrt (1 - ‖α (2 * m)‖ ^ 2) : ℂ) := by
  rw [cmvMatrix_apply, show 2 * (2 * m / 2) = 2 * m by omega,
    cmvM_of_div_ne (i := 2 * m) (j := 2 * m + 2) (by omega)]
  simp
  ring

@[simp]
theorem cmvMatrix_two_mul_add_one_two_mul_add_one (α : ℕ → ℂ) (m : ℕ) :
    cmvMatrix α (2 * m + 1) (2 * m + 1) =
      -(conj (α (2 * m + 1)) * α (2 * m)) := by
  rw [cmvMatrix_apply, show 2 * ((2 * m + 1) / 2) = 2 * m by omega,
    cmvM_of_div_ne (i := 2 * m) (j := 2 * m + 1) (by omega)]
  simp
  ring

@[simp]
theorem cmvMatrix_two_mul_add_one_two_mul_add_two (α : ℕ → ℂ) (m : ℕ) :
    cmvMatrix α (2 * m + 1) (2 * m + 2) =
      -((Real.sqrt (1 - ‖α (2 * m + 1)‖ ^ 2) : ℂ) * α (2 * m)) := by
  rw [cmvMatrix_apply, show 2 * ((2 * m + 1) / 2) = 2 * m by omega,
    cmvM_of_div_ne (i := 2 * m) (j := 2 * m + 2) (by omega)]
  simp
  ring

@[simp]
theorem cmvMatrix_two_mul_add_two_two_mul_add_one (α : ℕ → ℂ) (m : ℕ) :
    cmvMatrix α (2 * m + 2) (2 * m + 1) =
      conj (α (2 * m + 2)) * (Real.sqrt (1 - ‖α (2 * m + 1)‖ ^ 2) : ℂ) := by
  rw [cmvMatrix_apply, show 2 * ((2 * m + 2) / 2) = 2 * m + 2 by omega,
    cmvM_of_div_ne (i := 2 * m + 2 + 1) (j := 2 * m + 1) (by omega)]
  simp [cmvL_add_two_add_two]

@[simp]
theorem cmvMatrix_two_mul_add_two_two_mul_add_two (α : ℕ → ℂ) (m : ℕ) :
    cmvMatrix α (2 * m + 2) (2 * m + 2) =
      -(conj (α (2 * m + 2)) * α (2 * m + 1)) := by
  rw [cmvMatrix_apply, show 2 * ((2 * m + 2) / 2) = 2 * m + 2 by omega,
    cmvM_of_div_ne (i := 2 * m + 2 + 1) (j := 2 * m + 2) (by omega)]
  simp [cmvL_add_two_add_two]

@[simp]
theorem cmvMatrix_two_mul_add_three_two_mul_add_one (α : ℕ → ℂ) (m : ℕ) :
    cmvMatrix α (2 * m + 3) (2 * m + 1) =
      (Real.sqrt (1 - ‖α (2 * m + 2)‖ ^ 2) : ℂ) * (Real.sqrt (1 - ‖α (2 * m + 1)‖ ^ 2) : ℂ) := by
  rw [cmvMatrix_apply, show 2 * ((2 * m + 3) / 2) = 2 * m + 2 by omega,
    cmvM_of_div_ne (i := 2 * m + 2 + 1) (j := 2 * m + 1) (by omega)]
  simp [cmvL_add_two_add_two]

@[simp]
theorem cmvMatrix_two_mul_add_three_two_mul_add_two (α : ℕ → ℂ) (m : ℕ) :
    cmvMatrix α (2 * m + 3) (2 * m + 2) =
      -((Real.sqrt (1 - ‖α (2 * m + 2)‖ ^ 2) : ℂ) * α (2 * m + 1)) := by
  rw [cmvMatrix_apply, show 2 * ((2 * m + 3) / 2) = 2 * m + 2 by omega,
    cmvM_of_div_ne (i := 2 * m + 2 + 1) (j := 2 * m + 2) (by omega)]
  simp [cmvL_add_two_add_two]

@[simp]
theorem cmvMatrix_zero_one (α : ℕ → ℂ) :
    cmvMatrix α 0 1 = conj (α 1) * (Real.sqrt (1 - ‖α 0‖ ^ 2) : ℂ) := by
  simpa using cmvMatrix_two_mul_two_mul_add_one α 0

@[simp]
theorem cmvMatrix_two_mul_add_two_two_mul (α : ℕ → ℂ) (m : ℕ) :
    cmvMatrix α (2 * m + 2) (2 * m) = 0 := by
  rw [cmvMatrix_apply, cmvM_of_div_ne (by omega), cmvM_of_div_ne (by omega), mul_zero, mul_zero,
    add_zero]

@[simp]
theorem cmvMatrix_two_mul_add_one_two_mul_add_three (α : ℕ → ℂ) (m : ℕ) :
    cmvMatrix α (2 * m + 1) (2 * m + 3) = 0 := by
  rw [cmvMatrix_apply, cmvM_of_div_ne (by omega), cmvM_of_div_ne (by omega), mul_zero, mul_zero,
    add_zero]

@[simp]
theorem cmvMatrix_zero_two (α : ℕ → ℂ) :
    cmvMatrix α 0 2 = (Real.sqrt (1 - ‖α 1‖ ^ 2) : ℂ) * (Real.sqrt (1 - ‖α 0‖ ^ 2) : ℂ) := by
  simpa using cmvMatrix_two_mul_two_mul_add_two α 0

@[simp]
theorem cmvMatrix_one_one (α : ℕ → ℂ) :
    cmvMatrix α 1 1 = -(conj (α 1) * α 0) := by
  simpa using cmvMatrix_two_mul_add_one_two_mul_add_one α 0

@[simp]
theorem cmvMatrix_one_two (α : ℕ → ℂ) :
    cmvMatrix α 1 2 = -((Real.sqrt (1 - ‖α 1‖ ^ 2) : ℂ) * α 0) := by
  simpa using cmvMatrix_two_mul_add_one_two_mul_add_two α 0

@[simp]
theorem cmvMatrix_one_three (α : ℕ → ℂ) :
    cmvMatrix α 1 3 = 0 := by
  simpa using cmvMatrix_two_mul_add_one_two_mul_add_three α 0

@[simp]
theorem cmvMatrix_two_zero (α : ℕ → ℂ) :
    cmvMatrix α 2 0 = 0 := by
  simpa using cmvMatrix_two_mul_add_two_two_mul α 0

@[simp]
theorem cmvMatrix_two_one (α : ℕ → ℂ) :
    cmvMatrix α 2 1 = conj (α 2) * (Real.sqrt (1 - ‖α 1‖ ^ 2) : ℂ) := by
  simpa using cmvMatrix_two_mul_add_two_two_mul_add_one α 0

@[simp]
theorem cmvMatrix_two_two (α : ℕ → ℂ) :
    cmvMatrix α 2 2 = -(conj (α 2) * α 1) := by
  simpa using cmvMatrix_two_mul_add_two_two_mul_add_two α 0

@[simp]
theorem cmvMatrix_three_one (α : ℕ → ℂ) :
    cmvMatrix α 3 1 = (Real.sqrt (1 - ‖α 2‖ ^ 2) : ℂ) * (Real.sqrt (1 - ‖α 1‖ ^ 2) : ℂ) := by
  simpa using cmvMatrix_two_mul_add_three_two_mul_add_one α 0

@[simp]
theorem cmvMatrix_three_two (α : ℕ → ℂ) :
    cmvMatrix α 3 2 = -((Real.sqrt (1 - ‖α 2‖ ^ 2) : ℂ) * α 1) := by
  simpa using cmvMatrix_two_mul_add_three_two_mul_add_two α 0

/-- The CMV matrix is five-diagonal: `C i k = 0` when `|i - k| > 2`. -/
theorem cmvMatrix_eq_zero_of_add_two_lt_or_add_two_lt (α : ℕ → ℂ) {i k : ℕ}
    (h : i + 2 < k ∨ k + 2 < i) : cmvMatrix α i k = 0 := by
  refine sum_eq_zero fun l _ ↦ ?_
  by_cases hl : i + 1 < l ∨ l + 1 < i
  · rw [cmvL_eq_zero_of_add_one_lt_or_add_one_lt α hl, zero_mul]
  · rw [cmvM_eq_zero_of_add_one_lt_or_add_one_lt α (by omega), mul_zero]

/-- The product `C = A B` of two infinite matrices with orthonormal columns has orthonormal
columns, provided column `p` of `B` vanishes beyond row `p + 1`. Here `C l k` is given as
`∑ₚ A l p B p k` over every range containing `p ≤ l + 1`, and the column orthonormality of `A`
and `B` over `Finset.range N` holds as soon as `min p q + 2 ≤ N`. -/
private theorem sum_range_conj_mul_of_eq_sum {A B C : ℕ → ℕ → ℂ}
    (hC : ∀ l k N, l + 2 ≤ N → C l k = ∑ p ∈ range N, A l p * B p k)
    (hA : ∀ N p q, min p q + 2 ≤ N →
      ∑ l ∈ range N, conj (A l p) * A l q = if p = q then 1 else 0)
    (hB0 : ∀ p k, k + 1 < p → B p k = 0)
    (hB : ∀ N p q, min p q + 2 ≤ N →
      ∑ l ∈ range N, conj (B l p) * B l q = if p = q then 1 else 0)
    {N i k : ℕ} (hN : min i k + 3 ≤ N) :
    ∑ l ∈ range N, conj (C l i) * C l k = if i = k then 1 else 0 := by
  calc ∑ l ∈ range N, conj (C l i) * C l k
      = ∑ l ∈ range N, ∑ p ∈ range (N + 1), ∑ q ∈ range (N + 1),
          conj (B p i) * B q k * (conj (A l p) * A l q) := by
        refine sum_congr rfl fun l hl ↦ ?_
        rw [mem_range] at hl
        rw [hC l i (N + 1) (by omega), hC l k (N + 1) (by omega), map_sum, sum_mul_sum]
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
        rw [map_mul]
        ring
    _ = ∑ p ∈ range (N + 1), ∑ q ∈ range (N + 1),
          conj (B p i) * B q k * ∑ l ∈ range N, conj (A l p) * A l q := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun q _ ↦ (mul_sum _ _ _).symm
    _ = ∑ p ∈ range (N + 1), ∑ q ∈ range (N + 1),
          conj (B p i) * B q k * if p = q then 1 else 0 := by
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
        by_cases hp : i + 1 < p
        · rw [hB0 p i hp, map_zero, zero_mul, zero_mul, zero_mul]
        by_cases hq : k + 1 < q
        · rw [hB0 q k hq, mul_zero, zero_mul, zero_mul]
        rw [hA N p q (by omega)]
    _ = ∑ p ∈ range (N + 1), conj (B p i) * B p k := by
        refine sum_congr rfl fun p hp ↦ ?_
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq, ite_eq_left hp]
    _ = if i = k then 1 else 0 := hB (N + 1) i k (by omega)

/-- The columns of the CMV matrix are orthonormal when the coefficients lie in the closed unit
disc. Column `i` vanishes beyond row `i + 2`, so the sum over `Finset.range N` is the sum over all
rows as soon as `min i k + 3 ≤ N`. -/
theorem sum_range_conj_cmvMatrix_mul_cmvMatrix {α : ℕ → ℂ} (hα : ∀ n, ‖α n‖ ≤ 1) {N i k : ℕ}
    (hN : min i k + 3 ≤ N) :
    ∑ l ∈ range N, conj (cmvMatrix α l i) * cmvMatrix α l k = if i = k then 1 else 0 := by
  exact sum_range_conj_mul_of_eq_sum (A := cmvL α) (B := cmvM α) (C := cmvMatrix α)
    (fun l k N hN ↦ cmvMatrix_eq_sum_range α k hN)
    (fun _ _ _ ↦ sum_range_conj_cmvL_mul_cmvL fun m ↦ hα _)
    (fun _ _ h ↦ cmvM_eq_zero_of_add_one_lt_or_add_one_lt α (Or.inr h))
    (fun _ _ _ ↦ sum_range_conj_cmvM_mul_cmvM fun m ↦ hα _) hN

/-- The rows of the CMV matrix are orthonormal when the coefficients lie in the closed unit disc.
Row `i` vanishes beyond column `i + 2`, so the sum over `Finset.range N` is the sum over all
columns as soon as `min i k + 3 ≤ N`. -/
theorem sum_range_cmvMatrix_mul_conj_cmvMatrix {α : ℕ → ℂ} (hα : ∀ n, ‖α n‖ ≤ 1) {N i k : ℕ}
    (hN : min i k + 3 ≤ N) :
    ∑ l ∈ range N, cmvMatrix α i l * conj (cmvMatrix α k l) = if i = k then 1 else 0 := by
  -- The transpose of `C = L M` is `M L`, because `L` and `M` are symmetric; its columns are
  -- orthonormal by the same argument as for `C`.
  have hT : ∀ l k N, l + 2 ≤ N → cmvMatrix α k l = ∑ p ∈ range N, cmvM α l p * cmvL α p k := by
    intro l k N hN
    rw [cmvMatrix_eq_sum_range α l (show k + 2 ≤ N + k + 2 by omega)]
    rw [← sum_subset (range_subset_range.2 (show N ≤ N + k + 2 by omega)) fun p _ hp ↦ by
      rw [cmvM_eq_zero_of_add_one_lt_or_add_one_lt α (by simp at hp; omega), mul_zero]]
    · exact sum_congr rfl fun p _ ↦ by rw [cmvM_comm, cmvL_comm, mul_comm]
  have h := sum_range_conj_mul_of_eq_sum (A := cmvM α) (B := cmvL α)
    (C := fun l k ↦ cmvMatrix α k l) hT
    (fun _ _ _ ↦ sum_range_conj_cmvM_mul_cmvM fun m ↦ hα _)
    (fun _ _ h ↦ cmvL_eq_zero_of_add_one_lt_or_add_one_lt α (Or.inr h))
    (fun _ _ _ ↦ sum_range_conj_cmvL_mul_cmvL fun m ↦ hα _)
    hN
  exact sum_mul_conj_eq_ite h

/-- For coefficients in the closed unit disc the CMV matrix is unitary and five-diagonal: its
columns and its rows are orthonormal, and `C i k = 0` when `|i - k| > 2`. The sums run over
`Finset.range (i + k + 3)`, which contains every index at which the summands can be nonzero. -/
theorem cmvMatrix_unitary {α : ℕ → ℂ} (hα : ∀ n, ‖α n‖ ≤ 1) (i k : ℕ) :
    (∑ l ∈ range (i + k + 3), conj (cmvMatrix α l i) * cmvMatrix α l k =
        if i = k then 1 else 0) ∧
      (∑ l ∈ range (i + k + 3), cmvMatrix α i l * conj (cmvMatrix α k l) =
        if i = k then 1 else 0) ∧
      (i + 2 < k ∨ k + 2 < i → cmvMatrix α i k = 0) :=
  ⟨sum_range_conj_cmvMatrix_mul_cmvMatrix hα (by omega),
    sum_range_cmvMatrix_mul_conj_cmvMatrix hα (by omega),
    cmvMatrix_eq_zero_of_add_two_lt_or_add_two_lt α⟩

end TauCeti
