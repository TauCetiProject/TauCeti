/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.LinearAlgebra.Matrix.Irreducible.PeripheralSpectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Irreducible.CyclicClasses
import TauCeti.LinearAlgebra.Matrix.Irreducible.PositiveEntries

/-!
# Peripheral spectra of small matrices

The eigenvalues of maximal modulus of some small nonnegative matrices, computed from their period
and their Perron root through `Matrix.peripheral_spectrum`.

* `[[0, 2], [8, 0]]` has period `2` and Perron root `4`: the peripheral eigenvalues are `±4`.
* The 3-cycle with weights `1, 2, 4` has period `3` and Perron root `2`: the peripheral eigenvalues
  are the three cube roots of `8`.
* The 4-cycle `0 → 1 → 2 → 3 → 0` with the extra arrow `0 → 3` has cycles of lengths `4` and `2`,
  hence period `2`, although it contains a cycle of length `4`. The square of its Perron root is
  the golden ratio.
* The path on three vertices and the star with three leaves have period `2` and Perron roots `√2`
  and `√3`. For the star, `0` is a double eigenvalue: only the peripheral eigenvalues are simple.
* The reducible matrix `[[0, 1, 0], [1, 0, 0], [0, 0, 1]]` has the positive eigenvector `(1, 1, 1)`
  for `1` and period `2` at its first index, but `1` is a double root of its characteristic
  polynomial: irreducibility cannot be dropped in `Matrix.peripheral_spectrum`.
-/

public section

namespace TauCeti.PeripheralSpectrumExamples

open Matrix Polynomial

/-! ### The matrix `[[0, 2], [8, 0]]` -/

/-- The weighted 2-cycle with weights `2` and `8`. -/
def scaledSwap : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 2; 8, 0]

/-- The matrix `[[0, 2], [8, 0]]` is irreducible. -/
theorem isIrreducible_scaledSwap : scaledSwap.IsIrreducible :=
  isIrreducible_of_forall_pos_add_one
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [scaledSwap])
    fun i ↦ by fin_cases i <;> simp [scaledSwap]

/-- The matrix `[[0, 2], [8, 0]]` has period two. -/
theorem period_scaledSwap : scaledSwap.period 0 = 2 := by
  refine Nat.dvd_antisymm (period_dvd_of_pow_apply_pos (k := 2) ?_)
    (dvd_period_of_forall_eq_add_one isIrreducible_scaledSwap.nonneg (c := ![0, 1])
      (fun j k ↦ ?_) 0)
  · simp [scaledSwap, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j <;> fin_cases k <;> first | exact fun _ ↦ by decide | simp [scaledSwap]

/-- The eigenvalues of modulus `4` of `[[0, 2], [8, 0]]` are `4` and `-4`. -/
theorem peripheral_scaledSwap :
    {μ : ℂ | μ ∈ spectrum ℂ (scaledSwap.map (↑) : Matrix (Fin 2) (Fin 2) ℂ) ∧ ‖μ‖ = 4} =
      {4, -4} := by
  have h := (peripheral_spectrum isIrreducible_scaledSwap 0 (v := ![1, 2]) (r := 4)
    (fun j ↦ by fin_cases j <;> simp)
    (by ext j; fin_cases j <;> norm_num [scaledSwap, mulVec, dotProduct])).1
  rw [h, period_scaledSwap]
  ext μ
  simp [sq_eq_sq_iff_eq_or_eq_neg]

/-! ### The 3-cycle with weights `1, 2, 4` -/

/-- The weighted 3-cycle `0 → 1 → 2 → 0` with weights `1`, `2` and `4`. -/
def weightedCycle : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, 0, 2; 4, 0, 0]

/-- The weighted 3-cycle is irreducible. -/
theorem isIrreducible_weightedCycle : weightedCycle.IsIrreducible :=
  isIrreducible_of_forall_pos_add_one
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [weightedCycle])
    fun i ↦ by fin_cases i <;> simp [weightedCycle]

/-- The weighted 3-cycle has period three. -/
theorem period_weightedCycle : weightedCycle.period 0 = 3 := by
  refine Nat.dvd_antisymm (period_dvd_of_pow_apply_pos (k := 3) ?_)
    (dvd_period_of_forall_eq_add_one isIrreducible_weightedCycle.nonneg (c := ![0, 1, 2])
      (fun j k ↦ ?_) 0)
  · simp [weightedCycle, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  · fin_cases j <;> fin_cases k <;> first | exact fun _ ↦ by decide | simp [weightedCycle]

/-- The eigenvalues of modulus `2` of the weighted 3-cycle are the three cube roots of `8`. -/
theorem peripheral_weightedCycle :
    {μ : ℂ | μ ∈ spectrum ℂ (weightedCycle.map (↑) : Matrix (Fin 3) (Fin 3) ℂ) ∧ ‖μ‖ = 2} =
        {μ : ℂ | μ ^ 3 = 8} ∧ {μ : ℂ | μ ^ 3 = 8}.ncard = 3 := by
  have h := peripheral_spectrum isIrreducible_weightedCycle 0 (v := ![1, 2, 2]) (r := 2)
    (fun j ↦ by fin_cases j <;> simp)
    (by ext j; fin_cases j <;> norm_num [weightedCycle, mulVec, dotProduct, Fin.sum_univ_three])
  have h8 : ((2 : ℝ) : ℂ) ^ 3 = 8 := by norm_num
  rw [period_weightedCycle, h8] at h
  exact ⟨h.1, h.1 ▸ h.2.1⟩

/-! ### The 4-cycle with a chord -/

/-- The 4-cycle `0 → 1 → 2 → 3 → 0` with the extra arrow `0 → 3`. -/
@[expose] def chordedCycle : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0]

/-- The 4-cycle with the arrow `0 → 3` is irreducible. -/
theorem isIrreducible_chordedCycle : chordedCycle.IsIrreducible :=
  isIrreducible_of_forall_pos_add_one
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [chordedCycle])
    fun i ↦ by fin_cases i <;> simp [chordedCycle]

/-- The 4-cycle with the arrow `0 → 3` has period two. -/
theorem period_chordedCycle : chordedCycle.period 0 = 2 := by
  refine Nat.dvd_antisymm (period_dvd_of_pow_apply_pos (k := 2) ?_)
    (dvd_period_of_forall_eq_add_one isIrreducible_chordedCycle.nonneg (c := ![0, 1, 0, 1])
      (fun j k ↦ ?_) 0)
  · simp [chordedCycle, sq, Matrix.mul_apply, Fin.sum_univ_four]
  · fin_cases j <;> fin_cases k <;> first | exact fun _ ↦ by decide | simp [chordedCycle]

/-- The eigenvalues of maximal modulus of the 4-cycle with the arrow `0 → 3` are the two square
roots of the golden ratio. -/
theorem peripheral_chordedCycle :
    {μ : ℂ | μ ∈ spectrum ℂ (chordedCycle.map (↑) : Matrix (Fin 4) (Fin 4) ℂ) ∧
      ‖μ‖ = √Real.goldenRatio} = {μ : ℂ | μ ^ 2 = Real.goldenRatio} := by
  have key {s : ℝ} (hs : 0 < s) (hs4 : s ^ 4 = s ^ 2 + 1) :=
    (peripheral_spectrum isIrreducible_chordedCycle 0 (v := ![s ^ 3, 1, s, s ^ 2])
      (r := s) (fun j ↦ by fin_cases j <;> simp [hs])
      (by
        ext j
        fin_cases j <;> simp [chordedCycle, mulVec, dotProduct, Fin.sum_univ_four]
        · linear_combination -hs4
        all_goals ring)).1
  have hs : √Real.goldenRatio ^ 2 = Real.goldenRatio := Real.sq_sqrt Real.goldenRatio_pos.le
  rw [key (Real.sqrt_pos.mpr Real.goldenRatio_pos)
    (by rw [show 4 = 2 * 2 from rfl, pow_mul, hs, Real.goldenRatio_sq]),
    period_chordedCycle, ← Complex.ofReal_pow, hs]

/-! ### The path on three vertices and the star with three leaves -/

/-- The adjacency matrix of the path on three vertices, with middle vertex `1`. -/
def pathThree : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, 0, 1; 0, 1, 0]

/-- The path on three vertices has an irreducible adjacency matrix. -/
theorem isIrreducible_pathThree : pathThree.IsIrreducible :=
  isIrreducible_of_forall_ne_pos
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [pathThree]) 1
    fun i ↦ by fin_cases i <;> simp [pathThree]

/-- The path on three vertices has period two. -/
theorem period_pathThree : pathThree.period 0 = 2 := by
  refine Nat.dvd_antisymm (period_dvd_of_pow_apply_pos (k := 2) ?_)
    (dvd_period_of_forall_eq_add_one isIrreducible_pathThree.nonneg (c := ![0, 1, 0])
      (fun j k ↦ ?_) 0)
  · simp [pathThree, sq, Matrix.mul_apply, Fin.sum_univ_three]
  · fin_cases j <;> fin_cases k <;> first | exact fun _ ↦ by decide | simp [pathThree]

/-- The eigenvalues of modulus `√2` of the path on three vertices are the square roots of `2`. -/
theorem peripheral_pathThree :
    {μ : ℂ | μ ∈ spectrum ℂ (pathThree.map (↑) : Matrix (Fin 3) (Fin 3) ℂ) ∧ ‖μ‖ = √2} =
      {μ : ℂ | μ ^ 2 = 2} := by
  have h := (peripheral_spectrum isIrreducible_pathThree 0 (v := ![1, √2, 1]) (r := √2)
    (fun j ↦ by fin_cases j <;> simp)
    (by ext j; fin_cases j <;> norm_num [pathThree, mulVec, dotProduct, Fin.sum_univ_three])).1
  rw [h, period_pathThree]
  norm_cast
  simp

/-- The adjacency matrix of the star with centre `0` and three leaves. -/
def threeStar : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0]

/-- The star with three leaves has an irreducible adjacency matrix. -/
theorem isIrreducible_threeStar : threeStar.IsIrreducible :=
  isIrreducible_of_forall_ne_pos
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [threeStar]) 0
    fun i ↦ by fin_cases i <;> simp [threeStar]

/-- The star with three leaves has period two. -/
theorem period_threeStar : threeStar.period 0 = 2 := by
  refine Nat.dvd_antisymm (period_dvd_of_pow_apply_pos (k := 2) ?_)
    (dvd_period_of_forall_eq_add_one isIrreducible_threeStar.nonneg (c := ![0, 1, 1, 1])
      (fun j k ↦ ?_) 0)
  · norm_num [threeStar, sq, Matrix.mul_apply, Fin.sum_univ_four]
  · fin_cases j <;> fin_cases k <;> first | exact fun _ ↦ by decide | simp [threeStar]

/-- The eigenvalues of modulus `√3` of the star with three leaves are the square roots of `3`. -/
theorem peripheral_threeStar :
    {μ : ℂ | μ ∈ spectrum ℂ (threeStar.map (↑) : Matrix (Fin 4) (Fin 4) ℂ) ∧ ‖μ‖ = √3} =
      {μ : ℂ | μ ^ 2 = 3} := by
  have h := (peripheral_spectrum isIrreducible_threeStar 0 (v := ![√3, 1, 1, 1]) (r := √3)
    (fun j ↦ by fin_cases j <;> simp)
    (by ext j; fin_cases j <;> norm_num [threeStar, mulVec, dotProduct, Fin.sum_univ_four])).1
  rw [h, period_threeStar]
  norm_cast
  simp

/-- The characteristic polynomial of the star with three leaves. -/
theorem charpoly_threeStar : threeStar.charpoly = X ^ 2 * (X ^ 2 - 3) := by
  simp [charpoly, charmatrix, threeStar, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The eigenvalue `0` of the star with three leaves is not simple, unlike the peripheral ones. -/
theorem rootMultiplicity_zero_charpoly_threeStar : threeStar.charpoly.rootMultiplicity 0 = 2 := by
  have h : ¬IsRoot (X ^ 2 - 3 : ℝ[X]) 0 := by simp
  have h' : (X ^ 2 - 3 : ℝ[X]) ≠ 0 := fun h0 ↦ h (by rw [h0, IsRoot.def, eval_zero])
  have hX : threeStar.charpoly = (X ^ 2 - 3) * (X - C 0) ^ 2 := by
    rw [charpoly_threeStar, C_0, sub_zero, mul_comm]
  rw [hX, rootMultiplicity_mul_X_sub_C_pow h', rootMultiplicity_eq_zero h]

/-! ### A reducible matrix -/

/-- The direct sum of the swap of two indices and of the `1 × 1` identity matrix. -/
def reducible : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 1]

/-- The constant vector `1` is a positive eigenvector of the reducible example, for `1`. -/
theorem reducible_mulVec_one : reducible *ᵥ 1 = (1 : ℝ) • 1 := by
  ext j
  fin_cases j <;> simp [reducible, mulVec, dotProduct, Fin.sum_univ_three]

/-- The first index of the reducible example has period two. -/
theorem period_reducible : reducible.period 0 = 2 := by
  have hsq : reducible ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reducible, sq, Matrix.mul_apply, Fin.sum_univ_three]
  refine Nat.dvd_antisymm (period_dvd_of_pow_apply_pos (by simp [hsq]))
    (dvd_period_iff_forall_mem_returnLengths.mpr fun k hk ↦ ?_)
  -- An odd power is the matrix itself, whose first diagonal entry vanishes.
  by_contra hodd
  obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hodd)
  rw [mem_returnLengths, pow_succ, pow_mul, hsq, one_pow, one_mul] at hk
  simp [reducible] at hk

/-- The characteristic polynomial of the reducible example. -/
theorem charpoly_reducible : reducible.charpoly = (X - 1) ^ 2 * (X + 1) := by
  simp [charpoly, charmatrix, reducible, det_fin_three]
  ring

/-- The eigenvalue `1` of the reducible example is not simple, although it belongs to a positive
eigenvector: irreducibility is needed for the simplicity of the peripheral eigenvalues. -/
theorem rootMultiplicity_one_charpoly_reducible :
    reducible.charpoly.rootMultiplicity 1 = 2 := by
  have h : ¬IsRoot (X + 1 : ℝ[X]) 1 := by norm_num [IsRoot.def]
  have h' : (X + 1 : ℝ[X]) ≠ 0 := fun h0 ↦ h (by rw [h0, IsRoot.def, eval_zero])
  have hX : reducible.charpoly = (X + 1) * (X - C 1) ^ 2 := by
    rw [charpoly_reducible, C_1, mul_comm]
  rw [hX, rootMultiplicity_mul_X_sub_C_pow h', rootMultiplicity_eq_zero h]

end TauCeti.PeripheralSpectrumExamples
