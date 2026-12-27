/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.TFAE
public import TauCeti.Analysis.ODE.RungeKutta.ANStability.Basic
public import TauCeti.Analysis.ODE.RungeKutta.BStability
public import TauCeti.Analysis.ODE.RungeKutta.LinearStability
import Mathlib.Tactic.TFAE

/-!
# B-stability, A-stability, and the Burrage–Butcher equivalence

This file connects B-stability, AN-stability, A-stability, and algebraic stability:

* Algebraic stability implies B-stability (`isBStable_of_isAlgebraicallyStable`).
* B-stability implies BN-stability on `ℂ` (`IsBStable.isBNStable`) and hence AN-stability for
  arbitrary nodes (`isANStable_of_isBStable`).
* AN-stability implies A-stability whenever `1 - z A` is invertible on the closed left half-plane
  (`isAStable_of_isANStable`, via the pointwise lemma `mem_stabilityRegion_of_isANStable`).
* For tableaux with pairwise distinct nodes, algebraic stability, B-stability, and AN-stability are
  equivalent (`isAlgebraicallyStable_tfae`, together with the pairwise equivalences
  `isBStable_iff_isAlgebraicallyStable`, `isBStable_iff_isANStable`, and
  `isBStable_iff_isBNStable`).

The trapezoidal rule is A-stable yet neither AN-stable nor B-stable. At `z = (-5, 0)` its
stage matrix has determinant one but `K(Z) = -3 / 2`.

## References

* K. Burrage and J. C. Butcher, *Stability criteria for implicit Runge–Kutta methods*,
  SIAM J. Numer. Anal. **16** (1979), 46–57.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer Series in Computational Mathematics 14,
  Springer, 1996, Section IV.12, Definitions 12.2 and 12.10, Theorems 12.4, 12.11, and 12.13, and
  Corollary 12.14, pp. 181–186.
-/

public section

open Matrix

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} {T : ButcherTableau s}

/-- B-stability implies BN-stability on `ℂ`. -/
theorem IsBStable.isBNStable (hT : T.IsBStable) : T.IsBNStable :=
  isBNStable_iff.mpr fun f hf t h y y' k k' hh hk hk' ↦
    isBStable_iff.mp hT ℂ f t h y y' k k' hf hh hk hk'

/-! ### Implications between B-, AN-, A-, and algebraic stability -/

/-- **B-stability implies AN-stability**, for arbitrary nodes (Hairer and Wanner,
Theorem IV.12.11). -/
theorem isANStable_of_isBStable (hT : T.IsBStable) : T.IsANStable :=
  isANStable_of_isBNStable hT.isBNStable

/-- For an AN-stable tableau, every `z` in the closed left half-plane at which `1 - z A` is
invertible belongs to the stability region. -/
theorem mem_stabilityRegion_of_isANStable (hT : T.IsANStable) {z : ℂ} (hz : z.re ≤ 0)
    (hdet : (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) : z ∈ T.stabilityRegion := by
  refine mem_stabilityRegion_iff.mpr ⟨hdet, ?_⟩
  rw [← T.anStabilityFunction_const]
  refine isANStable_iff.mp hT (fun _ ↦ z) (fun _ ↦ hz) (fun _ _ _ ↦ rfl) ?_
  rwa [one_sub_mul_diagonal_const]

/-- **AN-stability implies A-stability** when `1 - z A` is invertible on the closed left half-plane
(Hairer and Wanner, Theorem IV.12.11 and (12.16)). The invertibility hypothesis is required because
`IsAStable` includes nonsingularity of `1 - z A` on `{z | z.re ≤ 0}`. -/
theorem isAStable_of_isANStable (hT : T.IsANStable)
    (hdet : ∀ z : ℂ, z.re ≤ 0 → (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) : T.IsAStable :=
  isAStable_iff.mpr fun _ hz ↦ mem_stabilityRegion_of_isANStable hT hz (hdet _ hz)

/-- B-stability implies A-stability when `1 - z A` is invertible on the closed left half-plane. -/
theorem isAStable_of_isBStable (hT : T.IsBStable)
    (hdet : ∀ z : ℂ, z.re ≤ 0 → (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) : T.IsAStable :=
  isAStable_of_isANStable (isANStable_of_isBStable hT) hdet

/-- Algebraic stability implies A-stability when `1 - z A` is invertible on the closed left
half-plane. -/
theorem isAStable_of_isAlgebraicallyStable (hT : T.IsAlgebraicallyStable)
    (hdet : ∀ z : ℂ, z.re ≤ 0 → (1 - z • T.A.map ((↑) : ℝ → ℂ)).det ≠ 0) : T.IsAStable :=
  isAStable_of_isANStable (isANStable_of_isAlgebraicallyStable hT) hdet

/-! ### Equivalence for pairwise distinct nodes -/

/-- **Equivalence of algebraic stability, B-stability, and AN-stability** for tableaux with pairwise
distinct nodes (Burrage and Butcher, 1979; Hairer and Wanner, Corollary IV.12.14). -/
theorem isAlgebraicallyStable_tfae (hc : Function.Injective T.c) :
    [T.IsAlgebraicallyStable, T.IsBStable, T.IsANStable].TFAE := by
  tfae_have 1 → 2 := isBStable_of_isAlgebraicallyStable
  tfae_have 2 → 3 := isANStable_of_isBStable
  tfae_have 3 → 1 := isAlgebraicallyStable_of_isANStable hc
  tfae_finish

/-- For a tableau with pairwise distinct nodes, B-stability is equivalent to algebraic stability. -/
theorem isBStable_iff_isAlgebraicallyStable (hc : Function.Injective T.c) :
    T.IsBStable ↔ T.IsAlgebraicallyStable :=
  (isAlgebraicallyStable_tfae hc).out 2 1

/-- For a tableau with pairwise distinct nodes, B-stability is equivalent to AN-stability. -/
theorem isBStable_iff_isANStable (hc : Function.Injective T.c) :
    T.IsBStable ↔ T.IsANStable :=
  (isAlgebraicallyStable_tfae hc).out 2 3

/-- For a tableau with pairwise distinct nodes, B-stability is equivalent to BN-stability on `ℂ`. -/
theorem isBStable_iff_isBNStable (hc : Function.Injective T.c) :
    T.IsBStable ↔ T.IsBNStable :=
  ⟨IsBStable.isBNStable,
    fun h ↦ isBStable_of_isAlgebraicallyStable ((isBNStable_iff_isAlgebraicallyStable hc).mp h)⟩

end ButcherTableau

/-! ### The trapezoidal rule -/

open ButcherTableau

/-- For the trapezoidal tableau, `det (1 - A Z) = 1 - z 1 / 2`. -/
theorem det_one_sub_mul_diagonal_trapezoid (z : Fin 2 → ℂ) :
    (1 - trapezoid.A.map ((↑) : ℝ → ℂ) * diagonal z).det = 1 - z 1 / 2 := by
  simp [det_fin_two, div_eq_mul_inv, mul_comm]

/-- The AN-stability function of the trapezoidal rule is `(1 + z 0 / 2) / (1 - z 1 / 2)` for
`z 1 ≠ 2`. -/
theorem anStabilityFunction_trapezoid {z : Fin 2 → ℂ} (hz : z 1 ≠ 2) :
    trapezoid.anStabilityFunction z = (1 + z 0 / 2) / (1 - z 1 / 2) := by
  have hz' : 1 - z 1 / 2 ≠ 0 := fun h ↦ hz (by linear_combination -2 * h)
  have hdet : (1 - trapezoid.A.map ((↑) : ℝ → ℂ) * diagonal z).det ≠ 0 := by
    rwa [det_one_sub_mul_diagonal_trapezoid]
  let u : Fin 2 → ℂ := ![1, (1 + z 0 / 2) / (1 - z 1 / 2)]
  have hu : ∀ i, u i = 1 + ∑ j, (trapezoid.A i j : ℂ) * (z j * u j) := fun i ↦ by
    fin_cases i
    · simp [u, Fin.sum_univ_two]
    · simp only [u, Fin.mk_one, cons_val_one, cons_val_fin_one, trapezoid_A, of_apply, cons_val',
        Fin.sum_univ_two, cons_val_zero, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, mul_one]
      field_simp
      ring
  rw [anStabilityFunction_eq_of_forall_eq hdet hu]
  simp only [u, trapezoid_b, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one]
  field_simp
  ring

/-- **The trapezoidal rule is not AN-stable.** At `z = (-5, 0)`, the matrix `1 - A Z` has
determinant `1` and `K(-5, 0) = -3 / 2`, which has norm `3 / 2 > 1`. -/
theorem trapezoid_not_isANStable : ¬trapezoid.IsANStable := by
  intro hAN
  let z : Fin 2 → ℂ := ![-5, 0]
  have hdet : (1 - trapezoid.A.map ((↑) : ℝ → ℂ) * diagonal z).det ≠ 0 := by
    rw [det_one_sub_mul_diagonal_trapezoid]
    norm_num [z]
  have hK : trapezoid.anStabilityFunction z = -3 / 2 := by
    rw [anStabilityFunction_trapezoid (by norm_num [z])]
    norm_num [z]
  have hle := isANStable_iff.mp hAN z (fun i ↦ by fin_cases i <;> norm_num [z])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij) hdet
  rw [hK] at hle
  norm_num at hle

/-- **The trapezoidal rule is not B-stable.** -/
theorem trapezoid_not_isBStable : ¬trapezoid.IsBStable :=
  fun h ↦ trapezoid_not_isANStable (isANStable_of_isBStable h)

/-- A-stability does not imply AN-stability or B-stability: the trapezoidal rule is A-stable yet
neither AN-stable nor B-stable. -/
example : trapezoid.IsAStable ∧ ¬trapezoid.IsANStable ∧ ¬trapezoid.IsBStable :=
  ⟨trapezoid_isAStable, trapezoid_not_isANStable, trapezoid_not_isBStable⟩

end TauCeti
