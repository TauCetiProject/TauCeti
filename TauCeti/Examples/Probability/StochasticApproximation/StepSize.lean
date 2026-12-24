/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticApproximation.StepSize
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Examples of positive stability and admissible step sizes

Concrete matrices that show what the constant-step condition of `Matrix.IsAdmissibleStepSize`
asks for and why positive stability is defined through the complex spectrum.

* *The scalar case.* The `1 × 1` matrix `[a]` is positively stable exactly when `a > 0`, and the
  constant step `η` is admissible for it exactly when `η > 0` and `0 < η a < 2`
  (`TauCeti.StochasticApproximation.isAdmissibleStepSize_const_fin_one_iff`).
* *A rotation-dominated matrix.* `!![1, 4; -4, 1]` has complex eigenvalues `1 ± 4 i`, so it is
  positively stable and its negative is Hurwitz. A constant step `η` is admissible for it exactly
  when `0 < η < 2 / 17`, far below `2 / Re μ = 2`: the step `1 / 10` is admissible, the step
  `3 / 25` is not, since `|1 - (3 / 25) (1 + 4 i)| ^ 2 = 1.0048`. The decreasing schedule
  `(t + 1) ^ (-3 / 10)` is admissible although its first steps are not admissible constants.
* *The rotation generator.* `!![0, 1; -1, 0]` has complex eigenvalues `± i` and no real
  eigenvalue at all, so a definition through real eigenvalues would call it stable. It is not
  positively stable, and no constant step is admissible for it.
* *Spread real eigenvalues.* For `diag(1, 10)` a constant step `η` is admissible exactly when
  `0 < η < 1 / 5`. The step `η = 1` satisfies the weaker condition `η < 2 / min Re μ = 2` of
  Cutler, Díaz and Drusvyatskiy, display (41), yet is not admissible: `1 - 10 η = -9`.
* *A saddle.* `diag(1, -1)` is neither positively stable nor Hurwitz.

## References

* J. Cutler, M. Díaz and D. Drusvyatskiy, *Stochastic approximation with decision-dependent
  distributions: asymptotic normality and optimality*, arXiv:2207.04173, Appendix B, displays
  (41) and (42).
-/

public section

open Matrix Complex

namespace TauCeti.StochasticApproximation

/-! ## The scalar recursion -/

/-- The complex spectrum of the real `1 × 1` matrix `[a]` is `{a}`. -/
private theorem spectrum_map_fin_one (a : ℝ) :
    spectrum ℂ ((!![a] : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ)) = {(a : ℂ)} := by
  have h : (!![a] : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ) =
      diagonal (fun _ : Fin 1 ↦ (a : ℂ)) := by
    rw [diagonal_fin_one]
    simp [← Matrix.ext_iff]
  rw [h, spectrum_diagonal, Set.range_const]

/-- The `1 × 1` matrix `[a]` is positively stable exactly when `a > 0`. -/
theorem isPositivelyStable_fin_one_iff {a : ℝ} :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ).IsPositivelyStable ↔ 0 < a := by
  rw [isPositivelyStable_iff, spectrum_map_fin_one]
  simp

/-- A constant step `η` is admissible for the `1 × 1` matrix `[a]` exactly when `η > 0` and
`0 < η a < 2`, that is, when `η > 0` and `|1 - η a| < 1`. -/
theorem isAdmissibleStepSize_const_fin_one_iff {a η : ℝ} :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ).IsAdmissibleStepSize (fun _ ↦ η) ↔
      0 < η ∧ 0 < a ∧ η * a < 2 := by
  rw [isAdmissibleStepSize_const_iff, spectrum_map_fin_one]
  simp only [Set.mem_singleton_iff, forall_eq]
  refine and_congr_right fun hη ↦ ?_
  rw [norm_one_sub_ofReal_mul_lt_one_iff hη, norm_real, Real.norm_eq_abs, sq_abs, ofReal_re]
  constructor
  · intro h
    have ha : 0 < a := by nlinarith [sq_nonneg a]
    exact ⟨ha, by nlinarith⟩
  · rintro ⟨ha, h⟩
    nlinarith

/-! ## A rotation-dominated matrix -/

/-- The rotation-dominated matrix `!![1, 4; -4, 1]`: a rotation generator scaled by `4` plus the
identity. -/
abbrev rotationDominated : Matrix (Fin 2) (Fin 2) ℝ := !![1, 4; -4, 1]

/-- The complex eigenvalues of `!![1, 4; -4, 1]` are `1 ± 4 i`. -/
theorem spectrum_rotationDominated :
    spectrum ℂ (rotationDominated.map (algebraMap ℝ ℂ)) = {1 + 4 * I, 1 - 4 * I} := by
  refine spectrum_eq_pair_fin_two ?_ ?_
  · simp [trace_fin_two]
  · simp [det_fin_two]
    ring_nf
    rw [I_sq]
    norm_num

/-- `!![1, 4; -4, 1]` is positively stable. -/
theorem isPositivelyStable_rotationDominated : rotationDominated.IsPositivelyStable := by
  rw [isPositivelyStable_iff, spectrum_rotationDominated]
  simp

/-- The negative of `!![1, 4; -4, 1]` is Hurwitz. -/
theorem isHurwitz_neg_rotationDominated : (-rotationDominated).IsHurwitz :=
  isHurwitz_neg_iff.mpr isPositivelyStable_rotationDominated

/-- A constant step `η` is admissible for `!![1, 4; -4, 1]` exactly when `0 < η < 2 / 17`: the
condition `η ‖μ‖ ^ 2 < 2 Re μ` reads `17 η < 2` at `μ = 1 ± 4 i`. -/
theorem isAdmissibleStepSize_const_rotationDominated_iff {η : ℝ} :
    rotationDominated.IsAdmissibleStepSize (fun _ ↦ η) ↔ 0 < η ∧ η < 2 / 17 := by
  rw [isAdmissibleStepSize_const_iff, spectrum_rotationDominated]
  refine and_congr_right fun hη ↦ ?_
  rw [lt_div_iff₀ (by norm_num)]
  simp [norm_one_sub_ofReal_mul_lt_one_iff hη, Complex.sq_norm, normSq_apply]
  norm_num

/-- The constant step `1 / 10` is admissible for `!![1, 4; -4, 1]`. -/
theorem isAdmissibleStepSize_rotationDominated_one_div_ten :
    rotationDominated.IsAdmissibleStepSize (fun _ ↦ 1 / 10) :=
  isAdmissibleStepSize_const_rotationDominated_iff.mpr (by norm_num)

/-- The constant step `3 / 25` is not admissible for `!![1, 4; -4, 1]`, although it is far below
`2 / Re μ = 2`. -/
theorem not_isAdmissibleStepSize_rotationDominated_three_div_twentyFive :
    ¬ rotationDominated.IsAdmissibleStepSize (fun _ ↦ 3 / 25) := by
  rw [isAdmissibleStepSize_const_rotationDominated_iff]
  norm_num

/-- The decreasing schedule `(t + 1) ^ (-3 / 10)` is admissible for `!![1, 4; -4, 1]`, although
its steps above `2 / 17`, starting with the first step `1`, are not admissible constants. -/
theorem isAdmissibleStepSize_rotationDominated_rpow :
    rotationDominated.IsAdmissibleStepSize (fun t : ℕ ↦ ((t : ℝ) + 1) ^ (-(3 / 10 : ℝ))) := by
  simpa using (isAdmissibleStepSize_mul_rpow_iff (A := rotationDominated) one_pos
    (α := 3 / 10) (by norm_num)).mpr (by norm_num)

/-! ## The rotation generator -/

/-- The rotation generator `!![0, 1; -1, 0]`, the infinitesimal generator of the plane
rotations. -/
abbrev rotationGenerator : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- The complex eigenvalues of the rotation generator are `± i`. -/
theorem spectrum_rotationGenerator :
    spectrum ℂ (rotationGenerator.map (algebraMap ℝ ℂ)) = {I, -I} := by
  refine spectrum_eq_pair_fin_two ?_ ?_
  · simp [trace_fin_two]
  · simp [det_fin_two]

/-- The rotation generator has no real eigenvalue. -/
theorem spectrum_real_rotationGenerator : spectrum ℝ rotationGenerator = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
  rw [mem_spectrum_iff_fin_two] at hz
  simp [trace_fin_two, det_fin_two] at hz
  nlinarith [sq_nonneg z]

/-- The rotation generator is not positively stable. -/
theorem not_isPositivelyStable_rotationGenerator : ¬ rotationGenerator.IsPositivelyStable := by
  rw [isPositivelyStable_iff, spectrum_rotationGenerator]
  simp

/-- No constant step is admissible for the rotation generator: `|1 ∓ η i| > 1` for every
`η > 0`. -/
theorem not_isAdmissibleStepSize_rotationGenerator_const (η : ℝ) :
    ¬ rotationGenerator.IsAdmissibleStepSize (fun _ ↦ η) := fun h ↦
  not_isPositivelyStable_rotationGenerator h.isPositivelyStable_of_const

/-! ## Diagonal matrices -/

/-- The complex spectrum of a real `2 × 2` diagonal matrix consists of its diagonal entries. -/
private theorem spectrum_map_diagonal_fin_two (d : Fin 2 → ℝ) :
    spectrum ℂ ((diagonal d).map (algebraMap ℝ ℂ)) = {(d 0 : ℂ), (d 1 : ℂ)} :=
  spectrum_eq_pair_fin_two (by simp) (by simp)

/-- A constant step `η` is admissible for `diag(1, 10)` exactly when `0 < η < 1 / 5`. -/
theorem isAdmissibleStepSize_const_diagonal_one_ten_iff {η : ℝ} :
    (diagonal ![1, 10] : Matrix (Fin 2) (Fin 2) ℝ).IsAdmissibleStepSize (fun _ ↦ η) ↔
      0 < η ∧ η < 1 / 5 := by
  rw [isAdmissibleStepSize_const_iff, spectrum_map_diagonal_fin_two]
  refine and_congr_right fun hη ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h10 := h 10 (by simp)
    rw [norm_one_sub_ofReal_mul_lt_one_iff hη] at h10
    norm_num at h10
    linarith
  · rintro μ (rfl | rfl) <;> rw [norm_one_sub_ofReal_mul_lt_one_iff hη] <;> norm_num <;> linarith

/-- The constant step `1` is not admissible for `diag(1, 10)`, although `1 < 2 / min Re μ = 2`:
the step matrix `1 - diag(1, 10)` has the eigenvalue `-9`. -/
theorem not_isAdmissibleStepSize_diagonal_one_ten_one :
    ¬ (diagonal ![1, 10] : Matrix (Fin 2) (Fin 2) ℝ).IsAdmissibleStepSize (fun _ ↦ 1) := by
  rw [isAdmissibleStepSize_const_diagonal_one_ten_iff]
  norm_num

/-- The saddle `diag(1, -1)` is neither positively stable nor Hurwitz. -/
theorem not_isPositivelyStable_and_not_isHurwitz_diagonal_one_neg_one :
    ¬ (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsPositivelyStable ∧
      ¬ (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  rw [isPositivelyStable_iff, isHurwitz_iff, spectrum_map_diagonal_fin_two]
  simp

end TauCeti.StochasticApproximation
