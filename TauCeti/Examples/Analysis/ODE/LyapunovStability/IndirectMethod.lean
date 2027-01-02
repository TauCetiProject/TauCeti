/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.PositivelyStable
import TauCeti.Analysis.ODE.LyapunovStability.IndirectMethod
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Equilibria judged by their linearization

* The upright equilibrium of the pendulum, the origin for `x₀′ = x₁`, `x₁′ = sin x₀`, is not
  Lyapunov stable: its linearization has the eigenvalue `1`
  (`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_invertedPendulum`).
* The matrix with rows `(1, -1)` and `(1, 1)` has the eigenvalues `1 ± i` and no real eigenvalue
  (`TauCeti.LyapunovStabilityExample.spectrum_complex_spiral`,
  `TauCeti.LyapunovStabilityExample.spectrum_real_spiral`). The origin is not Lyapunov stable for
  the linear field, so the eigenvalues have to be taken in `ℂ`
  (`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_spiral`).
* The scalar field `x - x ^ 3` has derivative `1 - 3 x ^ 2`. The origin is not Lyapunov stable, and
  `1` and `-1` are exponentially stable
  (`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_sub_cube`,
  `TauCeti.LyapunovStabilityExample.isExponentiallyStable_sub_cube`).

If the largest real part of an eigenvalue is `0`, the linearization is inconclusive in general: the
derivative at `0` is `0` in both of the following cases. The point `0` is globally asymptotically
stable for `-x ^ 3` (`TauCeti.LyapunovStabilityExample.isGloballyAsymptoticallyStable_neg_cube`)
and not Lyapunov stable for `x ^ 3`
(`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_cube`).
-/

public section

open Matrix

namespace TauCeti.LyapunovStabilityExample

/-- The upright equilibrium of the pendulum is not Lyapunov stable. -/
theorem not_isLyapunovStable_invertedPendulum :
    ¬IsLyapunovStable (fun x : Fin 2 → ℝ ↦ ![x 1, Real.sin (x 0)]) 0 := by
  have h : HasFDerivAt (fun x : Fin 2 → ℝ ↦ ![x 1, Real.sin (x 0)])
      (!![0, 1; 1, 0] : Matrix _ _ ℝ).mulVecLin.toContinuousLinearMap 0 := by
    refine hasFDerivAt_pi'.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) 0).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [dotProduct, Fin.sum_univ_two])
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) 0).sin.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [dotProduct, Fin.sum_univ_two])
  refine not_isLyapunovStable_of_re_pos (fun v ↦ congrArg (· v) h.fderiv)
    ⟨1, mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨![1, 1], by simp, ?_⟩, by simp⟩
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The matrix with rows `(1, -1)` and `(1, 1)`. -/
abbrev spiral : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]

/-- The complex eigenvalues of the matrix `spiral` are `1 + i` and `1 - i`. -/
theorem spectrum_complex_spiral :
    spectrum ℂ (spiral.map (algebraMap ℝ ℂ)) = {1 + Complex.I, 1 - Complex.I} := by
  refine Matrix.spectrum_eq_pair_fin_two ?_ ?_
  · simp [trace_fin_two]
  · simp only [Complex.coe_algebraMap, det_map_ofReal, det_fin_two, Fin.isValue, of_apply,
      cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, mul_one, sub_neg_eq_add,
      Complex.ofReal_add, Complex.ofReal_one]
    linear_combination Complex.I_sq

/-- The matrix `spiral` has no real eigenvalue. -/
theorem spectrum_real_spiral : spectrum ℝ spiral = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun μ hμ ↦ ?_
  rw [Matrix.mem_spectrum_iff_fin_two] at hμ
  simp only [trace_fin_two, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, det_fin_two, mul_one, sub_neg_eq_add] at hμ
  nlinarith [sq_nonneg (μ - 1)]

/-- The origin is not Lyapunov stable for the linear field of the matrix `spiral`. -/
theorem not_isLyapunovStable_spiral : ¬IsLyapunovStable (fun x ↦ spiral *ᵥ x) 0 :=
  not_isLyapunovStable_of_re_pos
    (fun v ↦ congrArg (· v) spiral.mulVecLin.toContinuousLinearMap.fderiv)
    ⟨1 + Complex.I, spectrum_complex_spiral ▸ Set.mem_insert _ _, by simp⟩

/-- The derivative of the field `x - x ^ 3`, as a field on `Fin 1 → ℝ`. -/
private theorem hasFDerivAt_sub_cube (x : Fin 1 → ℝ) :
    HasFDerivAt (fun x : Fin 1 → ℝ ↦ x - x ^ 3)
      (!![1 - 3 * x 0 ^ 2] : Matrix _ _ ℝ).mulVecLin.toContinuousLinearMap x := by
  refine hasFDerivAt_pi'.2 fun i ↦ ?_
  have h := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x
  rw [Subsingleton.elim i 0]
  exact (h.fun_sub (h.pow 3)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp only [Fin.isValue, Nat.add_one_sub_one, nsmul_eq_mul, Nat.cast_ofNat, sub_apply,
      ContinuousLinearMap.proj_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', mulVecBilin_apply, cons_mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, cons_val_fin_one, Finset.sum_singleton, empty_mulVec]
    ring)

/-- The origin is not Lyapunov stable for the field `x - x ^ 3`. -/
theorem not_isLyapunovStable_sub_cube :
    ¬IsLyapunovStable (fun x : Fin 1 → ℝ ↦ x - x ^ 3) 0 := by
  refine not_isLyapunovStable_of_re_pos (fun v ↦ congrArg (· v) (hasFDerivAt_sub_cube 0).fderiv) ?_
  rw [← diagonal_vec1, spectrum_map_algebraMap_diagonal]
  simp

/-- The equilibria `1` and `-1` of the field `x - x ^ 3` are exponentially stable. -/
theorem isExponentiallyStable_sub_cube {s : ℝ} (hs : s ^ 2 = 1) :
    IsExponentiallyStable (fun x : Fin 1 → ℝ ↦ x - x ^ 3) fun _ ↦ s := by
  refine isExponentiallyStable_of_re_neg (A := !![1 - 3 * s ^ 2]) (by fun_prop) ?_
    (fun v ↦ congrArg (· v) (hasFDerivAt_sub_cube fun _ ↦ s).fderiv)
    (isHurwitz_iff.1 (isHurwitz_fin_one_iff.2 ?_))
  · ext
    simp [pow_succ' s 2, hs]
  · rw [hs]
    norm_num

end TauCeti.LyapunovStabilityExample
