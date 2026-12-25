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
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.ODE.LyapunovStability.IndirectMethod
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Equilibria judged by their linearization

* The upright equilibrium of the pendulum, the origin for `x₀′ = x₁`, `x₁′ = sin x₀`, is not
  Lyapunov stable: its linearization has the eigenvalue `1`
  (`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_invertedPendulum`).
* The matrix with rows `(1, -1)` and `(1, 1)` has the eigenvalues `1 ± i` and no real eigenvalue.
  The origin is not Lyapunov stable for the linear field, so the eigenvalues have to be taken in `ℂ`
  (`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_spiral`,
  `TauCeti.LyapunovStabilityExample.spectrum_real_spiral`).
* The scalar field `x - x ^ 3` has derivative `1 - 3 x ^ 2`. The origin is not Lyapunov stable, and
  `1` and `-1` are exponentially stable
  (`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_sub_cube`,
  `TauCeti.LyapunovStabilityExample.isExponentiallyStable_sub_cube`).

For an eigenvalue with real part `0` the linearization does not decide: `0` is asymptotically stable
for `-x ^ 3` (`TauCeti.LyapunovStabilityExample.isAsymptoticallyStable_neg_cube`) and not Lyapunov
stable for `x ^ 3` (`TauCeti.LyapunovStabilityExample.not_isLyapunovStable_cube`).
-/

public section

open Matrix

namespace TauCeti.LyapunovStabilityExample

/-- The upright equilibrium of the pendulum is not Lyapunov stable. -/
theorem not_isLyapunovStable_invertedPendulum :
    ¬IsLyapunovStable (fun x : Fin 2 → ℝ ↦ ![x 1, Real.sin (x 0)]) 0 := by
  have h (x : Fin 2 → ℝ) : HasFDerivAt (fun x : Fin 2 → ℝ ↦ ![x 1, Real.sin (x 0)])
      (!![0, 1; Real.cos (x 0), 0] : Matrix _ _ ℝ).mulVecLin.toContinuousLinearMap x := by
    refine hasFDerivAt_pi'.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [dotProduct, Fin.sum_univ_two])
    · exact (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).sin.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [dotProduct, Fin.sum_univ_two])
  refine not_isLyapunovStable_of_hasFDerivAt_of_re_pos (.of_forall fun x ↦ (h x).continuousAt)
    (h 0) ⟨1, mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨![1, 1], by simp, ?_⟩, by simp⟩
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The matrix with rows `(1, -1)` and `(1, 1)`, whose eigenvalues are `1 ± i`. -/
abbrev spiral : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]

/-- The origin is not Lyapunov stable for the linear field of the matrix `spiral`. -/
theorem not_isLyapunovStable_spiral : ¬IsLyapunovStable (fun x ↦ spiral *ᵥ x) 0 := by
  have h (x : Fin 2 → ℝ) : HasFDerivAt (fun x ↦ spiral *ᵥ x)
      spiral.mulVecLin.toContinuousLinearMap x := spiral.mulVecLin.toContinuousLinearMap.hasFDerivAt
  refine not_isLyapunovStable_of_hasFDerivAt_of_re_pos (.of_forall fun x ↦ (h x).continuousAt)
    (h 0) ⟨1 + Complex.I, mem_spectrum_iff_exists_mulVec_eq_smul.2
      ⟨![1, -Complex.I], by simp, ?_⟩, by simp⟩
  ext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, Fin.sum_univ_two, add_mul]

/-- The matrix `spiral` has no real eigenvalue. -/
theorem spectrum_real_spiral : spectrum ℝ spiral = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun μ hμ ↦ ?_
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_fin_two, Polynomial.IsRoot.def] at hμ
  simp [trace_fin_two, det_fin_two] at hμ
  nlinarith [sq_nonneg (μ - 1)]

/-- The derivative of the field `x - x ^ 3`, as a field on `Fin 1 → ℝ`. -/
private theorem hasFDerivAt_sub_cube (x : Fin 1 → ℝ) :
    HasFDerivAt (fun x : Fin 1 → ℝ ↦ x - x ^ 3)
      (!![1 - 3 * x 0 ^ 2] : Matrix _ _ ℝ).mulVecLin.toContinuousLinearMap x := by
  refine hasFDerivAt_pi'.2 fun i ↦ ?_
  have h := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x
  rw [Subsingleton.elim i 0]
  exact (h.fun_sub (h.pow 3)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [dotProduct]
    ring)

/-- The spectrum of a real matrix of size one, taken in `ℂ`. -/
private theorem spectrum_fin_one (a : ℝ) :
    spectrum ℂ ((!![a] : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ ℂ)) = {(a : ℂ)} := by
  ext μ
  rw [mem_spectrum_iff_isRoot_charpoly]
  simp [charpoly, charmatrix, sub_eq_zero]

/-- The origin is not Lyapunov stable for the field `x - x ^ 3`. -/
theorem not_isLyapunovStable_sub_cube :
    ¬IsLyapunovStable (fun x : Fin 1 → ℝ ↦ x - x ^ 3) 0 := by
  refine not_isLyapunovStable_of_hasFDerivAt_of_re_pos
    (.of_forall fun x ↦ (hasFDerivAt_sub_cube x).continuousAt) (hasFDerivAt_sub_cube 0) ?_
  rw [spectrum_fin_one]
  simp

/-- The equilibria `1` and `-1` of the field `x - x ^ 3` are exponentially stable. -/
theorem isExponentiallyStable_sub_cube {s : ℝ} (hs : s ^ 2 = 1) :
    IsExponentiallyStable (fun x : Fin 1 → ℝ ↦ x - x ^ 3) fun _ ↦ s := by
  refine isExponentiallyStable_of_re_neg (A := !![1 - 3 * s ^ 2]) (by fun_prop) ?_
    (fun v ↦ by rw [(hasFDerivAt_sub_cube _).fderiv]; rfl) ?_
  · ext
    simp [pow_succ' s 2, hs]
  · rw [spectrum_fin_one, hs]
    norm_num

end TauCeti.LyapunovStabilityExample
