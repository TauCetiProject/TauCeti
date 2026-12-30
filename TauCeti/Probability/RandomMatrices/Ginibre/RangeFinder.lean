/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.RangeFinder
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic

import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import TauCeti.Analysis.Matrix.MurrayVonNeumann
import TauCeti.Probability.Distributions.MatrixNormal.Frobenius
import TauCeti.Probability.HasLaw
import TauCeti.Probability.RandomMatrices.Ginibre.Invariant
import TauCeti.Probability.RandomMatrices.Ginibre.PseudoInverse
import TauCeti.Probability.RandomMatrices.Ginibre.Rank

/-!
# The expected Frobenius error of the Gaussian range finder

Let `A` be a real matrix with `n` columns and let `Ω` be an `n × l` matrix with independent
standard Gaussian entries. The randomized range finder projects `A` orthogonally onto the column
space of the sample `A * Ω`. For every `k` with `k + 2 ≤ l`,

`E ‖A - P A‖_F² ≤ (1 + k / (l - k - 1)) * ∑_{i ≥ k} σᵢ(A)²`,

where `P` is the projector onto the range of `A * Ω`. The sum is the smallest squared Frobenius
error of an approximation of `A` of rank at most `k`, so `l - k` additional samples cost at most the
factor `1 + k / (l - k - 1)`.

For the proof, let `B` be the truncated singular value expansion of `A` with `k` terms, and write
the projector onto the row space of `B` as `V * Vᵀ` with `Vᵀ * V = 1`. Almost surely `Vᵀ * Ω` has
full row rank, and then the deterministic bound for the range finder gives
`‖A - P A‖_F² ≤ ‖A - B‖_F² + ‖(A - B) * Ω * (Vᵀ * Ω)†‖_F²`. The Gaussian matrices `(A - B) * Ω` and
`Vᵀ * Ω` are independent because `(A - B) * V = 0`, and `E ‖(Vᵀ * Ω)†‖_F² = r / (l - r - 1)` for
`r = rank B ≤ k`.

## Main results

* `Matrix.integrable_frobenius_norm_sub_rangeProj_mul_sq_ginibreReal`: the squared
  Frobenius error of the Gaussian range finder is integrable.
* `Matrix.integral_frobenius_norm_sub_rangeProj_mul_sq_ginibreReal_le`: the bound by
  the squared tail of the singular values of `A`.

## References

* N. Halko, P. G. Martinsson, J. A. Tropp, *Finding structure with randomness: probabilistic
  algorithms for constructing approximate matrix decompositions*, SIAM Rev. 53 (2011), 217–288,
  Theorem 10.5.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius

namespace TauCeti.Probability

variable {m : Type*} {n l : ℕ}

/-- The squared Frobenius error of the Gaussian range finder is integrable. -/
theorem _root_.Matrix.integrable_frobenius_norm_sub_rangeProj_mul_sq_ginibreReal
    [Fintype m] [DecidableEq m] (A : Matrix m (Fin n) ℝ) :
    Integrable (fun Ω ↦ ‖A - Matrix.rangeProj (A * Ω) * A‖ ^ 2) (ginibreReal n l) := by
  have hmul : Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ A * Ω :=
    (by fun_prop : Continuous fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ A * Ω).measurable
  have herr : Continuous fun P : Matrix m m ℝ ↦ ‖A - P * A‖ ^ 2 := by fun_prop
  refine (integrable_const (‖A‖ ^ 2)).mono'
    (herr.measurable.comp (Matrix.measurable_rangeProj.comp hmul)).aestronglyMeasurable
    (.of_forall fun Ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  simpa using Matrix.frobenius_norm_sub_rangeProj_mul_le A (A * Ω) 0

section Orthogonal

variable {r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ} {D : Matrix m (Fin n) ℝ}

private theorem indepFun_mul_moorePenroseInverse_transpose_mul [Finite m] (hD : D * V = 0) :
    IndepFun (fun Ω ↦ D * Ω) (fun Ω ↦ (Vᵀ * Ω).moorePenroseInverse) (ginibreReal n l) := by
  have h := indepFun_mul_mul_ginibreReal_of_mul_transpose_eq_zero
    (l := l) (D := D) (C := Vᵀ) (by simpa using hD)
  exact h.comp measurable_id Matrix.measurable_moorePenroseInverse

/-- The sampling error: for `r + 2 ≤ l`, `D * V = 0` and `V` with `r` orthonormal columns,
`E ‖D Ω (Vᵀ Ω)†‖_F² = ‖D‖_F² r / (l - r - 1)`. -/
private theorem integrable_and_integral_mul_moorePenroseInverse [Fintype m]
    (hV : Vᵀ * V = 1) (hD : D * V = 0) (hrl : r + 2 ≤ l) :
    Integrable (fun Ω ↦ ‖D * Ω * (Vᵀ * Ω).moorePenroseInverse‖ ^ 2) (ginibreReal n l) ∧
      ∫ Ω, ‖D * Ω * (Vᵀ * Ω).moorePenroseInverse‖ ^ 2 ∂ginibreReal n l =
        ‖D‖ ^ 2 * (r / (l - r - 1)) := by
  classical
  have hlaw := hasLaw_transpose_mul_ginibreReal (l := l) hV
  have hind := indepFun_mul_moorePenroseInverse_transpose_mul (l := l) hD
  have hS : (D * Dᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose D
  have htrace : (D * Dᵀ).trace = ‖D‖ ^ 2 := by
    rw [Matrix.trace_mul_comm]
    simpa using Matrix.re_trace_conjTranspose_mul_self D
  have hpinv := integrable_frobenius_norm_moorePenroseInverse_sq_ginibreReal hrl
  have hmeas : AEMeasurable (fun Ω ↦ (Vᵀ * Ω).moorePenroseInverse) (ginibreReal n l) :=
    Matrix.measurable_moorePenroseInverse.comp_aemeasurable hlaw.aemeasurable
  have hint := hlaw.integrable_comp hpinv
  refine ⟨hind.integrable_frobenius_norm_mul_sq_matrixNormal D.hasLaw_mul_ginibreReal hmeas
    hint, ?_⟩
  rw [hind.integral_frobenius_norm_mul_sq_matrixNormal hS D.hasLaw_mul_ginibreReal hmeas,
    htrace, ← integral_frobenius_norm_moorePenroseInverse_sq_ginibreReal hrl]
  congr 1
  exact hlaw.integral_comp (f := fun X ↦ ‖X.moorePenroseInverse‖ ^ 2)
    (hlaw.map_eq ▸ hpinv.aestronglyMeasurable)

/-- The deterministic range-finder bound for `B = B * V * Vᵀ`, with `r ≤ l`,
`(A - B) * Bᵀ = 0` and `V` having orthonormal columns,
holds almost surely with the right factor `(Vᵀ * Ω)† * Vᵀ`. -/
private theorem ae_frobenius_norm_sub_rangeProj_mul_sq_le [Fintype m] [DecidableEq m]
    {A B : Matrix m (Fin n) ℝ} (hrl : r ≤ l) (hB : (A - B) * Bᵀ = 0) (hV : Vᵀ * V = 1)
    (hBV : B * V * Vᵀ = B) :
    ∀ᵐ Ω ∂ginibreReal n l, ‖A - Matrix.rangeProj (A * Ω) * A‖ ^ 2 ≤
      ‖A - B‖ ^ 2 + ‖(A - B) * Ω * (Vᵀ * Ω).moorePenroseInverse‖ ^ 2 := by
  have hrank : ∀ᵐ Ω ∂ginibreReal n l, (Vᵀ * Ω * (Vᵀ * Ω)ᵀ).PosDef :=
    (hasLaw_transpose_mul_ginibreReal hV).ae (ae_posDef_mul_transpose_self_ginibreReal hrl)
  filter_upwards [hrank] with Ω hΩ
  have hinv : Vᵀ * Ω * (Vᵀ * Ω).moorePenroseInverse = 1 :=
    Matrix.mul_moorePenroseInverse_eq_one (by simpa using hΩ.isUnit)
  have hR : B * Ω * ((Vᵀ * Ω).moorePenroseInverse * Vᵀ) = B := by
    calc B * Ω * ((Vᵀ * Ω).moorePenroseInverse * Vᵀ)
        = B * V * Vᵀ * Ω * ((Vᵀ * Ω).moorePenroseInverse * Vᵀ) := by rw [hBV]
      _ = B * V * (Vᵀ * Ω * (Vᵀ * Ω).moorePenroseInverse) * Vᵀ := by
        simp only [Matrix.mul_assoc]
      _ = B := by rw [hinv, Matrix.mul_one, hBV]
  refine (Matrix.rangeFinder_error_le_frobenius_of_mul_conjTranspose_eq_zero Ω _
    (by simpa using hB) hR).trans_eq ?_
  rw [← Matrix.mul_assoc, Matrix.frobenius_norm_mul_of_mul_conjTranspose_self_eq_one
    (by simpa using hV)]

end Orthogonal

/-- **The expected Frobenius error of the Gaussian range finder** (Halko, Martinsson and Tropp). Let
`Ω` have `l ≥ k + 2` columns and independent standard Gaussian entries. Then the projector `P` onto
the range of `A * Ω` satisfies `E ‖A - P A‖_F² ≤ (1 + k / (l - k - 1)) * ∑_{i ≥ k} σᵢ(A)²`. -/
theorem _root_.Matrix.integral_frobenius_norm_sub_rangeProj_mul_sq_ginibreReal_le [Fintype m]
    [DecidableEq m] (A : Matrix m (Fin n) ℝ) {k : ℕ} (hkl : k + 2 ≤ l) :
    ∫ Ω, ‖A - Matrix.rangeProj (A * Ω) * A‖ ^ 2 ∂ginibreReal n l ≤
      (1 + k / ((l : ℝ) - k - 1)) * Matrix.tailSq A k := by
  rw [← Matrix.frobenius_norm_sub_truncSVD_sq]
  let B := Matrix.truncSVD A k
  have hB : (A - B) * Bᵀ = 0 := by
    simpa [B] using Matrix.sub_truncSVD_mul_conjTranspose_truncSVD A k
  have hBk : B.rank ≤ k := Matrix.rank_truncSVD_le A k
  -- `V` has orthonormal columns spanning the row space of `B`.
  obtain ⟨-, -, V, hV, hVP⟩ := ((Matrix.isStarProjection_rangeProj Bᴴ)
    |>.isMurrayVonNeumannEquivalent_one (r := B.rank) (by simp)).symm
  have hBV : B * V * Vᴴ = B := by rw [Matrix.mul_assoc, hVP, Matrix.mul_rangeProj_conjTranspose]
  have hDV : (A - B) * V = 0 := by
    rw [← Matrix.mul_self_mul_conjTranspose_eq_zero V (A - B), hVP,
      Matrix.mul_rangeProj_eq_zero_iff]
    simpa using hB
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hV hBV
  obtain ⟨hint, hval⟩ := integrable_and_integral_mul_moorePenroseInverse (l := l) hV hDV
    (by omega)
  have hle := ae_frobenius_norm_sub_rangeProj_mul_sq_le (l := l) (by omega) hB hV hBV
  have hl : (k : ℝ) + 2 ≤ l := mod_cast hkl
  have hr : (B.rank : ℝ) ≤ k := mod_cast hBk
  calc ∫ Ω, ‖A - Matrix.rangeProj (A * Ω) * A‖ ^ 2 ∂ginibreReal n l
      ≤ ∫ Ω, (‖A - B‖ ^ 2 + ‖(A - B) * Ω * (Vᵀ * Ω).moorePenroseInverse‖ ^ 2) ∂ginibreReal n l :=
        integral_mono_ae (Matrix.integrable_frobenius_norm_sub_rangeProj_mul_sq_ginibreReal A)
          ((integrable_const _).add hint) hle
    _ = ‖A - B‖ ^ 2 + ‖A - B‖ ^ 2 * (B.rank / (l - B.rank - 1)) := by
        rw [integral_add (integrable_const _) hint, hval]
        simp
    _ ≤ ‖A - B‖ ^ 2 + ‖A - B‖ ^ 2 * (k / (l - k - 1)) := by
        gcongr
        linarith
    _ = _ := by ring

end TauCeti.Probability
