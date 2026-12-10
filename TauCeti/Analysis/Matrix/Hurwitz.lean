/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Analysis.Matrix.PositivelyStable
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Exponential.Spectrum
import TauCeti.Analysis.Normed.Algebra.Exponential.Spectrum

/-!
# Hurwitz and Schur stable real matrices

A real square matrix `A` is *Hurwitz* when every complex eigenvalue of `A`, that is every element
of the spectrum of `A` viewed as a complex matrix, has negative real part, and *Schur stable* when
every complex eigenvalue lies in the open unit disc. These are the stability notions of the
continuous-time linear system `x' = A x` and of the discrete-time system `x (k + 1) = A x k`.

The eigenvalues are taken in `ℂ` on purpose. The rotation generator `!![0, 1; -1, 0]` has no real
eigenvalue, but its complex eigenvalues `± i` lie on the imaginary axis; it is not Hurwitz, and
`exp (t • A)` is a rotation, which does not tend to `0`.

The main result is that `A` is Hurwitz if and only if `exp (t • A) → 0` as `t → ∞`
(`Matrix.isHurwitz_iff_tendsto_exp`). One direction is the exponential decay of the entries of
`exp (t • A)` for a Hurwitz matrix (`Matrix.IsHurwitz.exists_abs_exp_smul_apply_le`), the
complex-matrix case of the exponential decay of a stable element of a complex Banach algebra,
`TauCeti.exists_norm_exp_smul_le_of_re_neg`. Conversely, an eigenvalue `μ` of `A` gives the
eigenvalue `exp (t μ)` of `exp (t • A)` (`Matrix.spectrum_exp`), and the eigenvalues of a matrix
are bounded by its norm, so `‖exp (t μ)‖ = exp (t re μ)` tends to `0` with `exp (t • A)`.

The same spectral mapping shows that `A` is Hurwitz exactly when `exp A` is Schur stable
(`Matrix.isHurwitz_iff_isSchurStable_exp`).

## Main definitions

* `Matrix.IsHurwitz`: every complex eigenvalue has negative real part.
* `Matrix.IsSchurStable`: every complex eigenvalue has norm less than one.

## Main results

* `Matrix.isHurwitz_neg_iff`: `-A` is Hurwitz exactly when `A` is positively stable.
* `Matrix.IsHurwitz.exists_abs_exp_smul_apply_le`: the entries of `exp (t • A)` for a Hurwitz
  matrix `A` decay exponentially.
* `Matrix.isHurwitz_iff_tendsto_exp`: `A` is Hurwitz if and only if `exp (t • A) → 0`.
* `Matrix.isHurwitz_iff_isSchurStable_exp`: `A` is Hurwitz if and only if `exp A` is Schur stable.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, second
  edition, Springer, 1998: Proposition C.5.1, p. 491, and Definition C.5.2, p. 492.
* K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*,
  second edition, 2020: Theorem 5.1, p. 5-13.
-/

public section

open Filter NormedSpace Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- A real square matrix is *Hurwitz* when every complex eigenvalue, that is every element of the
spectrum of `A` viewed as a complex matrix, has negative real part. -/
def IsHurwitz (A : Matrix n n ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < 0

/-- Unfolds `Matrix.IsHurwitz`. -/
theorem isHurwitz_iff : A.IsHurwitz ↔ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < 0 :=
  Iff.rfl

/-- Every complex eigenvalue of a Hurwitz matrix has negative real part. -/
theorem IsHurwitz.re_neg (hA : A.IsHurwitz) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : μ.re < 0 :=
  isHurwitz_iff.1 hA μ hμ

/-- A real square matrix is *Schur stable* when every complex eigenvalue, that is every element
of the spectrum of `A` viewed as a complex matrix, lies in the open unit disc. -/
def IsSchurStable (A : Matrix n n ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ < 1

/-- Unfolds `Matrix.IsSchurStable`. -/
theorem isSchurStable_iff :
    A.IsSchurStable ↔ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ < 1 :=
  Iff.rfl

/-- Every complex eigenvalue of a Schur stable matrix has norm less than one. -/
theorem IsSchurStable.norm_lt_one (hA : A.IsSchurStable) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : ‖μ‖ < 1 :=
  isSchurStable_iff.1 hA μ hμ

/-- With no states every matrix is Hurwitz: its complex spectrum is empty. -/
theorem IsHurwitz.of_isEmpty [IsEmpty n] (A : Matrix n n ℝ) : A.IsHurwitz := by
  simp [isHurwitz_iff, spectrum.of_subsingleton]

/-- With no states every matrix is Schur stable: its complex spectrum is empty. -/
theorem IsSchurStable.of_isEmpty [IsEmpty n] (A : Matrix n n ℝ) : A.IsSchurStable := by
  simp [isSchurStable_iff, spectrum.of_subsingleton]

/-- `-A` is Hurwitz exactly when `A` is positively stable. -/
theorem isHurwitz_neg_iff : (-A).IsHurwitz ↔ A.IsPositivelyStable := by
  have hmap : (-A).map (algebraMap ℝ ℂ) = -A.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [isHurwitz_iff, isPositivelyStable_iff, hmap, ← spectrum.neg_eq]
  refine ⟨fun h μ hμ ↦ ?_, fun h μ hμ ↦ ?_⟩
  · simpa using h (-μ) (Set.neg_mem_neg.2 hμ)
  · simpa using h (-μ) (Set.mem_neg.1 hμ)

/-- **Exponential decay for a Hurwitz matrix.** The entries of `exp (t • A)` for a Hurwitz
matrix `A` satisfy `|exp (t • A) i j| ≤ K * exp (-α t)` for all `t ≥ 0`, with constants
`K, α > 0`. -/
theorem IsHurwitz.exists_abs_exp_smul_apply_le (hA : A.IsHurwitz) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i j, |exp (t • A) i j| ≤ K * Real.exp (-α * t) := by
  -- Any algebra norm on the complex matrices will do; the `ℓ∞` operator norm bounds the entries.
  let := Matrix.linftyOpNormedRing (n := n) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := n) (α := ℂ)
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ _
  obtain ⟨K, α, hK, hα, h⟩ :=
    TauCeti.exists_norm_exp_smul_le_of_re_neg (A.map (algebraMap ℝ ℂ)) (isHurwitz_iff.1 hA)
  refine ⟨K, α, hK, hα, fun t ht i j ↦ ?_⟩
  calc |exp (t • A) i j| = ‖exp ((t : ℂ) • A.map (algebraMap ℝ ℂ)) i j‖ := by
        rw [Complex.coe_algebraMap, ← map_smul' _ _ _ Complex.ofReal_mul, exp_map_ofReal,
          map_apply, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖exp ((t : ℂ) • A.map (algebraMap ℝ ℂ))‖ := norm_apply_le_linfty_opNorm _ _ _
    _ ≤ K * Real.exp (-α * t) := h t ht

/-- The exponential `exp (t • A)` of a Hurwitz matrix `A` tends to `0` as `t → ∞`. -/
theorem IsHurwitz.tendsto_exp (hA : A.IsHurwitz) :
    Tendsto (fun t : ℝ ↦ exp (t • A)) atTop (𝓝 0) := by
  obtain ⟨K, α, -, hα, h⟩ := hA.exists_abs_exp_smul_apply_le
  have hlim : Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα))).const_mul K
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs]
  exact h t ht i j

/-- **Hurwitz matrices and the matrix exponential.** A real square matrix `A` is Hurwitz if and
only if `exp (t • A)` tends to `0` as `t → ∞`. -/
theorem isHurwitz_iff_tendsto_exp :
    A.IsHurwitz ↔ Tendsto (fun t : ℝ ↦ exp (t • A)) atTop (𝓝 0) := by
  refine ⟨IsHurwitz.tendsto_exp, fun h ↦ isHurwitz_iff.2 fun μ hμ ↦ ?_⟩
  -- Any algebra norm on the complex matrices will do; the `ℓ∞` operator norm bounds the entries.
  let := Matrix.linftyOpNormedRing (n := n) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := n) (α := ℂ)
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ _
  -- Viewed as complex matrices, `exp (t • A)` still tends to `0`.
  have hC : Tendsto (fun t : ℝ ↦ exp ((t : ℂ) • A.map (algebraMap ℝ ℂ))) atTop (𝓝 0) := by
    simp_rw [Complex.coe_algebraMap, ← map_smul' _ _ _ Complex.ofReal_mul, exp_map_ofReal]
    simpa [Function.comp_def] using
      ((continuous_id.matrix_map Complex.continuous_ofReal).tendsto 0).comp h
  -- So its norm is below `1` at some time `t ≥ 1`.
  obtain ⟨t, hnorm, ht⟩ := ((NormedAddGroup.tendsto_nhds_zero.1 hC 1 one_pos).and
    (eventually_ge_atTop 1)).exists
  -- `exp (t μ)` is an eigenvalue of `exp (t • A)`, so its norm `exp (t re μ)` is below `1`.
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hmem : Complex.exp ((t : ℂ) * μ) ∈ spectrum ℂ (exp ((t : ℂ) • A.map (algebraMap ℝ ℂ))) := by
    rw [spectrum_exp]
    refine ⟨(t : ℂ) * μ, ?_, by rw [Complex.exp_eq_exp_ℂ]⟩
    have := (spectrum.smul_mem_smul_iff (r := Units.mk0 (t : ℂ) ht0)).2 hμ
    simpa [Units.smul_def] using this
  have hlt := (spectrum.norm_le_norm_of_mem hmem).trans_lt hnorm
  rw [Complex.norm_exp, Complex.re_ofReal_mul, Real.exp_lt_one_iff] at hlt
  exact neg_of_mul_neg_right hlt (by positivity)

/-- **Hurwitz and Schur stability.** A real square matrix `A` is Hurwitz if and only if its
exponential `exp A` is Schur stable. -/
theorem isHurwitz_iff_isSchurStable_exp : A.IsHurwitz ↔ (exp A).IsSchurStable := by
  have hexp : (exp A).map (algebraMap ℝ ℂ) = exp (A.map (algebraMap ℝ ℂ)) := by
    rw [Complex.coe_algebraMap, exp_map_ofReal]
  simp only [isHurwitz_iff, isSchurStable_iff, hexp, spectrum_exp, Set.forall_mem_image,
    ← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Real.exp_lt_one_iff]

end Matrix
