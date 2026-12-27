/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.CircularUnitary.OrbitalIntegral.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.SpecialFunctions.Gaussian.HolomorphicReproducing
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Reproducing

/-!
# The unitary orbital integral as a reproducing kernel

Let `S` be an entire function on `n × n` complex matrices that is invariant under unitary
conjugation, and let `Z` be a complex Ginibre matrix, with independent standard complex Gaussian
entries. If `S(√2 Z)` is integrable, then

`E[S(Z) I(Zᴴ, B)] = S(B)`

for every `B`, where `I(A, B) = ∫ exp (tr (A U B U⋆)) dU` is the unitary orbital integral
(`Matrix.unitaryOrbitalIntegral`). So `I` is the reproducing kernel of the class functions in the
Bargmann–Fock space of the matrix entries.

The Bargmann–Fock reproducing formula gives `E[S(Z) exp (tr (Zᴴ B'))] = S(B')` for every matrix
`B'`. Taking `B' = U B U⋆`, where `S(B') = S(B)`, and averaging over the unitary matrix `U` gives
the result. The integrals may be exchanged because
`|exp (tr (Zᴴ U B U⋆))| ≤ exp (‖Z‖² / 2) exp (‖U B U⋆‖² / 2)` for the Frobenius norm.

## Main results

* `TauCeti.Probability.integral_mul_unitaryOrbitalIntegral_ginibreComplex`: the reproducing formula
  for entire class functions.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), 187–214.
-/

public section

open Complex Matrix MeasureTheory TauCeti
open scoped ComplexConjugate

namespace TauCeti.Probability

variable {n : ℕ}

/-- The trace pairing `tr (Wᴴ B)` in coordinates, for the matrix `W` with entries `w`. -/
private theorem trace_conjTranspose_of_mul (w : Fin n × Fin n → ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    ((of fun i j ↦ w (i, j) : Matrix (Fin n) (Fin n) ℂ)ᴴ * B).trace =
      ∑ p, conj (w p) * B p.1 p.2 := by
  simp only [trace_conjTranspose_mul_eq_sum, of_apply, starRingEnd_apply, Fintype.sum_prod_type]

open scoped Matrix.Norms.Frobenius in
/-- On the unitary orbit of `B` the reproducing kernel is at most a multiple of `exp (|w|² / 2)`,
uniformly over the orbit. -/
private theorem exists_norm_exp_trace_le (B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ K : ℝ, ∀ (w : Fin n × Fin n → ℂ) (U : unitaryGroup (Fin n) ℂ),
      ‖exp ((of fun i j ↦ w (i, j) : Matrix (Fin n) (Fin n) ℂ)ᴴ * U.val * B * star U.val).trace‖ ≤
        K * Real.exp ((∑ p, ‖w p‖ ^ 2) / 2) := by
  refine ⟨Real.exp (‖B‖ ^ 2 / 2), fun w U ↦ ?_⟩
  have h := norm_cexp_sum_conj_mul_mul_cexp_neg_sum_le w fun p ↦ (U.val * B * star U.val) p.1 p.2
  have hw : ‖exp (-∑ p, (‖w p‖ : ℂ) ^ 2)‖ = Real.exp (-∑ p, ‖w p‖ ^ 2) := by
    simp [norm_exp, ← ofReal_pow]
  -- The Frobenius norm is constant on the orbit.
  have hV : ∑ p : Fin n × Fin n, ‖(U.val * B * star U.val) p.1 p.2‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [Fintype.sum_prod_type' fun i j ↦ ‖(U.val * B * star U.val) i j‖ ^ 2,
      ← frobenius_norm_sq_eq_sum_norm_sq, star_eq_conjTranspose, UnitaryGroup.frobenius_norm_conj]
  have htr : ((of fun i j ↦ w (i, j) : Matrix (Fin n) (Fin n) ℂ)ᴴ * U.val * B * star U.val).trace =
      ∑ p, conj (w p) * (U.val * B * star U.val) p.1 p.2 := by
    simpa only [Matrix.mul_assoc] using trace_conjTranspose_of_mul w (U.val * B * star U.val)
  rw [norm_mul, hw, ← htr, hV] at h
  -- Multiply the bound for `|exp (tr (Wᴴ U B U⋆))| exp (-|w|²)` by `exp (|w|²)`.
  set s := ∑ p, ‖w p‖ ^ 2
  calc ‖exp ((of fun i j ↦ w (i, j) : Matrix (Fin n) (Fin n) ℂ)ᴴ * U.val * B * star U.val).trace‖
      ≤ Real.exp (‖B‖ ^ 2 / 2) * Real.exp (-s / 2) / Real.exp (-s) :=
        (le_div_iff₀ (Real.exp_pos _)).2 h
    _ = Real.exp (‖B‖ ^ 2 / 2) * Real.exp (s / 2) := by
        rw [mul_div_assoc, ← Real.exp_sub]
        ring_nf

/-- The integrand of the averaged reproducing formula is integrable over the product of the Gaussian
space and the unitary group. -/
private theorem integrable_mul_exp_trace_prod {S : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hS : Continuous S)
    (hi : Integrable (fun w : Fin n × Fin n → ℂ ↦ S (of fun i j ↦ (√2 • w) (i, j)))
      (Measure.pi fun _ ↦ properComplexGaussianScalar)) (B : Matrix (Fin n) (Fin n) ℂ) :
    Integrable (fun q : (Fin n × Fin n → ℂ) × unitaryGroup (Fin n) ℂ ↦
        S (of fun i j ↦ q.1 (i, j)) *
          exp ((of fun i j ↦ q.1 (i, j) : Matrix (Fin n) (Fin n) ℂ)ᴴ * q.2.val * B *
            star q.2.val).trace)
      ((Measure.pi fun _ ↦ properComplexGaussianScalar).prod
        (haarProb (unitaryGroup (Fin n) ℂ))) := by
  obtain ⟨K, hK⟩ := exists_norm_exp_trace_le B
  have h := ((integrable_exp_smul_pi_properComplexGaussianScalar_iff
    (F := fun w : Fin n × Fin n → ℂ ↦ S (of fun i j ↦ w (i, j)))).2 hi).norm.const_mul K
  refine (h.comp_fst (haarProb (unitaryGroup (Fin n) ℂ))).mono'
    (Continuous.aestronglyMeasurable ?_) (.of_forall fun q ↦ ?_)
  · refine (hS.comp (f := fun q : (Fin n × Fin n → ℂ) × unitaryGroup (Fin n) ℂ ↦
      of fun i j ↦ q.1 (i, j)) (by fun_prop)).mul ?_
    fun_prop
  · rw [norm_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc _ ≤ ‖S (of fun i j ↦ q.1 (i, j))‖ * (K * Real.exp ((∑ p, ‖q.1 p‖ ^ 2) / 2)) := by
          gcongr
          exact hK q.1 q.2
      _ = _ := by ring

/-- **The unitary orbital integral is the reproducing kernel of entire class functions.** Let `S` be
an entire function of the entries of an `n × n` complex matrix, invariant under unitary
conjugation, such that `S(√2 Z)` is integrable for a complex Ginibre matrix `Z`. Then
`E[S(Z) I(Zᴴ, B)] = S(B)` for every matrix `B`, where `I(A, B) = ∫ exp (tr (A U B U⋆)) dU`. -/
theorem integral_mul_unitaryOrbitalIntegral_ginibreComplex {S : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hS : Differentiable ℂ fun w : Fin n × Fin n → ℂ ↦ S (of fun i j ↦ w (i, j)))
    (hinv : ∀ (U : unitaryGroup (Fin n) ℂ) (Z : Matrix (Fin n) (Fin n) ℂ),
      S (U.val * Z * star U.val) = S Z)
    (hi : Integrable (fun Z ↦ S (√2 • Z)) (ginibreComplex n n)) (B : Matrix (Fin n) (Fin n) ℂ) :
    ∫ Z, S Z * unitaryOrbitalIntegral Zᴴ B ∂ginibreComplex n n = S B := by
  let γ := Measure.pi fun _ : Fin n × Fin n ↦ properComplexGaussianScalar
  let M (w : Fin n × Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := of fun i j ↦ w (i, j)
  have hM : Continuous M := by fun_prop
  have hSc : Continuous S :=
    hS.continuous.comp (f := fun Z : Matrix (Fin n) (Fin n) ℂ ↦ fun p : Fin n × Fin n ↦ Z p.1 p.2)
      (by fun_prop)
  have hMsmul (w : Fin n × Fin n → ℂ) : M (√2 • w) = √2 • M w := by
    ext i j
    simp [M]
  have hSsmul : Continuous fun Z : Matrix (Fin n) (Fin n) ℂ ↦ S (√2 • Z) :=
    hSc.comp (by fun_prop)
  have hiF : Integrable (fun w ↦ S (M (√2 • w))) γ := by
    rw [ginibreComplex_def,
      integrable_map_measure hSsmul.aestronglyMeasurable hM.aemeasurable] at hi
    simpa only [hMsmul, Function.comp_def] using hi
  -- The reproducing formula at the point `U B U⋆` of the orbit of `B`.
  have hrep (U : unitaryGroup (Fin n) ℂ) :
      ∫ w, S (M w) * exp ((M w)ᴴ * U.val * B * star U.val).trace ∂γ = S B := by
    have h := integral_mul_cexp_pi_properComplexGaussianScalar hS hiF
      fun p ↦ (U.val * B * star U.val) p.1 p.2
    rw [← hinv U B]
    simp only [← trace_conjTranspose_of_mul, ← Matrix.mul_assoc] at h
    exact h
  have hIc : Continuous fun Z : Matrix (Fin n) (Fin n) ℂ ↦ S Z * unitaryOrbitalIntegral Zᴴ B :=
    hSc.mul (by fun_prop)
  rw [ginibreComplex_def, integral_map hM.aemeasurable hIc.aestronglyMeasurable]
  calc ∫ w, S (M w) * unitaryOrbitalIntegral (M w)ᴴ B ∂γ
      = ∫ w, ∫ U : unitaryGroup (Fin n) ℂ, S (M w) *
          exp ((M w)ᴴ * U.val * B * star U.val).trace ∂haarProb (unitaryGroup (Fin n) ℂ) ∂γ := by
        simp only [unitaryOrbitalIntegral_def, integral_const_mul]
    _ = ∫ U : unitaryGroup (Fin n) ℂ, ∫ w, S (M w) *
          exp ((M w)ᴴ * U.val * B * star U.val).trace ∂γ ∂haarProb (unitaryGroup (Fin n) ℂ) :=
        integral_integral_swap (integrable_mul_exp_trace_prod hSc hiF B)
    _ = S B := by simp [hrep]

end TauCeti.Probability
