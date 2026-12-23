/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure
public import TauCeti.Analysis.Matrix.SpectralMeasure.Vector
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# The scalar spectral measure of a matrix as a diagonal measure

Let `A` be a complex Hermitian matrix and `b` a vector. Two measures describe the spectral
content of `b` relative to `A`:

* the scalar spectral measure `μ = hA.vectorSpectralMeasure b` on `ℝ`, built from an orthonormal
  eigenbasis of `A`, which places the mass `|⟨u_i, b⟩|²` at each eigenvalue `λ_i`;
* the diagonal measure `μ_b = a.diagMeasure b` of the operator `a = Matrix.toEuclideanCLM A` on
  `EuclideanSpace ℂ ι`, the finite measure on the spectrum of `a` in `ℂ` with
  `∫ f dμ_b = ⟪b, f(a) b⟫` for continuous `f`, obtained from the continuous functional calculus
  through the Riesz–Markov–Kakutani theorem.

They agree: `μ` is the image of `μ_b` under `z ↦ Re z`
(`Matrix.IsHermitian.vectorSpectralMeasure_eq_map_diagMeasure`). So the eigenbasis construction
used for Krylov methods depends only on `A` and `b`, and it is the finite-dimensional case of the
spectral measure of a normal operator.

Both measures are carried by the finite set of eigenvalues of `A`: the spectrum of `a` is that of
`A`, which consists of the real numbers `λ_i`. On this set `z ↦ (Re z)ᵏ` agrees with `z ↦ zᵏ`, so
the `k`-th moment of the image of `μ_b` is `⟪b, aᵏ b⟫ = b* Aᵏ b`, the `k`-th moment of `μ`. Two
finite measures carried by the same finite set with the same moments are equal
(`TauCeti.Measure.ext_of_forall_lt_card_integral_pow_eq_of_support`).

## Main results

* `Matrix.IsHermitian.vectorSpectralMeasure_eq_map_diagMeasure`: the scalar spectral measure of
  `A` at `b` is the image of the diagonal measure of `Matrix.toEuclideanCLM A` at `b` under
  `z ↦ Re z`.

## References

* J. Liesen, Z. Strakoš, *Krylov Subspace Methods: Principles and Analysis*, Oxford University
  Press, 2013, §3.5.
* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer (1990), §IX.2.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- **The scalar spectral measure is a diagonal measure.** For a complex Hermitian matrix `A` and a
vector `b`, the scalar spectral measure of `A` at `b` is the image under `z ↦ Re z` of the diagonal
measure of the operator `Matrix.toEuclideanCLM A` at `b`, the finite measure on its spectrum with
`∫ f dμ_b = ⟪b, f(A) b⟫` for continuous `f`. The operator is normal because `A` is Hermitian; this
normality is taken as an instance argument, as the diagonal measure requires. -/
theorem vectorSpectralMeasure_eq_map_diagMeasure (hA : A.IsHermitian)
    [IsStarNormal (toEuclideanCLM (𝕜 := ℂ) A)] (b : ι → ℂ) :
    hA.vectorSpectralMeasure b =
      ((toEuclideanCLM (𝕜 := ℂ) A).diagMeasure (WithLp.toLp 2 b)).map
        (Complex.re ∘ Subtype.val) := by
  classical
  set Z : Finset ℝ := Finset.univ.image hA.eigenvalues
  -- Every point of the spectrum of the operator is a real eigenvalue of `A`.
  have hspec (z : spectrum ℂ (toEuclideanCLM (𝕜 := ℂ) A)) :
      (z : ℂ) = (z : ℂ).re ∧ (z : ℂ).re ∈ Z := by
    have hz : (z : ℂ) ∈ spectrum ℂ A := by simpa using z.property
    rw [hA.spectrum_eq_image_range] at hz
    obtain ⟨_, ⟨i, rfl⟩, hz⟩ := hz
    simp [← hz, Z]
  have hmeas : Measurable
      (Complex.re ∘ Subtype.val : spectrum ℂ (toEuclideanCLM (𝕜 := ℂ) A) → ℝ) :=
    Complex.measurable_re.comp measurable_subtypeVal
  refine TauCeti.Measure.ext_of_forall_lt_card_integral_pow_eq_of_support Z ?_ ?_ fun k _ ↦ ?_
  · rw [vectorSpectralMeasure_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [Z]
  · rw [Measure.map_apply hmeas Z.finite_toSet.measurableSet.compl]
    exact measure_mono_null (fun z hz ↦ hz (Finset.mem_coe.2 (hspec z).2)) measure_empty
  · -- The `k`-th moment of the image of `μ_b` is `⟪b, f(A) b⟫ = b* Aᵏ b` for `f(z) = zᵏ`.
    rw [integral_map hmeas.aemeasurable (continuous_pow k).aestronglyMeasurable]
    refine (RCLike.ofReal_inj (K := ℂ)).1 ?_
    rw [hA.integral_pow_vectorSpectralMeasure, ← integral_ofReal]
    calc star b ⬝ᵥ (A ^ k *ᵥ b)
        = ⟪WithLp.toLp 2 b, cfc (· ^ k : ℂ → ℂ) (toEuclideanCLM (𝕜 := ℂ) A)
            (WithLp.toLp 2 b)⟫_ℂ := by
          rw [cfc_pow_id _ k, ← map_pow, toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp,
            dotProduct_comm]
      _ = _ := by
          rw [← (toEuclideanCLM (𝕜 := ℂ) A).integral_diagMeasure_eq_inner_cfc _ (· ^ k)]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow,
            ← (hspec z).1]

end Matrix.IsHermitian
