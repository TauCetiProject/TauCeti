/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness

/-!
# Hilbert bases from the Jacobi polynomials

For `-1 < α` and `-1 < β`, the Jacobi polynomials divided by
`√(Polynomial.jacobiNormSq α β n)` form a Hilbert basis of `L²(Polynomial.jacobiMeasure α β)`.
Multiplying each normalized polynomial by the square root of the weight
`(1 - x) ^ α * (1 + x) ^ β` gives a Hilbert basis for Lebesgue measure on `(-1, 1)`.
Both statements hold over any `RCLike` scalar field and identify every basis vector almost
everywhere. The norm sequence includes the total mass at `n = 0`, so the construction also
applies when `α + β = -1`, including the Chebyshev parameters `α = β = -1/2`.

The construction follows `Polynomial.exists_hilbertBasis_laguerreMeasure` and
`Polynomial.exists_hilbertBasis_laguerreFunction`: it specializes
`TauCeti.hilbertBasisOfWeightedMeasure` and `TauCeti.hilbertBasisOfOrthogonalSystem`, with
completeness from `TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot`. The finite exponential
moment follows from the bounded support of the Jacobi measure. The weight and squared norms
are those of DLMF Table 18.3.1.
-/

public section

open MeasureTheory Set Real TauCeti

namespace Polynomial

variable {α β : ℝ} {𝕜 : Type*} [RCLike 𝕜]

private theorem jacobi_basis_hypotheses (hα : -1 < α) (hβ : -1 < β) :
    let w (x : ℝ) := (1 - x) ^ α * (1 + x) ^ β
    let c := jacobiNormSq α β
    let f (n : ℕ) (x : ℝ) := (jacobi α β n).eval x
    let μ : Measure ℝ := volume.restrict (Ioo (-1) 1)
    ∃ hmem : ∀ n, MemLp (fun x => algebraMap ℝ 𝕜 (f n x / sqrt (c n))) 2
        (μ.withDensity (fun x => ENNReal.ofReal (w x))),
      (∀ n, 0 < c n) ∧
      (∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0) ∧
      (Submodule.span 𝕜 (range (bareNormalizedLp f w c hmem)))ᗮ = ⊥ := by
  intro w c f μ
  have hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => exp (a * |x|)) (jacobiMeasure α β) :=
    ⟨1, zero_lt_one, integrable_exp_mul_abs_jacobiMeasure hα hβ 1⟩
  rw [jacobiMeasure_def] at hexp
  have hc : ∀ n, 0 < c n := jacobiNormSq_pos hα hβ
  have horth (m n : ℕ) :
      (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0 := by
    simpa only [f, w, c, μ, integral_jacobiMeasure, smul_eq_mul,
      mul_comm ((_ - _) ^ α * (_ + _) ^ β)] using
      integral_jacobi_mul_jacobi_jacobiMeasure hα hβ m n
  have hmem := memLp_two_bareNormalized (𝕜 := 𝕜) hexp (jacobi α β) c
  exact ⟨hmem, hc, horth, orthogonal_span_range_bareNormalizedLp_eq_bot (jacobi α β) w c
    (degree_jacobi_real (by linarith)) hc hexp hmem⟩

/-- For `-1 < α` and `-1 < β`, the Jacobi polynomials divided by the square roots of their
squared norms form a Hilbert basis of `L²` for the Jacobi measure. -/
theorem exists_hilbertBasis_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) :
    ∃ b : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (jacobiMeasure α β)), ∀ n,
      ⇑(b n) =ᵐ[jacobiMeasure α β] fun x =>
        algebraMap ℝ 𝕜 ((jacobi α β n).eval x / sqrt (jacobiNormSq α β n)) := by
  rw [jacobiMeasure_def]
  obtain ⟨hmem, hc, horth, hcomplete⟩ := jacobi_basis_hypotheses (𝕜 := 𝕜) hα hβ
  have hw := (ae_pos_jacobiWeight α β).mono fun _ hx => hx.le
  have hm := aemeasurable_jacobiWeight α β
  refine ⟨hilbertBasisOfWeightedMeasure _ _ _ hw hm hc horth hmem hcomplete, fun n => ?_⟩
  rw [coe_hilbertBasisOfWeightedMeasure]
  exact coeFn_bareNormalizedLp _ _ _ hmem n

/-- For `-1 < α` and `-1 < β`, multiplying each normalized Jacobi polynomial by the square
root of the Jacobi weight gives a Hilbert basis of `L²((-1, 1))` for Lebesgue measure. -/
theorem exists_hilbertBasis_jacobiFunction (hα : -1 < α) (hβ : -1 < β) :
    ∃ b : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioo (-1 : ℝ) 1))), ∀ n,
      ⇑(b n) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun x =>
        algebraMap ℝ 𝕜 ((jacobi α β n).eval x * sqrt ((1 - x) ^ α * (1 + x) ^ β) /
          sqrt (jacobiNormSq α β n)) := by
  obtain ⟨hmem, hc, horth, hcomplete⟩ := jacobi_basis_hypotheses (𝕜 := 𝕜) hα hβ
  have hw := ae_pos_jacobiWeight α β
  have hm := aemeasurable_jacobiWeight α β
  exact ⟨hilbertBasisOfOrthogonalSystem _ _ _ hw hm hc horth hmem hcomplete,
    coeFn_hilbertBasisOfOrthogonalSystem _ _ _ hw hm hc horth hmem hcomplete⟩

end Polynomial
