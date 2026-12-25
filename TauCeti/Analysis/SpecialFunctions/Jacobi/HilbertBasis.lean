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
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Integral.L2NormSq

/-!
# Hilbert bases for the Jacobi measure

For `-1 < α` and `-1 < β`, `Polynomial.exists_hilbertBasis_jacobiMeasure_of_orthogonal`
constructs a Hilbert basis of `L²(Polynomial.jacobiMeasure α β)` from any orthogonal family
of real polynomials `p n` of degree `n` with positive squared norms `c n`. It normalizes each
`p n` by dividing by `√(c n)`. The Jacobi basis below and the Gegenbauer basis in
`Gegenbauer/Orthogonality.lean` are special cases.

For the Jacobi polynomials, the squared norms are `Polynomial.jacobiNormSq α β n`.
Multiplying each normalized polynomial by the square root of the weight
`(1 - x) ^ α * (1 + x) ^ β` gives a Hilbert basis for Lebesgue measure on `(-1, 1)`.
Each basis theorem holds over any `RCLike` scalar field and identifies every basis vector almost
everywhere. The norm sequence includes the total mass at `n = 0`, so the construction also
applies when `α + β = -1`, including the Chebyshev parameters `α = β = -1/2`.

`Polynomial.hasSum_sq_integral_mul_of_orthogonal_jacobiMeasure` gives Parseval's identity
for the general family, and `Polynomial.hasSum_sq_integral_mul_jacobi` specializes it to
Jacobi polynomials.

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

private theorem jacobi_basis_hypotheses (hα : -1 < α) (hβ : -1 < β)
    (p : ℕ → ℝ[X]) {c : ℕ → ℝ} (hdeg : ∀ n, (p n).degree = n) (hc : ∀ n, 0 < c n)
    (horth : ∀ m n, (∫ x, (p m).eval x * (p n).eval x ∂jacobiMeasure α β) =
      if m = n then c n else 0) :
    let w (x : ℝ) := (1 - x) ^ α * (1 + x) ^ β
    let f (n : ℕ) (x : ℝ) := (p n).eval x
    let μ : Measure ℝ := volume.restrict (Ioo (-1) 1)
    ∃ hmem : ∀ n, MemLp (fun x => algebraMap ℝ 𝕜 (f n x / sqrt (c n))) 2
        (μ.withDensity (fun x => ENNReal.ofReal (w x))),
      (∀ m n, (∫ x, f m x * f n x * w x ∂μ) = if m = n then c n else 0) ∧
      (Submodule.span 𝕜 (range (bareNormalizedLp f w c hmem)))ᗮ = ⊥ := by
  intro w f μ
  have hexp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ => exp (a * |x|)) (jacobiMeasure α β) :=
    ⟨1, zero_lt_one, integrable_exp_mul_abs_jacobiMeasure hα hβ 1⟩
  rw [jacobiMeasure_def] at hexp
  have hmem := memLp_two_bareNormalized (𝕜 := 𝕜) hexp p c
  refine ⟨hmem, ?_, orthogonal_span_range_bareNormalizedLp_eq_bot p w c hdeg hc hexp hmem⟩
  intro m n
  simpa only [f, w, μ, integral_jacobiMeasure, smul_eq_mul,
    mul_comm ((_ - _) ^ α * (_ + _) ^ β)] using horth m n

/-- An orthogonal family of real polynomials of degree `n` in index `n`, with positive
squared norms `c n` for the Jacobi measure, gives a Hilbert basis after normalization. -/
theorem exists_hilbertBasis_jacobiMeasure_of_orthogonal (hα : -1 < α) (hβ : -1 < β)
    (p : ℕ → ℝ[X]) {c : ℕ → ℝ} (hdeg : ∀ n, (p n).degree = n) (hc : ∀ n, 0 < c n)
    (horth : ∀ m n, (∫ x, (p m).eval x * (p n).eval x ∂jacobiMeasure α β) =
      if m = n then c n else 0) :
    ∃ b : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (jacobiMeasure α β)), ∀ n,
      ⇑(b n) =ᵐ[jacobiMeasure α β] fun x => algebraMap ℝ 𝕜 ((p n).eval x / sqrt (c n)) := by
  rw [jacobiMeasure_def]
  obtain ⟨hmem, horth', hcomplete⟩ :=
    jacobi_basis_hypotheses (𝕜 := 𝕜) hα hβ p hdeg hc horth
  have hw := (ae_pos_jacobiWeight α β).mono fun _ hx => hx.le
  have hm := aemeasurable_jacobiWeight α β
  refine ⟨hilbertBasisOfWeightedMeasure _ _ _ hw hm hc horth' hmem hcomplete, fun n => ?_⟩
  rw [coe_hilbertBasisOfWeightedMeasure]
  exact coeFn_bareNormalizedLp _ _ _ hmem n

/-- For `-1 < α` and `-1 < β`, the Jacobi polynomials divided by the square roots of their
squared norms form a Hilbert basis of `L²` for the Jacobi measure. -/
theorem exists_hilbertBasis_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) :
    ∃ b : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (jacobiMeasure α β)), ∀ n,
      ⇑(b n) =ᵐ[jacobiMeasure α β] fun x =>
        algebraMap ℝ 𝕜 ((jacobi α β n).eval x / sqrt (jacobiNormSq α β n)) :=
  exists_hilbertBasis_jacobiMeasure_of_orthogonal hα hβ (jacobi α β)
    (degree_jacobi_real (by linarith)) (jacobiNormSq_pos hα hβ)
    (integral_jacobi_mul_jacobi_jacobiMeasure hα hβ)

/-- For `-1 < α` and `-1 < β`, multiplying each normalized Jacobi polynomial by the square
root of the Jacobi weight gives a Hilbert basis of `L²((-1, 1))` for Lebesgue measure. -/
theorem exists_hilbertBasis_jacobiFunction (hα : -1 < α) (hβ : -1 < β) :
    ∃ b : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioo (-1 : ℝ) 1))), ∀ n,
      ⇑(b n) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun x =>
        algebraMap ℝ 𝕜 ((jacobi α β n).eval x * sqrt ((1 - x) ^ α * (1 + x) ^ β) /
          sqrt (jacobiNormSq α β n)) := by
  have hc := jacobiNormSq_pos hα hβ
  obtain ⟨hmem, horth, hcomplete⟩ := jacobi_basis_hypotheses (𝕜 := 𝕜) hα hβ (jacobi α β)
    (degree_jacobi_real (by linarith)) hc (integral_jacobi_mul_jacobi_jacobiMeasure hα hβ)
  have hw := ae_pos_jacobiWeight α β
  have hm := aemeasurable_jacobiWeight α β
  exact ⟨hilbertBasisOfOrthogonalSystem _ _ _ hw hm hc horth hmem hcomplete,
    coeFn_hilbertBasisOfOrthogonalSystem _ _ _ hw hm hc horth hmem hcomplete⟩

/-- Parseval's identity for an orthogonal family of degree-`n` polynomials with positive
squared norms `c n` for the Jacobi measure. -/
theorem hasSum_sq_integral_mul_of_orthogonal_jacobiMeasure {g : ℝ → ℝ}
    (hα : -1 < α) (hβ : -1 < β) (p : ℕ → ℝ[X]) {c : ℕ → ℝ}
    (hdeg : ∀ n, (p n).degree = n) (hc : ∀ n, 0 < c n)
    (horth : ∀ m n, (∫ x, (p m).eval x * (p n).eval x ∂jacobiMeasure α β) =
      if m = n then c n else 0)
    (hg : MemLp g 2 (jacobiMeasure α β)) :
    HasSum (fun n ↦ (∫ x, g x * (p n).eval x ∂jacobiMeasure α β) ^ 2 /
      c n) (∫ x, g x ^ 2 ∂jacobiMeasure α β) := by
  obtain ⟨b, hb⟩ := exists_hilbertBasis_jacobiMeasure_of_orthogonal
    (𝕜 := ℝ) hα hβ p hdeg hc horth
  have h := b.hasSum_norm_inner_sq (hg.toLp g)
  rw [L2.norm_sq_eq_integral_sq_of_ae_eq hg.coeFn_toLp] at h
  refine h.congr_fun fun n ↦ ?_
  have hn := (hc n).le
  have : inner ℝ (b n) (hg.toLp g) =
      (∫ x, g x * (p n).eval x ∂jacobiMeasure α β) / √(c n) := by
    rw [real_inner_comm, L2.toLp_inner_of_ae_eq hg (hb n), ← integral_div]
    simp [mul_div_assoc, mul_comm]
  rw [this, norm_eq_abs, sq_abs, div_pow, sq_sqrt hn]

/-- For `g ∈ L²(jacobiMeasure α β)`, Parseval's identity reads
`∑ₙ (∫ g Pₙ)² / hₙ = ∫ g²` with `hₙ = jacobiNormSq α β n`. -/
theorem hasSum_sq_integral_mul_jacobi {g : ℝ → ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hg : MemLp g 2 (jacobiMeasure α β)) :
    HasSum (fun n ↦ (∫ x, g x * (jacobi α β n).eval x ∂jacobiMeasure α β) ^ 2 /
      jacobiNormSq α β n) (∫ x, g x ^ 2 ∂jacobiMeasure α β) :=
  hasSum_sq_integral_mul_of_orthogonal_jacobiMeasure hα hβ (jacobi α β)
    (degree_jacobi_real (by linarith)) (jacobiNormSq_pos hα hβ)
    (integral_jacobi_mul_jacobi_jacobiMeasure hα hβ) hg

end Polynomial
