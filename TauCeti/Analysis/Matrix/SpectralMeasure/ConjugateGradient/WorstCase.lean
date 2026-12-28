/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.ConjugateGradient
import TauCeti.Analysis.Polynomial.LeastDeviation
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.MeasureTheory.Integral.Bochner.Dirac

/-!
# The worst case of conjugate gradients

Let `A` be a positive definite matrix on a nonempty index type. For a real polynomial `p` of degree
at most `k` with `p(0) = 1`, the `k`-th conjugate gradient error satisfies
`‖e_k‖_A ≤ max |p(λ)| ‖e₀‖_A`, the maximum over the eigenvalues `λ` of `A`
(`Matrix.IsCGIterate.energyNorm_sub_le_of_abs_eval_le`). Greenbaum's theorem says that the best of
these bounds is attained: the largest ratio `‖e_k‖_A / ‖e₀‖_A` over all systems `A x = b` and
starting vectors is the least value of `max |p(λ)|`. So no bound that depends only on the spectrum
of `A` improves the polynomial one. The worst case is found for every starting vector `x₀`, by the
choice of `b` alone.

An optimal polynomial `p` has `|p| = E`, its maximum, at some eigenvalues `x` carrying positive
weights `c x` for which `∑ c x * p x * (x * q x) = 0` for every `q` of degree below `k`
(`Polynomial.exists_abs_eval_le_and_sum_mul_eq_zero`). Take an initial error `e₀` whose spectral
measure has mass `c x / x` at `x`. The orthogonality says that the `k`-th conjugate gradient error
is `p(A) e₀` (`Matrix.isCGIterate_inv_mulVec_add_aeval_mulVec_iff`), and
`‖p(A) e₀‖_A² = ∑ c x * p x ^ 2 = E² ∑ c x = E² ‖e₀‖_A²`.

## Main results

* `Matrix.PosDef.exists_isCGIterate_energyNorm_sub_eq_mul`: for the least maximum `E` and every
  starting vector `x₀`, some `b` has `e₀ ≠ 0` and `‖e_k‖_A = E ‖e₀‖_A`.
* `Matrix.PosDef.exists_isLeast_and_isGreatest_energyNorm_div`: **Greenbaum's theorem**, the largest
  ratio `‖e_k‖_A / ‖e₀‖_A` is the least maximum of `|p|` on the spectrum, and both are attained.

## References

* A. Greenbaum, *Comparison of splittings used with the conjugate gradient algorithm*, Numer.
  Math. 33 (1979), 181–193.
* J. Liesen, P. Tichý, *Convergence analysis of Krylov subspace methods*, GAMM-Mitteilungen
  27 (2004), 153–173, §2, (14) and the remarks after it.
-/

public section

open MeasureTheory Polynomial
open scoped ComplexOrder

namespace Matrix.PosDef

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- Integrals of continuous functions against `∑ x ∈ s, (c x / x) • δ_x`, for positive points `x`
and weights `c x`. -/
private theorem integral_sum_div_smul_dirac {s : Finset ℝ} {c : ℝ → ℝ} (hs : ∀ x ∈ s, 0 < x)
    (hc : ∀ x ∈ s, 0 < c x) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t, f t ∂(∑ x ∈ s, (c x / x).toNNReal • Measure.dirac x) = ∑ x ∈ s, c x / x * f x := by
  rw [hf.stronglyMeasurable.integral_finsetSum_smul_dirac s (fun x ↦ (c x / x).toNNReal) fun x ↦ x]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Real.coe_toNNReal _ (div_pos (hc x hx) (hs x hx)).le, smul_eq_mul]

/-- If the scalar spectral measure of `A` at `e` is `∑ x ∈ s, (c x / x) • δ_x` with positive
points `x` and weights `c x`, then the squared energy norm of `p(A) e` is `∑ x ∈ s, c x * p(x)²`. -/
private theorem energyNorm_aeval_mulVec_sq (hA : A.PosDef) {e : ι → 𝕜} {s : Finset ℝ} {c : ℝ → ℝ}
    (hs : ∀ x ∈ s, 0 < x) (hc : ∀ x ∈ s, 0 < c x)
    (he : hA.isHermitian.vectorSpectralMeasure e =
      ∑ x ∈ s, (c x / x).toNNReal • Measure.dirac x) (p : ℝ[X]) :
    energyNorm A (aeval A p *ᵥ e) ^ 2 = ∑ x ∈ s, c x * p.eval x ^ 2 := by
  rw [hA.posSemidef.energyNorm_sq, hA.isHermitian.re_star_aeval_mulVec_dotProduct_mulVec, he,
    integral_sum_div_smul_dirac hs hc (f := fun t ↦ t * p.eval t ^ 2) (by fun_prop)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (hs x hx).ne']

/-- The least maximum `E` of `|p|` on the spectrum exists and, for every starting vector, is the
ratio of the `k`-th conjugate gradient error to the initial one for some right-hand side. -/
private theorem exists_isLeast_and_forall_exists_isCGIterate [Nonempty ι] (hA : A.PosDef) (k : ℕ) :
    ∃ E : ℝ, IsLeast {M : ℝ | ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
        ∀ i, |p.eval (hA.isHermitian.eigenvalues i)| ≤ M} E ∧
      ∀ x₀ : ι → 𝕜, ∃ b x : ι → 𝕜, x₀ ≠ A⁻¹ *ᵥ b ∧ IsCGIterate A b x₀ k x ∧
        energyNorm A (x - A⁻¹ *ᵥ b) = E * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  obtain ⟨p, E, s, c, hp, hp0, hpE, hsK, hs, -, hsc, hsum⟩ :=
    exists_abs_eval_le_and_sum_mul_eq_zero
      (Set.finite_range hA.isHermitian.eigenvalues).isCompact (Set.range_nonempty _) k
  have hpos : ∀ x ∈ s, 0 < x := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := hsK hx
    exact hA.eigenvalues_pos i
  have hc : ∀ x ∈ s, 0 < c x := fun x hx ↦ (hsc x hx).2
  refine ⟨E, ⟨⟨p, hp, hp0, fun i ↦ hpE _ ⟨i, rfl⟩⟩, ?_⟩, fun x₀ ↦ ?_⟩
  · rintro M ⟨r, hr, hr0, hrM⟩
    refine le_of_forall_abs_eval_le_of_sum_mul_eq_zero hp hs hsc hsum hr (hr0.trans hp0.symm) ?_
    intro x hx
    obtain ⟨i, rfl⟩ := hsK hx
    exact hrM i
  -- an initial error whose spectral measure has mass `c x / x` at each `x ∈ s`
  obtain ⟨e, he⟩ :=
    hA.isHermitian.exists_vectorSpectralMeasure_eq_sum (𝕜 := 𝕜) hsK fun x ↦ (c x / x).toNNReal
  have hb : A⁻¹ *ᵥ (A *ᵥ (x₀ - e)) = x₀ - e :=
    nonsing_inv_mulVec_mulVec ((isUnit_iff_isUnit_det A).1 hA.isUnit) _
  have he₀ : x₀ - A⁻¹ *ᵥ (A *ᵥ (x₀ - e)) = e := by rw [hb, sub_sub_cancel]
  have hnorm := hA.energyNorm_aeval_mulVec_sq hpos hc he
  have hnorm₀ : energyNorm A e ^ 2 = ∑ x ∈ s, c x := by simpa using hnorm 1
  refine ⟨A *ᵥ (x₀ - e), _, fun h ↦ ?_,
    (isCGIterate_inv_mulVec_add_aeval_mulVec_iff hA hp hp0).2 fun q hq ↦ ?_, ?_⟩
  · rw [← sub_eq_zero, he₀] at h
    rw [h, energyNorm_zero, zero_pow two_ne_zero] at hnorm₀
    exact (Finset.sum_pos hc hs).ne hnorm₀
  · rw [he₀, TauCeti.OrthogonalPolynomials.pairing_def, he,
      integral_sum_div_smul_dirac hpos hc (f := fun t ↦ eval t (X * q) * eval t (X * p))
        (by fun_prop), ← hsum q hq]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have := (hpos x hx).ne'
    simp only [eval_mul, eval_X]
    field_simp
  · obtain ⟨y, hy⟩ := hs
    have hE : 0 ≤ E := (hsc y hy).1 ▸ abs_nonneg _
    rw [add_sub_cancel_left, he₀, ← sq_eq_sq₀ (energyNorm_nonneg _ _)
      (mul_nonneg hE (energyNorm_nonneg _ _)), mul_pow, hnorm, hnorm₀, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [← sq_abs, (hsc x hx).1, mul_comm]

/-- **Conjugate gradients attain the polynomial bound.** Let `E` be the least maximum of `|p|` on
the eigenvalues of the positive definite matrix `A`, over the real polynomials `p` of degree at
most `k` with `p(0) = 1`. For every starting vector `x₀` there is a right-hand side `b`, with
`x₀` not already the solution, for which the `k`-th conjugate gradient iterate reduces the energy
norm of the error by exactly the factor `E`. -/
theorem exists_isCGIterate_energyNorm_sub_eq_mul (hA : A.PosDef) {k : ℕ} {E : ℝ}
    (hE : IsLeast {M : ℝ | ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      ∀ i, |p.eval (hA.isHermitian.eigenvalues i)| ≤ M} E) (x₀ : ι → 𝕜) :
    ∃ b x : ι → 𝕜, x₀ ≠ A⁻¹ *ᵥ b ∧ IsCGIterate A b x₀ k x ∧
      energyNorm A (x - A⁻¹ *ᵥ b) = E * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  have : Nonempty ι := by
    -- on an empty index type every `M` is a bound, so there is no least one
    by_contra! h
    exact (sub_one_lt E).not_ge (hE.2 ⟨1, by simp, by simp, fun i ↦ isEmptyElim i⟩)
  obtain ⟨E', hE', h⟩ := hA.exists_isLeast_and_forall_exists_isCGIterate k
  exact hE.unique hE' ▸ h x₀

/-- **Greenbaum's worst-case theorem.** Let `A` be a positive definite matrix on a nonempty index
type. The least maximum of `|p|` on the eigenvalues of `A`, over the real polynomials `p` of degree
at most `k` with `p(0) = 1`, is attained, and it is the largest ratio `‖e_k‖_A / ‖e₀‖_A` of the
`k`-th conjugate gradient error to the initial error, over all right-hand sides `b` and starting
vectors `x₀` with `e₀ = x₀ - A⁻¹ b ≠ 0`; the largest ratio is also attained. -/
theorem exists_isLeast_and_isGreatest_energyNorm_div [Nonempty ι] (hA : A.PosDef) (k : ℕ) :
    ∃ E : ℝ, IsLeast {M : ℝ | ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
        ∀ i, |p.eval (hA.isHermitian.eigenvalues i)| ≤ M} E ∧
      IsGreatest {ρ : ℝ | ∃ b x₀ x : ι → 𝕜, x₀ ≠ A⁻¹ *ᵥ b ∧ IsCGIterate A b x₀ k x ∧
        ρ = energyNorm A (x - A⁻¹ *ᵥ b) / energyNorm A (x₀ - A⁻¹ *ᵥ b)} E := by
  obtain ⟨E, hE, h⟩ := hA.exists_isLeast_and_forall_exists_isCGIterate k
  have hne {b x₀ : ι → 𝕜} (h : x₀ ≠ A⁻¹ *ᵥ b) : energyNorm A (x₀ - A⁻¹ *ᵥ b) ≠ 0 :=
    hA.energyNorm_eq_zero_iff.not.2 (sub_ne_zero.2 h)
  refine ⟨E, hE, ?_, ?_⟩
  · obtain ⟨b, x, hx₀, hx, heq⟩ := h 0
    exact ⟨b, 0, x, hx₀, hx, by rw [heq, mul_div_cancel_right₀ _ (hne hx₀)]⟩
  · rintro _ ⟨b, x₀, x, hx₀, hx, rfl⟩
    obtain ⟨p, hp, hp0, hpE⟩ := hE.1
    exact (div_le_iff₀ ((energyNorm_nonneg _ _).lt_of_ne' (hne hx₀))).2
      (hx.energyNorm_sub_le_of_abs_eval_le hA hp hp0 hpE)

end Matrix.PosDef
