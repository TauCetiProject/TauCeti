/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Recursion

/-!
# The Christoffel-Darboux formula on the unit circle

Let `μ` be a nontrivial measure on the unit circle, with monic orthogonal polynomials
`Φₖ = monicOP μ k`, reversed polynomials `Φₖ* = reversedPoly k Φₖ`, Verblunsky coefficients `αₖ` and
products `Pₖ = verblunskyProd μ k = ∏_{j<k} (1 - |αⱼ|²)`. The Christoffel-Darboux formula is
`(1 - conj ζ z) ∑_{k≤n} conj (Φₖ(ζ)) Φₖ(z) / Pₖ
  = (conj (Φₙ₊₁*(ζ)) Φₙ₊₁*(z) - conj (Φₙ₊₁(ζ)) Φₙ₊₁(z)) / Pₙ₊₁`.
For a probability measure `Pₖ = ‖Φₖ‖²`, so the sum is the kernel `∑_{k≤n} conj (φₖ(ζ)) φₖ(z)` of
the orthonormal polynomials `φₖ = Φₖ / ‖Φₖ‖`; for a finite measure it is this kernel multiplied by
the total mass.

For a finite measure the kernel reproduces the polynomials of degree at most `n`. It follows that
the Christoffel function, the infimum of `∫ |P|² dμ` over the polynomials `P` of degree at most `n`
with `P(ζ) = 1`, is a minimum, equal to the reciprocal of the kernel at `z = ζ`.

## Main definitions

* `TauCeti.christoffel μ n ζ`: the Christoffel function.

## Main statements

* `TauCeti.christoffelDarboux`: the Christoffel-Darboux formula.
* `TauCeti.polyInner_sum_monicOP_eq_mul_eval`: the reproducing property of the kernel.
* `TauCeti.isLeast_integral_norm_sq_eval` and `TauCeti.christoffel_eq`: the least value of
  `∫ |P|² dμ` is `μ(circle) (∑_{k≤n} |Φₖ(ζ)|² / Pₖ)⁻¹`, and this is the Christoffel function.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), §2 of the preprint
  arXiv:math/0502485v1, Theorem 2.5 (Christoffel-Darboux formula).
* L. Golinskii, *Orthogonal polynomials on the unit circle*, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, *Encyclopedia of Special Functions: The Askey-Bateman Project*,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; Theorems 9.2.6 (Christoffel function) and
  9.2.7 (Christoffel-Darboux formula), p. 205.
-/

public section

noncomputable section

open MeasureTheory Polynomial ComplexConjugate Finset

namespace TauCeti

variable {μ : Measure Circle}

/-! ## The Christoffel-Darboux formula -/

/-- The right-hand side of the Christoffel-Darboux formula grows from `n` to `n + 1` by
`(1 - conj ζ z) conj (Φₙ(ζ)) Φₙ(z) / Pₙ`. -/
private theorem christoffelDarboux_step (hμ : IsNontrivial μ) (n : ℕ) (z ζ : ℂ) :
    (conj ((reversedPoly (n + 1) (monicOP μ (n + 1))).eval ζ) *
          (reversedPoly (n + 1) (monicOP μ (n + 1))).eval z -
        conj ((monicOP μ (n + 1)).eval ζ) * (monicOP μ (n + 1)).eval z) /
        (verblunskyProd μ (n + 1) : ℂ) =
      (conj ((reversedPoly n (monicOP μ n)).eval ζ) * (reversedPoly n (monicOP μ n)).eval z -
          conj ((monicOP μ n).eval ζ) * (monicOP μ n).eval z) / (verblunskyProd μ n : ℂ) +
        (1 - conj ζ * z) * (conj ((monicOP μ n).eval ζ) * (monicOP μ n).eval z /
          (verblunskyProd μ n : ℂ)) := by
  have hP : (verblunskyProd μ n : ℂ) ≠ 0 := by exact_mod_cast (verblunskyProd_pos hμ n).ne'
  have hα : (1 - verblunsky μ n * conj (verblunsky μ n) : ℂ) ≠ 0 := by
    have h := sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (norm_verblunsky_lt_one hμ n) two_ne_zero)
    rw [Complex.mul_conj']
    exact_mod_cast h.ne'
  have hsucc : (verblunskyProd μ (n + 1) : ℂ) =
      verblunskyProd μ n * (1 - verblunsky μ n * conj (verblunsky μ n)) := by
    rw [verblunskyProd_succ, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow]
  rw [hsucc, reversedPoly_monicOP_succ hμ, monicOP_succ hμ]
  simp only [eval_sub, eval_mul, eval_C, eval_X, map_sub, map_mul, Complex.conj_conj]
  rw [← mul_div_assoc, ← add_div, div_eq_div_iff (mul_ne_zero hP hα) hP]
  ring

/-- **The Christoffel-Darboux formula.** For a nontrivial measure on the unit circle and all complex
`z`, `ζ`,
`(1 - conj ζ z) ∑_{k≤n} conj (Φₖ(ζ)) Φₖ(z) / Pₖ
  = (conj (Φₙ₊₁*(ζ)) Φₙ₊₁*(z) - conj (Φₙ₊₁(ζ)) Φₙ₊₁(z)) / Pₙ₊₁`, where `Φₖ = monicOP μ k`,
`Φₖ*` is the reversed polynomial and `Pₖ = ∏_{j<k} (1 - |αⱼ|²)`. -/
theorem christoffelDarboux (μ : Measure Circle) (hμ : IsNontrivial μ) (n : ℕ) (z ζ : ℂ) :
    (1 - conj ζ * z) * ∑ k ∈ range (n + 1),
        conj ((monicOP μ k).eval ζ) * (monicOP μ k).eval z / (verblunskyProd μ k : ℂ) =
      (conj ((reversedPoly (n + 1) (monicOP μ (n + 1))).eval ζ) *
            (reversedPoly (n + 1) (monicOP μ (n + 1))).eval z -
          conj ((monicOP μ (n + 1)).eval ζ) * (monicOP μ (n + 1)).eval z) /
        (verblunskyProd μ (n + 1) : ℂ) := by
  induction n with
  | zero =>
    rw [christoffelDarboux_step hμ 0]
    simp
  | succ n ih => rw [christoffelDarboux_step hμ (n + 1), sum_range_succ, mul_add, ih]

/-! ## The reproducing property -/

/-- **The reproducing property.** For a finite nontrivial measure, the inner product with the
kernel `K = ∑_{k≤n} (conj (Φₖ(ζ)) / Pₖ) Φₖ` evaluates the polynomials of degree at most `n` at `ζ`:
`⟨K, Q⟩ = μ(circle) Q(ζ)`. -/
theorem polyInner_sum_monicOP_eq_mul_eval [IsFiniteMeasure μ] (hμ : IsNontrivial μ) {n : ℕ}
    {Q : ℂ[X]} (hQ : Q.natDegree ≤ n) (ζ : ℂ) :
    polyInner μ (∑ k ∈ range (n + 1),
        C (conj ((monicOP μ k).eval ζ) / (verblunskyProd μ k : ℂ)) * monicOP μ k) Q =
      μ.real Set.univ * Q.eval ζ := by
  induction n generalizing Q with
  | zero =>
    have h : polyInner μ 1 (C (Q.coeff 0)) = Q.coeff 0 * μ.real Set.univ := by
      simpa only [mul_one, polyInner_one_one] using polyInner_C_mul_right μ (Q.coeff 0) 1 1
    rw [eq_C_of_natDegree_le_zero hQ]
    simp [h, mul_comm]
  | succ n ih =>
    -- Split off the multiple of `Φₙ₊₁` with the same coefficient of order `n + 1`.
    set R := Q - C (Q.coeff (n + 1)) * monicOP μ (n + 1) with hR
    have hRdeg : R.natDegree ≤ n := by
      refine natDegree_le_pred (n := n + 1) ((natDegree_sub_le _ _).trans (max_le hQ
        ((natDegree_C_mul_le _ _).trans (natDegree_monicOP μ _).le))) ?_
      simp [hR]
    have hQR : Q = R + C (Q.coeff (n + 1)) * monicOP μ (n + 1) := by rw [hR, sub_add_cancel]
    have hKΦ : polyInner μ (∑ k ∈ range (n + 1),
        C (conj ((monicOP μ k).eval ζ) / (verblunskyProd μ k : ℂ)) * monicOP μ k)
        (monicOP μ (n + 1)) = 0 := by
      rw [polyInner_sum_left]
      exact sum_eq_zero fun k hk ↦ by
        rw [polyInner_C_mul_left, polyInner_monicOP_monicOP_eq_zero (mem_range.1 hk), mul_zero]
    have hΦR : polyInner μ (monicOP μ (n + 1)) R = 0 := by
      rw [← polyInner_conj_symm, polyInner_monicOP_eq_zero_of_degree_lt, map_zero]
      exact (degree_le_of_natDegree_le hRdeg).trans_lt (by exact_mod_cast n.lt_succ_self)
    have hP : (verblunskyProd μ (n + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (verblunskyProd_pos hμ (n + 1)).ne'
    rw [sum_range_succ, hQR, polyInner_add_left, polyInner_add_right, polyInner_add_right, ih hRdeg,
      polyInner_C_mul_right, hKΦ, polyInner_C_mul_left, hΦR, polyInner_C_mul_left,
      polyInner_C_mul_right, polyInner_monicOP_self hμ, eval_add, eval_mul, eval_C, map_div₀,
      Complex.conj_conj, Complex.conj_ofReal]
    push_cast
    field_simp
    ring

/-! ## The Christoffel function -/

/-- The Christoffel function of a measure `μ` on the unit circle: the infimum of `∫ |P|² dμ` over
the polynomials `P` of degree at most `n` with `P(ζ) = 1`. -/
def christoffel (μ : Measure Circle) (n : ℕ) (ζ : ℂ) : ℝ :=
  sInf {x | ∃ P : ℂ[X], P.natDegree ≤ n ∧ P.eval ζ = 1 ∧ x = ∫ z, ‖P.eval (z : ℂ)‖ ^ 2 ∂μ}

theorem christoffel_def (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    christoffel μ n ζ =
      sInf {x | ∃ P : ℂ[X], P.natDegree ≤ n ∧ P.eval ζ = 1 ∧
        x = ∫ z, ‖P.eval (z : ℂ)‖ ^ 2 ∂μ} := (rfl)

theorem christoffel_nonneg (μ : Measure Circle) (n : ℕ) (ζ : ℂ) : 0 ≤ christoffel μ n ζ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨P, -, -, rfl⟩
  exact integral_nonneg fun _ ↦ by positivity

/-- The Christoffel function is at most `∫ |P|² dμ` for every polynomial `P` of degree at most `n`
with `P(ζ) = 1`. -/
theorem christoffel_le (μ : Measure Circle) {n : ℕ} {ζ : ℂ} {P : ℂ[X]} (hP : P.natDegree ≤ n)
    (hζ : P.eval ζ = 1) : christoffel μ n ζ ≤ ∫ z, ‖P.eval (z : ℂ)‖ ^ 2 ∂μ := by
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, hζ, rfl⟩
  rintro _ ⟨Q, -, -, rfl⟩
  exact integral_nonneg fun _ ↦ by positivity

/-- For `n = 0` only the constant `1` competes, so the Christoffel function is the total mass, as a
real number. -/
@[simp]
theorem christoffel_zero (μ : Measure Circle) (ζ : ℂ) :
    christoffel μ 0 ζ = μ.real Set.univ := by
  have h : {x | ∃ P : ℂ[X], P.natDegree ≤ 0 ∧ P.eval ζ = 1 ∧
      x = ∫ z, ‖P.eval (z : ℂ)‖ ^ 2 ∂μ} = {μ.real Set.univ} := by
    ext x
    constructor
    · rintro ⟨P, hP, hζ, rfl⟩
      rw [eq_C_of_natDegree_le_zero hP] at hζ ⊢
      rw [eval_C] at hζ
      simp [hζ]
    · rintro rfl
      exact ⟨1, by simp, by simp, by simp⟩
  rw [christoffel_def, h, csInf_singleton]

/-- **The extremal problem of the Christoffel function.** For a nontrivial measure on the unit
circle, the least value of `∫ |P|² dμ` over the polynomials `P` of degree at most `n` with
`P(ζ) = 1` is `μ(circle) (∑_{k≤n} |Φₖ(ζ)|² / Pₖ)⁻¹`, where `Pₖ = ∏_{j<k} (1 - |αⱼ|²)`; in
particular it is attained. For a measure of infinite mass both sides are `0`. -/
theorem isLeast_integral_norm_sq_eval (hμ : IsNontrivial μ) (n : ℕ) (ζ : ℂ) :
    IsLeast {x | ∃ P : ℂ[X], P.natDegree ≤ n ∧ P.eval ζ = 1 ∧
        x = ∫ z, ‖P.eval (z : ℂ)‖ ^ 2 ∂μ}
      (μ.real Set.univ *
        (∑ k ∈ range (n + 1), ‖(monicOP μ k).eval ζ‖ ^ 2 / verblunskyProd μ k)⁻¹) := by
  by_cases hfin : IsFiniteMeasure μ
  swap
  · have h0 : μ.real Set.univ = 0 := by
      rw [measureReal_def, not_isFiniteMeasure_iff.1 hfin, ENNReal.toReal_top]
    rw [h0, zero_mul]
    refine ⟨⟨1, by simp, by simp, by simp [h0]⟩, ?_⟩
    rintro _ ⟨P, -, -, rfl⟩
    exact integral_nonneg fun _ ↦ by positivity
  set S := ∑ k ∈ range (n + 1), ‖(monicOP μ k).eval ζ‖ ^ 2 / verblunskyProd μ k with hS
  set K := ∑ k ∈ range (n + 1),
    C (conj ((monicOP μ k).eval ζ) / (verblunskyProd μ k : ℂ)) * monicOP μ k with hK
  have hS0 : S ≠ 0 := ne_of_gt <| sum_pos'
    (fun k _ ↦ div_nonneg (by positivity) (verblunskyProd_pos hμ k).le) ⟨0, by simp, by simp⟩
  have hKζ : K.eval ζ = S := by
    simp [hK, hS, eval_finsetSum, div_mul_eq_mul_div, Complex.conj_mul']
  have hKdeg : K.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_monicOP μ k).trans_le (mem_range_succ_iff.1 hk))
  -- The minimizer is `P₀ = K / K(ζ)`, and `⟨P₀, P⟩` is the same for all competing `P`.
  have hP₀ {P : ℂ[X]} (hP : P.natDegree ≤ n) (hζ : P.eval ζ = 1) :
      polyInner μ (C (S : ℂ)⁻¹ * K) P = ((μ.real Set.univ * S⁻¹ : ℝ) : ℂ) := by
    rw [polyInner_C_mul_left, hK, polyInner_sum_monicOP_eq_mul_eval hμ hP, hζ, mul_one,
      ← Complex.ofReal_inv, Complex.conj_ofReal, mul_comm, Complex.ofReal_mul]
  have hdeg₀ : (C (S : ℂ)⁻¹ * K).natDegree ≤ n := (natDegree_C_mul_le _ _).trans hKdeg
  have hζ₀ : (C (S : ℂ)⁻¹ * K).eval ζ = 1 := by
    rw [eval_mul, eval_C, hKζ, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hS0)]
  refine ⟨⟨_, hdeg₀, hζ₀, ?_⟩, ?_⟩
  · rw [← Complex.ofReal_inj, ← polyInner_self_eq_integral_norm_sq, hP₀ hdeg₀ hζ₀]
  · rintro _ ⟨P, hP, hζ, rfl⟩
    -- `0 ≤ ‖P - P₀‖² = ‖P‖² - ‖P₀‖²`
    have h := polyInner_self_nonneg μ (P - C (S : ℂ)⁻¹ * K)
    rw [polyInner_sub_left, polyInner_sub_right, polyInner_sub_right, hP₀ hP hζ, hP₀ hdeg₀ hζ₀,
      ← polyInner_conj_symm μ P (C (S : ℂ)⁻¹ * K), hP₀ hP hζ, Complex.conj_ofReal, sub_self,
      sub_zero, polyInner_self_eq_integral_norm_sq, ← Complex.ofReal_sub, Complex.ofReal_re] at h
    exact sub_nonneg.1 h

/-- **The Christoffel function is the reciprocal of the Christoffel-Darboux kernel on the
diagonal.** For a nontrivial measure on the unit circle and every complex `ζ`,
`christoffel μ n ζ = μ(circle) (∑_{k≤n} |Φₖ(ζ)|² / Pₖ)⁻¹`; for a probability measure the first
factor is `1`. -/
theorem christoffel_eq (μ : Measure Circle) (hμ : IsNontrivial μ) (n : ℕ) (ζ : ℂ) :
    christoffel μ n ζ = μ.real Set.univ *
      (∑ k ∈ range (n + 1), ‖(monicOP μ k).eval ζ‖ ^ 2 / verblunskyProd μ k)⁻¹ :=
  (isLeast_integral_norm_sq_eval hμ n ζ).csInf_eq

end TauCeti
