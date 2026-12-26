/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Recursion
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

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

* `TauCeti.kernelPoly μ n ζ`: the Christoffel-Darboux kernel of degree `n` at `ζ`, as a polynomial
  in `z`.
* `MeasureTheory.Measure.christoffel μ n ζ`: the Christoffel function.

## Main statements

* `MeasureTheory.Measure.christoffelDarboux`: the Christoffel-Darboux formula.
* `MeasureTheory.Measure.christoffelDarboux'`: the same kernel through `Φₙ` and `Φₙ*`.
* `TauCeti.polyInner_kernelPoly_eq_mul_eval`: the reproducing property of the kernel.
* `TauCeti.isLeast_integral_norm_sq_eval` and `MeasureTheory.Measure.christoffel_eq`:
  the least value of `∫ |P|² dμ` is `μ(circle) (∑_{k≤n} |Φₖ(ζ)|² / Pₖ)⁻¹`.
* `MeasureTheory.Measure.christoffel_pos`: the Christoffel function of a finite nontrivial measure
  is positive.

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
    rw [one_sub_mul_conj_eq_ofReal]
    exact Complex.ofReal_ne_zero.mpr
      (one_sub_sq_norm_pos_of_norm_lt_one (norm_verblunsky_lt_one hμ n)).ne'
  have hsucc : (verblunskyProd μ (n + 1) : ℂ) =
      verblunskyProd μ n * (1 - verblunsky μ n * conj (verblunsky μ n)) := by
    rw [verblunskyProd_succ, Complex.ofReal_mul, one_sub_mul_conj_eq_ofReal]
  rw [hsucc, reversedPoly_monicOP_succ hμ, monicOP_succ hμ]
  simp only [eval_sub, eval_mul, eval_C, eval_X, map_sub, map_mul, Complex.conj_conj]
  rw [← mul_div_assoc, ← add_div, div_eq_div_iff (mul_ne_zero hP hα) hP]
  ring

/-- **The Christoffel-Darboux formula.** For a nontrivial measure on the unit circle and all complex
`z`, `ζ`,
`(1 - conj ζ z) ∑_{k≤n} conj (Φₖ(ζ)) Φₖ(z) / Pₖ
  = (conj (Φₙ₊₁*(ζ)) Φₙ₊₁*(z) - conj (Φₙ₊₁(ζ)) Φₙ₊₁(z)) / Pₙ₊₁`, where `Φₖ = monicOP μ k`,
`Φₖ*` is the reversed polynomial and `Pₖ = ∏_{j<k} (1 - |αⱼ|²)`. -/
theorem _root_.MeasureTheory.Measure.christoffelDarboux (μ : Measure Circle) (hμ : IsNontrivial μ)
    (n : ℕ) (z ζ : ℂ) :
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

/-- **The Christoffel-Darboux formula at equal index.** For a nontrivial measure on the unit circle
and all complex `z`, `ζ`, the kernel of degree `n` is also given by `Φₙ` and `Φₙ*`:
`(1 - conj ζ z) ∑_{k≤n} conj (Φₖ(ζ)) Φₖ(z) / Pₖ
  = (conj (Φₙ*(ζ)) Φₙ*(z) - conj ζ z conj (Φₙ(ζ)) Φₙ(z)) / Pₙ`. -/
theorem _root_.MeasureTheory.Measure.christoffelDarboux' (μ : Measure Circle) (hμ : IsNontrivial μ)
    (n : ℕ) (z ζ : ℂ) :
    (1 - conj ζ * z) * ∑ k ∈ range (n + 1),
        conj ((monicOP μ k).eval ζ) * (monicOP μ k).eval z / (verblunskyProd μ k : ℂ) =
      (conj ((reversedPoly n (monicOP μ n)).eval ζ) * (reversedPoly n (monicOP μ n)).eval z -
          conj ζ * z * (conj ((monicOP μ n).eval ζ) * (monicOP μ n).eval z)) /
        (verblunskyProd μ n : ℂ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ, mul_add, μ.christoffelDarboux hμ]
    ring

/-! ## The kernel polynomial -/

/-- The Christoffel-Darboux kernel `∑_{k≤n} (conj (Φₖ(ζ)) / Pₖ) Φₖ` of degree `n` at `ζ`, as a
polynomial, where `Φₖ = monicOP μ k` and `Pₖ = ∏_{j<k} (1 - |αⱼ|²)`. -/
def kernelPoly (μ : Measure Circle) (n : ℕ) (ζ : ℂ) : ℂ[X] :=
  ∑ k ∈ range (n + 1), C (conj ((monicOP μ k).eval ζ) / (verblunskyProd μ k : ℂ)) * monicOP μ k

theorem kernelPoly_def (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    kernelPoly μ n ζ = ∑ k ∈ range (n + 1),
      C (conj ((monicOP μ k).eval ζ) / (verblunskyProd μ k : ℂ)) * monicOP μ k := (rfl)

@[simp]
theorem kernelPoly_zero (μ : Measure Circle) (ζ : ℂ) : kernelPoly μ 0 ζ = 1 := by
  simp [kernelPoly_def]

theorem kernelPoly_succ (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    kernelPoly μ (n + 1) ζ = kernelPoly μ n ζ +
      C (conj ((monicOP μ (n + 1)).eval ζ) / (verblunskyProd μ (n + 1) : ℂ)) *
        monicOP μ (n + 1) := by
  rw [kernelPoly_def, sum_range_succ, ← kernelPoly_def]

theorem natDegree_kernelPoly_le (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    (kernelPoly μ n ζ).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_monicOP μ k).trans_le (mem_range_succ_iff.1 hk))

/-- The value of the kernel polynomial at `z` is the sum in the Christoffel-Darboux formula. -/
theorem eval_kernelPoly (μ : Measure Circle) (n : ℕ) (ζ z : ℂ) :
    (kernelPoly μ n ζ).eval z = ∑ k ∈ range (n + 1),
      conj ((monicOP μ k).eval ζ) * (monicOP μ k).eval z / (verblunskyProd μ k : ℂ) := by
  simp [kernelPoly_def, eval_finsetSum, div_mul_eq_mul_div]

/-- The value of the kernel polynomial at `ζ` itself is the diagonal `∑_{k≤n} |Φₖ(ζ)|² / Pₖ`. -/
theorem eval_kernelPoly_self (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    (kernelPoly μ n ζ).eval ζ =
      ((∑ k ∈ range (n + 1), ‖(monicOP μ k).eval ζ‖ ^ 2 / verblunskyProd μ k : ℝ) : ℂ) := by
  simp [eval_kernelPoly, Complex.conj_mul']

/-- For a nontrivial measure, the diagonal `∑_{k≤n} |Φₖ(ζ)|² / Pₖ` of the Christoffel-Darboux kernel
is positive. -/
theorem sum_norm_sq_eval_monicOP_div_pos (hμ : IsNontrivial μ) (n : ℕ) (ζ : ℂ) :
    0 < ∑ k ∈ range (n + 1), ‖(monicOP μ k).eval ζ‖ ^ 2 / verblunskyProd μ k :=
  sum_pos' (fun k _ ↦ div_nonneg (by positivity) (verblunskyProd_pos hμ k).le)
    ⟨0, by simp, by simp⟩

/-- For a nontrivial measure, the kernel polynomial at `ζ` does not vanish at `ζ`. -/
theorem eval_kernelPoly_self_ne_zero (hμ : IsNontrivial μ) (n : ℕ) (ζ : ℂ) :
    (kernelPoly μ n ζ).eval ζ ≠ 0 := by
  rw [eval_kernelPoly_self]
  exact Complex.ofReal_ne_zero.2 (sum_norm_sq_eval_monicOP_div_pos hμ n ζ).ne'

/-! ## The reproducing property -/

/-- **The reproducing property.** For a finite nontrivial measure, the inner product with the
kernel `K = kernelPoly μ n ζ` evaluates the polynomials of degree at most `n` at `ζ`:
`⟨K, Q⟩ = μ(circle) Q(ζ)`. -/
theorem polyInner_kernelPoly_eq_mul_eval [IsFiniteMeasure μ] (hμ : IsNontrivial μ) {n : ℕ}
    {Q : ℂ[X]} (hQ : Q.natDegree ≤ n) (ζ : ℂ) :
    polyInner μ (kernelPoly μ n ζ) Q = μ.real Set.univ * Q.eval ζ := by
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
    have hKΦ : polyInner μ (kernelPoly μ n ζ) (monicOP μ (n + 1)) = 0 := by
      rw [kernelPoly_def, polyInner_sum_left]
      exact sum_eq_zero fun k hk ↦ by
        rw [polyInner_C_mul_left, polyInner_monicOP_monicOP_eq_zero (mem_range.1 hk), mul_zero]
    have hΦR : polyInner μ (monicOP μ (n + 1)) R = 0 := by
      rw [← polyInner_conj_symm, polyInner_monicOP_eq_zero_of_degree_lt, map_zero]
      exact (degree_le_of_natDegree_le hRdeg).trans_lt (by exact_mod_cast n.lt_succ_self)
    have hP : (verblunskyProd μ (n + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (verblunskyProd_pos hμ (n + 1)).ne'
    rw [kernelPoly_succ, hQR]
    simp only [polyInner_add_left, polyInner_add_right, polyInner_C_mul_left, polyInner_C_mul_right,
      ih hRdeg, hKΦ, hΦR, polyInner_monicOP_self hμ, eval_add, eval_mul, eval_C]
    simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    push_cast
    field_simp
    ring

end TauCeti

namespace MeasureTheory.Measure

/-! ## The Christoffel function -/

/-- The Christoffel function of a measure `μ` on the unit circle: the infimum of `∫ |P|² dμ` over
the polynomials `P` of degree at most `n` with `P(ζ) = 1`. -/
def christoffel (μ : Measure Circle) (n : ℕ) (ζ : ℂ) : ℝ :=
  sInf {x | ∃ P : ℂ[X], P.natDegree ≤ n ∧ P.eval ζ = 1 ∧ x = ∫ z, ‖P.eval (z : ℂ)‖ ^ 2 ∂μ}

theorem christoffel_def (μ : Measure Circle) (n : ℕ) (ζ : ℂ) :
    christoffel μ n ζ =
      sInf {x | ∃ P : ℂ[X], P.natDegree ≤ n ∧ P.eval ζ = 1 ∧
        x = ∫ z, ‖P.eval (z : ℂ)‖ ^ 2 ∂μ} := (rfl)

/-- A common lower bound for all admissible integrals bounds the Christoffel function below. -/
theorem le_christoffel (μ : Measure Circle) {n : ℕ} {ζ : ℂ} {a : ℝ}
    (h : ∀ P : ℂ[X], P.natDegree ≤ n → P.eval ζ = 1 → a ≤ ∫ z, ‖P.eval (z : ℂ)‖ ^ 2 ∂μ) :
    a ≤ μ.christoffel n ζ := by
  refine le_csInf ⟨_, 1, by simp, by simp, rfl⟩ ?_
  rintro _ ⟨P, hP, hζ, rfl⟩
  exact h P hP hζ

theorem christoffel_nonneg (μ : Measure Circle) (n : ℕ) (ζ : ℂ) : 0 ≤ christoffel μ n ζ := by
  exact μ.le_christoffel fun _ _ _ ↦ integral_nonneg fun _ ↦ by positivity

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

end MeasureTheory.Measure

namespace TauCeti

variable {μ : Measure Circle}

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
  set S := ∑ k ∈ range (n + 1), ‖(monicOP μ k).eval ζ‖ ^ 2 / verblunskyProd μ k
  set K := kernelPoly μ n ζ
  have hS0 : S ≠ 0 := (sum_norm_sq_eval_monicOP_div_pos hμ n ζ).ne'
  -- The minimizer is `P₀ = K / K(ζ)`, and `⟨P₀, P⟩` is the same for all competing `P`.
  have hP₀ {P : ℂ[X]} (hP : P.natDegree ≤ n) (hζ : P.eval ζ = 1) :
      polyInner μ (C (S : ℂ)⁻¹ * K) P = ((μ.real Set.univ * S⁻¹ : ℝ) : ℂ) := by
    simp only [K, polyInner_C_mul_left, polyInner_kernelPoly_eq_mul_eval hμ hP, hζ, mul_one]
    rw [← Complex.ofReal_inv, Complex.conj_ofReal, mul_comm, Complex.ofReal_mul]
  have hdeg₀ : (C (S : ℂ)⁻¹ * K).natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans (natDegree_kernelPoly_le μ n ζ)
  have hζ₀ : (C (S : ℂ)⁻¹ * K).eval ζ = 1 := by
    rw [eval_mul, eval_C, eval_kernelPoly_self, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hS0)]
  refine ⟨⟨_, hdeg₀, hζ₀, ?_⟩, ?_⟩
  · rw [← Complex.ofReal_inj, ← polyInner_self_eq_integral_norm_sq, hP₀ hdeg₀ hζ₀]
  · rintro _ ⟨P, hP, hζ, rfl⟩
    -- `0 ≤ ‖P - P₀‖² = ‖P‖² - ‖P₀‖²`
    have h := polyInner_self_nonneg μ (P - C (S : ℂ)⁻¹ * K)
    have hcross : polyInner μ P (C (S : ℂ)⁻¹ * K) = ((μ.real Set.univ * S⁻¹ : ℝ) : ℂ) := by
      rw [← polyInner_conj_symm, hP₀ hP hζ, Complex.conj_ofReal]
    simp only [polyInner_sub_left, polyInner_sub_right, hcross, hP₀ hP hζ, hP₀ hdeg₀ hζ₀,
      sub_self, sub_zero] at h
    simpa only [polyInner_self_eq_integral_norm_sq, ← Complex.ofReal_sub, Complex.ofReal_re,
      sub_nonneg] using h

/-- For a finite nontrivial measure on the unit circle, the Christoffel function is the reciprocal
of the diagonal of the orthonormal Christoffel-Darboux kernel. For a probability measure the mass
factor is `1`. For infinite mass both sides vanish since Lean assigns zero to the integral of the
nonintegrable constant `1` and `ENNReal.toReal ⊤ = 0`. -/
theorem _root_.MeasureTheory.Measure.christoffel_eq (μ : Measure Circle) (hμ : IsNontrivial μ)
    (n : ℕ) (ζ : ℂ) :
    μ.christoffel n ζ = μ.real Set.univ *
      (∑ k ∈ range (n + 1), ‖(monicOP μ k).eval ζ‖ ^ 2 / verblunskyProd μ k)⁻¹ :=
  (isLeast_integral_norm_sq_eval hμ n ζ).csInf_eq

/-- The Christoffel function of a finite nontrivial measure on the unit circle is positive. -/
theorem _root_.MeasureTheory.Measure.christoffel_pos (μ : Measure Circle) [IsFiniteMeasure μ]
    (hμ : IsNontrivial μ) (n : ℕ) (ζ : ℂ) : 0 < μ.christoffel n ζ := by
  have : NeZero μ := ⟨by rintro rfl; exact isNontrivial_iff.1 hμ ∅ (by simp)⟩
  rw [μ.christoffel_eq hμ]
  exact mul_pos measureReal_univ_pos (inv_pos.2 (sum_norm_sq_eval_monicOP_div_pos hμ n ζ))

end TauCeti
