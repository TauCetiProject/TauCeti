/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.KernelPolynomial

/-!
# Orthogonal polynomials of a measure with an added point mass: Uvarov's formula

Let `μ` be a measure on `ℝ` with finite moments and monic orthogonal polynomials
`p_n = monic μ n` of squared norms `h_n`, let `K_n` be its Christoffel–Darboux kernel, and let
`ν = μ + M δ_a` with `M ≥ 0` and `a` real. If the support of `μ` has more than `n` points, then

`monic ν (n + 1) = p_{n+1} - M p_{n+1}(a) / (1 + M K_n(a, a)) K_n(·, a)`,

where `K_n(·, a)` is the kernel polynomial `kernelPolynomial μ (monic μ) a n`, and the squared norm
of `monic ν (n + 1)` for `ν` is `h_{n+1} + M p_{n+1}(a)² / (1 + M K_n(a, a))`. If `μ` is an
orthogonality measure, then so is `ν`, for every `n` the formula holds, and the squared norm is
`h_{n+1} (1 + M K_{n+1}(a, a)) / (1 + M K_n(a, a))`.

Finitely many point masses are added by applying the result once for each of them. The member of
degree `0` is `1` for both measures (`monic_zero`).

## Main results

* `pairing_add_measure`, `pairing_smul_dirac`: the pairing of a sum of two measures, and of a
  weighted point mass.
* `IsOrthogonalityMeasure.add`: the sum of an orthogonality measure and a measure with finite
  moments is an orthogonality measure.
* `monic_add_smul_dirac`: Uvarov's formula, for a measure with finite moments whose support has more
  than `n` points.
* `normSq_monic_add_smul_dirac`: the squared norms, under the same hypotheses.
* `monic_add_dirac`: for an orthogonality measure, the three statements together, with the squared
  norms in quotient form.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, (2.9.3)–(2.9.6), p. 44.
-/

public section

open MeasureTheory Polynomial
open scoped ENNReal NNReal

namespace TauCeti.OrthogonalPolynomials

variable {μ ν : Measure ℝ} {p q : ℝ[X]} {n : ℕ}

/-! ### Sums of measures and point masses -/

/-- The pairing of `μ + ν` is the sum of the pairings of `μ` and of `ν`, at two polynomials whose
product is integrable for both measures. -/
theorem pairing_add_measure (hμ : Integrable (fun x ↦ p.eval x * q.eval x) μ)
    (hν : Integrable (fun x ↦ p.eval x * q.eval x) ν) :
    pairing (μ + ν) p q = pairing μ p q + pairing ν p q := by
  simp only [pairing_def, integral_add_measure hμ hν]

/-- The pairing of the weighted point mass `c δ_a` is `c p(a) q(a)`; for `c = ∞` it is the junk
value `0`. -/
@[simp]
theorem pairing_smul_dirac (c : ℝ≥0∞) (a : ℝ) (p q : ℝ[X]) :
    pairing (c • Measure.dirac a) p q = c.toReal * (p.eval a * q.eval a) := by
  rw [pairing_def, integral_smul_measure, integral_dirac, smul_eq_mul]

/-- The sum of an orthogonality measure and a measure with finite moments is an orthogonality
measure. -/
theorem IsOrthogonalityMeasure.add (hμ : IsOrthogonalityMeasure μ)
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) : IsOrthogonalityMeasure (μ + ν) where
  integrable_pow k := (hμ.integrable_pow k).add_measure (hν k)
  support_infinite := by
    rw [Measure.support_add]
    exact hμ.support_infinite.mono Set.subset_union_left

/-- The weighted point mass `M δ_a` has finite moments. -/
private theorem integrable_pow_smul_dirac (M : ℝ≥0) (a : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) ((M : ℝ≥0∞) • Measure.dirac a) :=
  (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top

/-! ### Uvarov's formula -/

/-- The denominator `1 + M K_n(a, a)` of Uvarov's formula is positive. -/
private theorem one_add_mul_cdKernel_self_pos (a : ℝ) (M : ℝ≥0) (μ : Measure ℝ) (n : ℕ) :
    0 < 1 + (M : ℝ) * cdKernel μ (monic μ) n a a :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg M.coe_nonneg (cdKernel_self_nonneg μ _ n a))

/-- The kernel polynomial `K_n(·, a)` of the monic system has degree less than `n + 1`. -/
private theorem natDegree_kernelPolynomial_monic_lt (a : ℝ) (μ : Measure ℝ) (n : ℕ) :
    (kernelPolynomial μ (monic μ) a n).natDegree < n + 1 :=
  Nat.lt_succ_of_le (natDegree_kernelPolynomial_le μ (fun ℓ _ ↦ (natDegree_monic μ ℓ).le) a)

/-- The value at `a` of the right-hand side of Uvarov's formula is
`p_{n+1}(a) / (1 + M K_n(a, a))`. -/
private theorem eval_monic_sub_kernelPolynomial (a : ℝ) (M : ℝ≥0) (μ : Measure ℝ) (n : ℕ) :
    (monic μ (n + 1) - C (M * (monic μ (n + 1)).eval a / (1 + M * cdKernel μ (monic μ) n a a)) *
        kernelPolynomial μ (monic μ) a n).eval a =
      (monic μ (n + 1)).eval a / (1 + M * cdKernel μ (monic μ) n a a) := by
  have hK := (one_add_mul_cdKernel_self_pos a M μ n).ne'
  rw [eval_sub, eval_mul, eval_C, eval_kernelPolynomial]
  field_simp
  ring

section PointMass

variable (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) (a : ℝ) (M : ℝ≥0)
include hint

/-- The pairing of `μ + M δ_a` is `⟨p, q⟩ + M p(a) q(a)`. -/
private theorem pairing_add_smul_dirac (p q : ℝ[X]) :
    pairing (μ + (M : ℝ≥0∞) • Measure.dirac a) p q =
      pairing μ p q + M * (p.eval a * q.eval a) := by
  rw [pairing_add_measure (integrable_eval_mul_eval hint p q)
    (integrable_eval_mul_eval (integrable_pow_smul_dirac M a) p q), pairing_smul_dirac,
    ENNReal.coe_toReal]

/-- **Uvarov's formula.** Let `μ` be a measure with finite moments whose support has more than `n`
points, and let `ν = μ + M δ_a` with `M ≥ 0`. With `p = monic μ (n + 1)` and the Christoffel–Darboux
kernel `K_n` of `μ`, `monic ν (n + 1) = p - M p(a) / (1 + M K_n(a, a)) K_n(·, a)`. -/
theorem monic_add_smul_dirac (hn : (n : ℕ∞) < μ.support.encard) :
    monic (μ + (M : ℝ≥0∞) • Measure.dirac a) (n + 1) = monic μ (n + 1) -
      C (M * (monic μ (n + 1)).eval a / (1 + M * cdKernel μ (monic μ) n a a)) *
        kernelPolynomial μ (monic μ) a n := by
  have hdeg : (C (M * (monic μ (n + 1)).eval a / (1 + M * cdKernel μ (monic μ) n a a)) *
      kernelPolynomial μ (monic μ) a n).natDegree < (monic μ (n + 1)).natDegree := by
    rw [natDegree_monic]
    exact (natDegree_C_mul_le _ _).trans_lt (natDegree_kernelPolynomial_monic_lt a μ n)
  refine (eq_monic (fun k ↦ (hint k).add_measure (integrable_pow_smul_dirac M a k)) ?_
    ((monic_monic μ (n + 1)).sub_of_left (degree_lt_degree hdeg)) ?_ fun q hq ↦ ?_).symm
  · rw [Measure.support_add]
    exact_mod_cast (Order.add_one_le_of_lt hn).trans (Set.encard_le_encard Set.subset_union_left)
  · rw [natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_monic]
  · have hqn : q.natDegree ≤ n := Nat.le_of_lt_succ hq
    rw [pairing_add_smul_dirac hint, eval_monic_sub_kernelPolynomial, pairing_sub_left hint,
      pairing_monic_eq_zero hint hq, pairing_C_mul_left, pairing_comm μ _ q,
      pairing_kernelPolynomial_of_natDegree_le_of_lt_encard hint (isOrthogonal_monic hint) hqn
        ((Nat.cast_le.2 hqn).trans_lt hn)]
    ring

/-- **The squared norms in Uvarov's formula.** Let `μ` be a measure with finite moments whose
support has more than `n` points, and let `ν = μ + M δ_a` with `M ≥ 0`. With `p = monic μ (n + 1)`,
its squared norm `h` for `μ`, and the Christoffel–Darboux kernel `K_n` of `μ`, the squared norm of
`monic ν (n + 1)` for `ν` is `h + M p(a)² / (1 + M K_n(a, a))`. -/
theorem normSq_monic_add_smul_dirac (hn : (n : ℕ∞) < μ.support.encard) :
    normSq (μ + (M : ℝ≥0∞) • Measure.dirac a) (monic (μ + (M : ℝ≥0∞) • Measure.dirac a)) (n + 1) =
      normSq μ (monic μ) (n + 1) +
        M * (monic μ (n + 1)).eval a ^ 2 / (1 + M * cdKernel μ (monic μ) n a a) := by
  have hdeg := natDegree_kernelPolynomial_monic_lt a μ n
  have hintν (k : ℕ) := (hint k).add_measure (integrable_pow_smul_dirac M a k)
  have hU := monic_add_smul_dirac hint a M hn
  -- the kernel polynomial has degree at most `n`, so it is orthogonal to `monic ν (n + 1)` for `ν`
  -- and to `monic μ (n + 1)` for `μ`
  rw [normSq_def]
  nth_rewrite 2 [hU]
  rw [pairing_sub_right hintν, pairing_C_mul_right, pairing_monic_eq_zero hintν hdeg, mul_zero,
    sub_zero, hU, pairing_add_smul_dirac hint, eval_monic_sub_kernelPolynomial,
    pairing_sub_left hint, pairing_C_mul_left, pairing_comm μ (kernelPolynomial μ _ a n),
    pairing_monic_eq_zero hint hdeg, ← normSq_def]
  ring

end PointMass

/-- **Uvarov's formula for an orthogonality measure.** Let `μ` be an orthogonality measure with
monic orthogonal polynomials `p_n`, squared norms `h_n` and Christoffel–Darboux kernels `K_n`, and
let `ν = μ + M δ_a` with `M ≥ 0`. Then `ν` is an orthogonality measure, its monic orthogonal
polynomial of degree `n + 1` is `p_{n+1} - M p_{n+1}(a) / (1 + M K_n(a, a)) K_n(·, a)`, and the
squared norm of that polynomial is
`h_{n+1} (1 + M K_{n+1}(a, a)) / (1 + M K_n(a, a))`. -/
theorem monic_add_dirac (hμ : IsOrthogonalityMeasure μ) (a : ℝ) (M : ℝ≥0) (n : ℕ) :
    let ν := μ + (M : ℝ≥0∞) • Measure.dirac a
    IsOrthogonalityMeasure ν ∧
      monic ν (n + 1) = monic μ (n + 1) -
        C ((M : ℝ) * (monic μ (n + 1)).eval a / (1 + M * cdKernel μ (monic μ) n a a)) *
          kernelPolynomial μ (monic μ) a n ∧
      normSq ν (monic ν) (n + 1) = normSq μ (monic μ) (n + 1) *
        (1 + M * cdKernel μ (monic μ) (n + 1) a a) / (1 + M * cdKernel μ (monic μ) n a a) := by
  have hn : (n : ℕ∞) < μ.support.encard := by simp [hμ.encard_support]
  refine ⟨hμ.add (integrable_pow_smul_dirac M a), monic_add_smul_dirac hμ.integrable_pow a M hn, ?_⟩
  have hK := (one_add_mul_cdKernel_self_pos a M μ n).ne'
  have hh := (hμ.normSq_pos (p := monic μ) (monic_ne_zero μ (n + 1))).ne'
  rw [normSq_monic_add_smul_dirac hμ.integrable_pow a M hn, cdKernel_succ]
  field_simp
  ring

end TauCeti.OrthogonalPolynomials
