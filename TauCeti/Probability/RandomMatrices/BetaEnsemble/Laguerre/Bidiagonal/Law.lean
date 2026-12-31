/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Bidiagonal
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Tridiagonal.Law
import TauCeti.Analysis.Matrix.Eigenvalues.PosDef
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.Probability.Distributions.Chi.Scaling
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Normalization
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Normalization
import TauCeti.Topology.Order.FiniteFamily

/-!
# The Dumitriu–Edelman theorem for the bidiagonal model

Let `β > 0`, `α > -1` and `r > 0`, and let `B` be the random lower bidiagonal matrix of size `n`
whose entries are independent, with the laws of `χ_{2 (α + 1) + β (n - 1)}, …, χ_{2 (α + 1) + β},
χ_{2 (α + 1)}` on the diagonal and of `χ_{β (n - 1)}, …, χ_{2 β}, χ_β` below it, all divided by
`√(2r)`. Dumitriu and Edelman proved that the decreasing eigenvalues of `B Bᵀ` are independent of
its spectral weights, the squares of the first coordinates of its unit eigenvectors, that they have
the law of the decreasing rearrangement of the beta ensemble with density proportional to

`∏ᵢ 1_{xᵢ > 0} xᵢ ^ α exp (-r xᵢ) ∏_{i<j} |xᵢ - xⱼ| ^ β`,

and that the weights have the Dirichlet law with all parameters `β / 2`. For `r = 1 / 2` this is the
normalization of Dumitriu and Edelman; `r = β / 2` gives the Laguerre beta ensemble, see
`TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Bidiagonal.Eigenvalues`.

## Strategy

The matrix `B Bᵀ` is symmetric and tridiagonal, and its law is compared with that of the random
tridiagonal matrix `T` with the entry law `TauCeti.Probability.tridiagonalEntryLaw β r n`, for which
`TauCeti.Probability.map_orderedEigenvalues_tridiagonalWeight` gives the joint law of the
eigenvalues and the weights.

* The law of `B Bᵀ` has a density with respect to the law of `T`, which is a constant multiple of
  `1_{T > 0} (det T) ^ α exp (-r tr T + (r / 2) tr T²)`. The proof is by induction on the size. If
  `(x, y)` is the first pair of entries of `B`, then `x²` and `x y` are the first entries of
  `B Bᵀ`, and the rest of `B Bᵀ` is the Gram matrix of the rest of `B` with `y²` added to its corner
  entry. So the induction is about the matrices `B Bᵀ + c e₀ e₀ᵀ` for all `c` at once, with first
  entries `a = x² + c` and `b = x y`. The square of a chi variable has a Gamma law, and the chi law
  without its Gaussian factor is homogeneous, which gives the density of `(a, b)`. The added term
  `y² = b² / (a - c)` is exactly what one step of Gaussian elimination subtracts again, so the
  positivity and the determinant of the whole matrix follow the same recursion.
* This density is a function of the eigenvalues `x` of `T` alone, namely the constant multiple of
  `∏ᵢ 1_{xᵢ > 0} xᵢ ^ α exp (-r xᵢ + (r / 2) xᵢ²)`. Passing from `T` to `B Bᵀ` therefore changes
  neither the independence of the weights nor their law, and it replaces the one-particle weight
  `exp (-(r / 2) t²)` of the eigenvalues by `1_{t > 0} t ^ α exp (-r t)`. No constant has to be
  computed, since all the laws have total mass one.

## Main definitions

* `TauCeti.Probability.bidiagonalEntryLaw`: the law of the entries of `B`.

## Main results

* `TauCeti.Probability.map_orderedEigenvalues_rowGram_bidiagonalModel_tridiagonalWeight`:
  **the Dumitriu–Edelman theorem for the bidiagonal model**, the joint law of the eigenvalues and
  the weights of `B Bᵀ`.
* `TauCeti.Probability.map_orderedEigenvalues_rowGram_bidiagonalModel`,
  `TauCeti.Probability.map_tridiagonalWeight_bidiagonalGramEntries`: the two marginals. The law of
  the eigenvalues is also found for `β = 0`, where the matrix is diagonal.
* `TauCeti.Probability.map_comp_orderedEigenvalues_rowGram_bidiagonalModel`: symmetric statistics of
  the eigenvalues have the law of the same statistics of the beta ensemble.
* `TauCeti.Probability.exists_map_bidiagonalGramEntries_eq_smul_withDensity`,
  `TauCeti.Probability.quasiMeasurePreserving_bidiagonalGramEntries`: the density of the law of
  `B Bᵀ` with respect to the law of `T`, and the transfer of almost sure statements.
* `TauCeti.Probability.ae_injective_orderedEigenvalues_rowGram_bidiagonalModel`: the eigenvalues are
  almost surely simple.
* `TauCeti.Probability.measurePreserving_finCons_bidiagonalEntryLaw`: the entry law is the image of
  the product of two `chiMeasure` factors, for the first pair of entries, and the entry law of the
  next smaller size.
* `TauCeti.Probability.lintegral_bidiagonalEntryLaw_succ`: integrals against the entry law as
  iterated integrals over the first pair of entries and the others.

## References

* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010), §3.10.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §4.5.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory selfAdjoint
open scoped ENNReal

namespace TauCeti.Probability

variable {n : ℕ} {β α r : ℝ}

/-! ### The law of the entries -/

/-- The law of the parameters `((x₀, y₀), …, (xₙ₋₁, yₙ₋₁))` of the Dumitriu–Edelman bidiagonal
matrix of size `n`, for `β ≥ 0`, `α ≥ -1` and `r > 0`: all coordinates are independent, `xₖ` is a
chi variable with `2 (α + 1) + β (n - 1 - k)` degrees of freedom and `yₖ` is a chi variable with
`β (n - 1 - k)` degrees of freedom, both divided by `√(2r)`. The last coordinate `yₙ₋₁`, which
`TauCeti.bidiagonalModel` does not use, is zero.

The definition accepts all real `β`, `α` and `r`. It gives the zero measure for `r ≤ 0` in positive
size (`TauCeti.Probability.bidiagonalEntryLaw_of_nonpos`), and also where a chi law has negative
degree: for `β < 0` in size at least two (`TauCeti.Probability.bidiagonalEntryLaw_of_neg`), and for
`α < -1` in positive size (`TauCeti.Probability.bidiagonalEntryLaw_of_lt_neg_one`). -/
def bidiagonalEntryLaw (β α r : ℝ) (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun k ↦ (chiMeasure (2 * (α + 1) + β * ((n : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹).prod
    (chiMeasure (β * ((n : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹)

/-- Defining formula for `TauCeti.Probability.bidiagonalEntryLaw`. -/
theorem bidiagonalEntryLaw_def (β α r : ℝ) (n : ℕ) :
    bidiagonalEntryLaw β α r n = Measure.pi fun k : Fin n ↦
      (chiMeasure (2 * (α + 1) + β * ((n : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹).prod
        (chiMeasure (β * ((n : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹) :=
  (rfl)

/-- The law of the entries is a probability measure for `β ≥ 0`, `α ≥ -1` and `r > 0`. -/
theorem isProbabilityMeasure_bidiagonalEntryLaw (hβ : 0 ≤ β) (hα : -1 ≤ α) (hr : 0 < r) (n : ℕ) :
    IsProbabilityMeasure (bidiagonalEntryLaw β α r n) := by
  have hs : 0 < (√(2 * r))⁻¹ := by positivity
  have hk (k : Fin n) : 0 ≤ β * ((n : ℝ) - 1 - (k : ℕ)) := by
    have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    exact mul_nonneg hβ (by linarith)
  have (k : Fin n) := isProbabilityMeasure_chiMeasure (hk k) hs
  have (k : Fin n) := isProbabilityMeasure_chiMeasure
    (add_nonneg (by linarith : 0 ≤ 2 * (α + 1)) (hk k)) hs
  rw [bidiagonalEntryLaw]
  infer_instance

/-- The law of the entries is a finite measure for all parameters. -/
instance isFiniteMeasure_bidiagonalEntryLaw (β α r : ℝ) (n : ℕ) :
    IsFiniteMeasure (bidiagonalEntryLaw β α r n) := by
  rw [bidiagonalEntryLaw]
  infer_instance

/-- In size zero, the law of the entries is the point mass at the empty sequence. -/
@[simp]
theorem bidiagonalEntryLaw_zero_size (β α r : ℝ) :
    bidiagonalEntryLaw β α r 0 = Measure.dirac 0 :=
  Measure.pi_of_empty _ 0

/-- For `r ≤ 0` the scale of the `chiMeasure` factors is zero, and so is the entry law in positive
size. -/
@[simp]
theorem bidiagonalEntryLaw_of_nonpos (β α : ℝ) (hr : r ≤ 0) (n : ℕ) :
    bidiagonalEntryLaw β α r (n + 1) = 0 :=
  Measure.pi_eq_zero_of_eq_zero (k := 0)
    (by rw [chiMeasure_inv_sqrt_of_nonpos (by linarith), Measure.zero_prod])

/-- For `β < 0` the `chiMeasure` factor of the first subdiagonal entry has negative degree, so it is
zero, and so is the entry law in size at least two. -/
@[simp]
theorem bidiagonalEntryLaw_of_neg (hβ : β < 0) (α r : ℝ) (n : ℕ) :
    bidiagonalEntryLaw β α r (n + 2) = 0 :=
  Measure.pi_eq_zero_of_eq_zero (k := 0) (by
    have hk : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) - 1 - ((0 : Fin (n + 2)) : ℕ) := by
      rw [Fin.val_zero, Nat.cast_zero, sub_zero, sub_pos]
      exact_mod_cast (by omega : 1 < n + 2)
    rw [chiMeasure_of_neg (mul_neg_of_neg_of_pos hβ hk), Measure.prod_zero])

/-- For `α < -1` the `chiMeasure` factor of the last diagonal entry has negative degree, so it is
zero, and so is the entry law in positive size. -/
@[simp]
theorem bidiagonalEntryLaw_of_lt_neg_one (β : ℝ) (hα : α < -1) (r : ℝ) (n : ℕ) :
    bidiagonalEntryLaw β α r (n + 1) = 0 :=
  Measure.pi_eq_zero_of_eq_zero (k := Fin.last n) (by
    rw [chiMeasure_of_neg (k := 2 * (α + 1) + _) (by simp; linarith), Measure.zero_prod])

/-- **Decomposition of the entry law along the first column.** The first pair of entries is the
first column of the lower bidiagonal matrix. For all real `β`, `α` and `r`, prepending this pair
maps the product of the measures `chiMeasure (2 (α + 1) + β n) (√(2r))⁻¹` and
`chiMeasure (β n) (√(2r))⁻¹` and the entry law of size `n` to the entry law of size `n + 1`.

For `β ≥ 0`, `α ≥ -1` and `r > 0` these are probability measures
(`TauCeti.Probability.isProbabilityMeasure_bidiagonalEntryLaw`), and the first two are the laws of
chi variables with `2 (α + 1) + β n` and `β n` degrees of freedom, divided by `√(2r)`. Then the
statement says that the two entries of the first column and the other entries are independent, and
that the others have the entry law of the next smaller size. A `chiMeasure` factor of nonpositive
scale or negative degree is the zero measure. -/
theorem measurePreserving_finCons_bidiagonalEntryLaw (β α r : ℝ) (n : ℕ) :
    MeasurePreserving
      (fun z : (ℝ × ℝ) × (Fin n → ℝ × ℝ) ↦ (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ × ℝ))
      (((chiMeasure (2 * (α + 1) + β * n) (√(2 * r))⁻¹).prod
        (chiMeasure (β * n) (√(2 * r))⁻¹)).prod (bidiagonalEntryLaw β α r n))
      (bidiagonalEntryLaw β α r (n + 1)) := by
  have h := Measure.measurePreserving_finCons_succ fun k : Fin (n + 1) ↦
    (chiMeasure (2 * (α + 1) + β * (((n + 1 : ℕ) : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹).prod
      (chiMeasure (β * (((n + 1 : ℕ) : ℝ) - 1 - (k : ℕ))) (√(2 * r))⁻¹)
  simpa only [bidiagonalEntryLaw, Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, sub_zero, add_sub_cancel_right, sub_add_eq_sub_sub_swap] using h

/-- Integration against the entry law, with the first pair of entries integrated last, for all real
`β`, `α` and `r`. -/
theorem lintegral_bidiagonalEntryLaw_succ (β α r : ℝ) {F : (Fin (n + 1) → ℝ × ℝ) → ℝ≥0∞}
    (hF : AEMeasurable F (bidiagonalEntryLaw β α r (n + 1))) :
    ∫⁻ q, F q ∂bidiagonalEntryLaw β α r (n + 1) =
      ∫⁻ x, ∫⁻ y, ∫⁻ q, F (Fin.cons (x, y) q) ∂bidiagonalEntryLaw β α r n
        ∂chiMeasure (β * n) (√(2 * r))⁻¹ ∂chiMeasure (2 * (α + 1) + β * n) (√(2 * r))⁻¹ :=
  ((measurePreserving_finCons_bidiagonalEntryLaw β α r n).lintegral_lintegral_lintegral_comp
    hF).symm

/-! ### The first column of the matrix and the first row of its Gram matrix -/

/-- For a fixed diagonal entry `x > 0`, the substitution `b = x y` in the law of the subdiagonal
entry. -/
private theorem lintegral_corner_snd (r m c : ℝ) (H : ℝ × ℝ × ℝ → ℝ≥0∞) {x : ℝ}
    (hx : 0 < x) :
    ∫⁻ y, H (x ^ 2 + c, x * y, y ^ 2) ∂chiMeasure m (√(2 * r))⁻¹ =
      ENNReal.ofReal ((x ^ 2) ^ (-(m / 2))) * ∫⁻ b, ENNReal.ofReal
        (Real.exp (r * b ^ 2 - r * (b ^ 2 / x ^ 2))) * H (x ^ 2 + c, b, b ^ 2 / x ^ 2)
          ∂chiMeasure m (√(2 * r))⁻¹ := by
  rcases le_or_gt r 0 with hr | hr
  · simp only [chiMeasure_inv_sqrt_of_nonpos (by linarith : 2 * r ≤ 0), lintegral_zero_measure,
      mul_zero]
  have hdiv (y : ℝ) : y ^ 2 / (2 * (√(2 * r))⁻¹ ^ 2) = r * y ^ 2 := by
    rw [div_eq_mul_one_div, Real.one_div_mul_inv_sqrt_mul_sq two_ne_zero (by positivity), mul_comm]
  have h := lintegral_exp_sq_mul_comp_const_mul_chiMeasure hx m (√(2 * r))⁻¹ fun b ↦
    ENNReal.ofReal (Real.exp (-(r * (b ^ 2 / x ^ 2)))) * H (x ^ 2 + c, b, b ^ 2 / x ^ 2)
  have hxy (y : ℝ) : (x * y) ^ 2 / x ^ 2 = y ^ 2 := by field_simp
  simp only [hdiv, hxy, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul, ← sub_eq_add_neg] at h
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 3
  push_cast
  ring

/-- The contribution of the first step of the elimination to the weight
`1_{T > 0} (det T) ^ α exp (-r tr T)` of a tridiagonal matrix `T` with first diagonal entry `t` and
first off-diagonal entry `b`: the pivot `t` contributes a factor to the determinant, and
`t + b² / t` is the difference between the trace of `T` and the trace of its Schur complement. -/
private def cornerWeight (α r : ℝ) (t b : ℝ) : ℝ≥0∞ :=
  if 0 < t then ENNReal.ofReal (t ^ α * Real.exp (-(r * (t + b ^ 2 / t)))) else 0

private theorem cornerWeight_ne_top (α r t b : ℝ) : cornerWeight α r t b ≠ ∞ := by
  rw [cornerWeight]
  split_ifs
  exacts [ENNReal.ofReal_ne_top, ENNReal.zero_ne_top]

/-- The factor `exp ((r / 2) tr T²)` for the tridiagonal matrix `T` with the parameters `p`, when
the last off-diagonal parameter vanishes. It removes the Gaussian factor of the entry law of the
tridiagonal model. -/
private def quadWeight (r : ℝ) (p : Fin n → ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (r / 2 * ∑ k, ((p k).1 ^ 2 + 2 * (p k).2 ^ 2)))

/-- The densities of the first pair of entries: the Gamma density of `t = x²`, with the factors that
come from the substitution `b = x y`, is a constant times the Gaussian density of the first diagonal
entry `a` of the tridiagonal model times the contributions of `(t, b)` and `(a, b)` to the weights
`cornerWeight` and `quadWeight`. The constant does not depend on `a`, `t` and `b`. -/
private theorem exists_gammaPDF_mul_eq (α m : ℝ) (hr : 0 < r) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ a t b : ℝ, 0 < t →
      gammaPDF ((2 * (α + 1) + m) / 2) r t * ENNReal.ofReal (t ^ (-(m / 2))) *
          ENNReal.ofReal (Real.exp (r * b ^ 2 - r * (b ^ 2 / t))) =
        K * gaussianPDF 0 r⁻¹.toNNReal a * (cornerWeight α r t b *
          ENNReal.ofReal (Real.exp (r / 2 * (a ^ 2 + 2 * b ^ 2)))) := by
  set κ := (2 * (α + 1) + m) / 2
  set g : ℝ := (√(2 * Real.pi))⁻¹ * √r with hg
  have hg₀ : 0 < g := by positivity
  refine ⟨ENNReal.ofReal (r ^ κ / Real.Gamma κ) * ENNReal.ofReal g⁻¹,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun a t b ht ↦ ?_⟩
  have hpow : t ^ (κ - 1) * t ^ (-(m / 2)) = t ^ α := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hexp : Real.exp (-(r * t)) * Real.exp (r * b ^ 2 - r * (b ^ 2 / t)) =
      Real.exp (-(r * (a - 0) ^ 2) / 2) * (Real.exp (-(r * (t + b ^ 2 / t))) *
        Real.exp (r / 2 * (a ^ 2 + 2 * b ^ 2))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [cornerWeight, ite_eq_left ht, gaussianPDF, gaussianPDFReal_toNNReal_inv, ← hg,
    gammaPDF_of_nonneg ht.le, mul_assoc (r ^ κ / _), ENNReal.ofReal_mul' (by positivity)]
  simp only [mul_assoc]
  congr 1
  simp only [← mul_assoc]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  linear_combination Real.exp (-(r * t)) * Real.exp (r * b ^ 2 - r * (b ^ 2 / t)) * hpow +
    t ^ α * hexp - Real.exp (-(r * (a - 0) ^ 2) / 2) * t ^ α * Real.exp (-(r * (t + b ^ 2 / t))) *
      Real.exp (r / 2 * (a ^ 2 + 2 * b ^ 2)) * inv_mul_cancel₀ hg₀.ne'

/-- **The first step.** If `(x, y)` is the first column of the bidiagonal matrix `B`, its first
diagonal and subdiagonal entries, then the first row of `B Bᵀ + c e₀ e₀ᵀ` has the entries
`(x² + c, x y)`. This pair has a density with respect to the law of the first diagonal and
off-diagonal entries `(a, b)` of the tridiagonal model, and `y²` is `b² / (a - c)`. The constant
does not depend on `c`. -/
private theorem exists_lintegral_corner (hα : -1 < α) (r m : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (c : ℝ) (H : ℝ × ℝ × ℝ → ℝ≥0∞), Measurable H →
      ∫⁻ x, ∫⁻ y, H (x ^ 2 + c, x * y, y ^ 2) ∂chiMeasure m (√(2 * r))⁻¹
          ∂chiMeasure (2 * (α + 1) + m) (√(2 * r))⁻¹ =
        K * ∫⁻ a, ∫⁻ b, cornerWeight α r (a - c) b *
          ENNReal.ofReal (Real.exp (r / 2 * (a ^ 2 + 2 * b ^ 2))) *
            H (a, b, b ^ 2 / (a - c)) ∂chiMeasure m (√(2 * r))⁻¹ ∂gaussianReal 0 r⁻¹.toNNReal := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, ENNReal.zero_ne_top, fun c H _ ↦ by
      simp only [chiMeasure_inv_sqrt_of_nonpos (by linarith : 2 * r ≤ 0), lintegral_zero_measure,
        zero_mul]⟩
  rcases lt_or_ge m 0 with hm | hm
  · exact ⟨0, ENNReal.zero_ne_top, fun c H _ ↦ by simp [chiMeasure_of_neg hm]⟩
  set χ := chiMeasure m (√(2 * r))⁻¹
  set κ := (2 * (α + 1) + m) / 2
  have hs : 0 < (√(2 * r))⁻¹ := by positivity
  obtain ⟨K, hK, hdens⟩ := exists_gammaPDF_mul_eq α m hr
  refine ⟨K, hK, fun c H hH ↦ ?_⟩
  -- The integral over `y`, after the substitution `b = x y`, as a function of `t = x²`.
  set Φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-(m / 2))) * ∫⁻ b, ENNReal.ofReal
    (Real.exp (r * b ^ 2 - r * (b ^ 2 / t))) * H (t + c, b, b ^ 2 / t) ∂χ
  have hΦ : Measurable Φ := by
    refine Measurable.mul (by fun_prop) (Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (r * z.2 ^ 2 - r * (z.2 ^ 2 / z.1))) *
        H (z.1 + c, z.2, z.2 ^ 2 / z.1)) ?_)
    fun_prop
  calc _ = ∫⁻ x, Φ (x ^ 2) ∂chiMeasure (2 * (α + 1) + m) (√(2 * r))⁻¹ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_pos_chiMeasure (by linarith : 0 < 2 * (α + 1) + m)] with x hx
        exact lintegral_corner_snd r m c H hx
    _ = ∫⁻ t in Set.Ioi 0, gammaPDF κ r t * Φ t := by
        rw [← lintegral_map hΦ (by fun_prop), chiMeasure_map_sq_eq_gammaMeasure (by linarith) hs,
          Real.one_div_mul_inv_sqrt_mul_sq two_ne_zero (by positivity),
          gammaMeasure_eq_withDensity_restrict_Ioi,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF _ _) hΦ]
        rfl
    _ = ∫⁻ a, (Set.Ioi 0).indicator (fun t ↦ gammaPDF κ r t * Φ t) (a - c) := by
        rw [lintegral_sub_right_eq_self, lintegral_indicator measurableSet_Ioi]
    _ = _ := by
        rw [gaussianReal_of_var_ne_zero _ (by simpa using hr),
          lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_gaussianPDF _ _)
            (.of_forall fun _ ↦ gaussianPDF_lt_top), ← lintegral_const_mul' _ _ hK]
        refine lintegral_congr fun a ↦ ?_
        rw [Pi.mul_apply, ← mul_assoc]
        by_cases ha : 0 < a - c
        · rw [Set.indicator_of_mem (Set.mem_Ioi.2 ha)]
          simp only [Φ, sub_add_cancel]
          have hfin : gammaPDF κ r (a - c) * ENNReal.ofReal ((a - c) ^ (-(m / 2))) ≠ ∞ :=
            ENNReal.mul_ne_top (by rw [gammaPDF_of_nonneg ha.le]; exact ENNReal.ofReal_ne_top)
              ENNReal.ofReal_ne_top
          rw [← mul_assoc, ← lintegral_const_mul' _ _ hfin,
            ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hK gaussianPDF_lt_top.ne)]
          refine lintegral_congr fun b ↦ ?_
          rw [← mul_assoc, ← mul_assoc, hdens a _ b ha]
        · rw [Set.indicator_of_notMem (Set.notMem_Ioi.2 (not_lt.1 ha))]
          simp [cornerWeight, ha]

/-! ### The density of the Gram matrix -/

/-- The weight `1_{T > 0} (det T) ^ α exp (-r tr T)` of the tridiagonal matrix `T` with the
parameters `p`. -/
private def coneWeight (α r : ℝ) (p : Fin n → ℝ × ℝ) : ℝ≥0∞ :=
  {A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
    (A : Matrix (Fin n) (Fin n) ℝ).PosDef}.indicator (fun A ↦
      ENNReal.ofReal (RCLike.re (A : Matrix (Fin n) (Fin n) ℝ).det ^ α *
        Real.exp (-(r * RCLike.re (A : Matrix (Fin n) (Fin n) ℝ).trace)))) (tridiagonalModel p)

private theorem coneWeight_eq_prod (α r : ℝ) (p : Fin n → ℝ × ℝ) :
    coneWeight α r p = ENNReal.ofReal (∏ i, (Set.Ioi (0 : ℝ)).indicator
      (fun t ↦ t ^ α * Real.exp (-r * t)) (orderedEigenvalues (tridiagonalModel p) i)) :=
  indicator_posDef_det_rpow_mul_exp_trace_eq_prod α r (tridiagonalModel p)

private theorem measurable_coneWeight (α r : ℝ) :
    Measurable (coneWeight α r : (Fin n → ℝ × ℝ) → ℝ≥0∞) := by
  have hw : Measurable ((Set.Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-r * t)) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioi
  simp only [funext (coneWeight_eq_prod (n := n) α r)]
  exact (Finset.measurable_prod _ fun i _ ↦ hw.comp ((measurable_pi_apply i).comp
    measurable_orderedEigenvalues_tridiagonalModel)).ennreal_ofReal

@[fun_prop]
private theorem measurable_quadWeight (r : ℝ) :
    Measurable (quadWeight r : (Fin n → ℝ × ℝ) → ℝ≥0∞) := by
  unfold quadWeight
  fun_prop

private theorem quadWeight_cons (r a b : ℝ) (p : Fin n → ℝ × ℝ) :
    quadWeight r (Fin.cons (a, b) p : Fin (n + 1) → ℝ × ℝ) =
      ENNReal.ofReal (Real.exp (r / 2 * (a ^ 2 + 2 * b ^ 2))) * quadWeight r p := by
  rw [quadWeight, quadWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    Fin.sum_univ_succ, ← mul_add]
  simp

/-- One step of the elimination for the weight `1_{T > 0} (det T) ^ α exp (-r tr T)`. In size one
the matrix does not use the parameter `b`, which has to vanish for the formula to hold. -/
private theorem coneWeight_cons (α r a : ℝ) {b : ℝ} (hb : n = 0 → b = 0) (p : Fin n → ℝ × ℝ) :
    coneWeight α r (Fin.cons (a, b) p : Fin (n + 1) → ℝ × ℝ) =
      cornerWeight α r a b * coneWeight α r (tridiagonalCornerShift (-(b ^ 2 / a)) p) := by
  have htr {m : ℕ} (p : Fin m → ℝ × ℝ) :
      (tridiagonalModel p : Matrix (Fin m) (Fin m) ℝ).trace = ∑ i, (p i).1 := by
    simp [Matrix.trace, tridiagonalModel_apply]
  have hshift : ∑ i, (tridiagonalCornerShift (-(b ^ 2 / a)) p i).1 =
      ∑ i, (p i).1 - b ^ 2 / a := by
    cases n with
    | zero => simp [hb rfl]
    | succ n => simp [Fin.sum_univ_succ, tridiagonalCornerShift_apply]; ring
  classical
  simp only [coneWeight, cornerWeight, Set.indicator_apply, Set.mem_ofPred_eq,
    posDef_tridiagonalModel_cons_iff]
  by_cases ha : 0 < a
  swap
  · simp [ha]
  by_cases hT : (tridiagonalModel (tridiagonalCornerShift (-(b ^ 2 / a)) p) :
    Matrix (Fin n) (Fin n) ℝ).PosDef
  swap
  · simp [hT]
  rw [ite_eq_left ⟨ha, hT⟩, ite_eq_left ha, ite_eq_left hT, ← ENNReal.ofReal_mul (by positivity)]
  simp only [RCLike.re_to_real, htr, hshift, det_tridiagonalModel_cons ha.ne',
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Real.mul_rpow ha.le hT.det_pos.le, mul_mul_mul_comm, ← Real.exp_add]
  ring_nf

/-- The density, up to a constant, of the parameters `p` of `B Bᵀ + c e₀ e₀ᵀ` with respect to the
entry law of the tridiagonal model: the weight `1_{S > 0} (det S) ^ α exp (-r tr S)` of
`S = T - c e₀ e₀ᵀ` times `exp ((r / 2) tr T²)`, where `T` has the parameters `p`. -/
private def gramDensity (α r c : ℝ) (p : Fin n → ℝ × ℝ) : ℝ≥0∞ :=
  coneWeight α r (tridiagonalCornerShift (-c) p) * quadWeight r p

private theorem measurable_uncurry_gramDensity (α r : ℝ) :
    Measurable fun z : ℝ × (Fin n → ℝ × ℝ) ↦ gramDensity α r z.1 z.2 :=
  ((measurable_coneWeight α r).comp (measurable_uncurry_tridiagonalCornerShift.comp
    (measurable_fst.neg.prodMk measurable_snd))).mul
      ((measurable_quadWeight r).comp measurable_snd)

private theorem gramDensity_cons (α r c a : ℝ) {b : ℝ} (hb : n = 0 → b = 0) (p : Fin n → ℝ × ℝ) :
    gramDensity α r c (Fin.cons (a, b) p : Fin (n + 1) → ℝ × ℝ) =
      cornerWeight α r (a - c) b * ENNReal.ofReal (Real.exp (r / 2 * (a ^ 2 + 2 * b ^ 2))) *
        gramDensity α r (b ^ 2 / (a - c)) p := by
  simp only [gramDensity, tridiagonalCornerShift_cons, ← sub_eq_add_neg, coneWeight_cons α r _ hb,
    quadWeight_cons]
  ring

/-- The first off-diagonal parameter of a matrix of size `n + 1` almost surely vanishes for `n = 0`,
where the matrix does not use it. -/
private theorem ae_eq_zero_of_size_eq_zero (β r : ℝ) (n : ℕ) :
    ∀ᵐ b ∂chiMeasure (β * n) (√(2 * r))⁻¹, n = 0 → b = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, mul_zero]
    rcases le_or_gt r 0 with hr | hr
    · rw [chiMeasure_inv_sqrt_of_nonpos (by linarith : 2 * r ≤ 0), ae_zero]
      exact Filter.eventually_bot
    · rw [chiMeasure_zero (by positivity)]
      simp
  · exact .of_forall fun b h ↦ absurd h hn.ne'

/-- The inductive step of `exists_lintegral_bidiagonalGramEntries`: the tail of the entries is
integrated out first, with the corner entry of its Gram matrix shifted by the square of the first
subdiagonal entry. -/
private theorem exists_lintegral_bidiagonalGramEntries_succ (β : ℝ) (hα : -1 < α) (r : ℝ)
    {K : ℝ≥0∞} (hK₀ : K ≠ ∞) (hK : ∀ (c : ℝ) (F : (Fin n → ℝ × ℝ) → ℝ≥0∞), Measurable F →
      ∫⁻ q, F (tridiagonalCornerShift c (bidiagonalGramEntries q)) ∂bidiagonalEntryLaw β α r n =
        K * ∫⁻ p, gramDensity α r c p * F p ∂tridiagonalEntryLaw β r n) :
    ∃ K' : ℝ≥0∞, K' ≠ ∞ ∧ ∀ (c : ℝ) (F : (Fin (n + 1) → ℝ × ℝ) → ℝ≥0∞), Measurable F →
      ∫⁻ q, F (tridiagonalCornerShift c (bidiagonalGramEntries q))
          ∂bidiagonalEntryLaw β α r (n + 1) =
        K' * ∫⁻ p, gramDensity α r c p * F p ∂tridiagonalEntryLaw β r (n + 1) := by
  obtain ⟨K₂, hK₂, h₂⟩ := exists_lintegral_corner hα r (β * n)
  refine ⟨K * K₂, ENNReal.mul_ne_top hK₀ hK₂, fun c F hF ↦ ?_⟩
  have hG := measurable_uncurry_gramDensity (n := n) α r
  have hFc (z : ℝ × ℝ) : Measurable fun p ↦ F (Fin.cons z p) :=
    hF.comp_finCons.comp measurable_prodMk_left
  let H : ℝ × ℝ × ℝ → ℝ≥0∞ := fun z ↦
    ∫⁻ p, gramDensity α r z.2.2 p * F (Fin.cons (z.1, z.2.1) p) ∂tridiagonalEntryLaw β r n
  have hH : Measurable H := Measurable.lintegral_prod_right'
    (f := fun w : (ℝ × ℝ × ℝ) × (Fin n → ℝ × ℝ) ↦
      gramDensity α r w.1.2.2 w.2 * F (Fin.cons (w.1.1, w.1.2.1) w.2))
    ((hG.comp (measurable_fst.snd.snd.prodMk measurable_snd)).mul (hF.comp_finCons.comp
      ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd)))
  have hleft (x y : ℝ) : ∫⁻ q, F (tridiagonalCornerShift c (bidiagonalGramEntries
      (Fin.cons (x, y) q : Fin (n + 1) → ℝ × ℝ))) ∂bidiagonalEntryLaw β α r n =
        K * H (x ^ 2 + c, x * y, y ^ 2) := by
    simp only [bidiagonalGramEntries_cons, tridiagonalCornerShift_cons]
    exact hK (y ^ 2) _ (hFc _)
  have hright (a b : ℝ) (hb : n = 0 → b = 0) : ∫⁻ p, gramDensity α r c
      (Fin.cons (a, b) p : Fin (n + 1) → ℝ × ℝ) * F (Fin.cons (a, b) p) ∂tridiagonalEntryLaw β r n =
        cornerWeight α r (a - c) b * ENNReal.ofReal (Real.exp (r / 2 * (a ^ 2 + 2 * b ^ 2))) *
          H (a, b, b ^ 2 / (a - c)) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (cornerWeight_ne_top _ _ _ _)
      ENNReal.ofReal_ne_top)]
    exact lintegral_congr fun p ↦ by rw [gramDensity_cons α r c a hb, mul_assoc]
  rw [lintegral_bidiagonalEntryLaw_succ β α r (F := fun q ↦
      F (tridiagonalCornerShift c (bidiagonalGramEntries q))) (hF.comp (by fun_prop)).aemeasurable,
    lintegral_tridiagonalEntryLaw_succ β r (F := fun p ↦ gramDensity α r c p * F p)
      (((measurable_uncurry_gramDensity α r).comp measurable_prodMk_left).mul hF).aemeasurable]
  simp only [hleft, lintegral_const_mul' K _ hK₀, h₂ c H hH, mul_assoc]
  refine congrArg (K * ·) (congrArg (K₂ * ·) (lintegral_congr fun a ↦ lintegral_congr_ae ?_))
  filter_upwards [ae_eq_zero_of_size_eq_zero β r n] with b hb
  rw [hright a b hb, mul_assoc]

/-- **The Gram matrix of the bidiagonal model has a density with respect to the tridiagonal model**,
in the stronger form needed for the induction on the size: the statement is about the parameters of
`B Bᵀ + c e₀ e₀ᵀ`, with one constant for all `c`. -/
private theorem exists_lintegral_bidiagonalGramEntries (β : ℝ) (hα : -1 < α) (r : ℝ) (n : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (c : ℝ) (F : (Fin n → ℝ × ℝ) → ℝ≥0∞), Measurable F →
      ∫⁻ q, F (tridiagonalCornerShift c (bidiagonalGramEntries q)) ∂bidiagonalEntryLaw β α r n =
        K * ∫⁻ p, gramDensity α r c p * F p ∂tridiagonalEntryLaw β r n := by
  induction n with
  | zero =>
    refine ⟨1, ENNReal.one_ne_top, fun c F _ ↦ ?_⟩
    have h (p : Fin 0 → ℝ × ℝ) : F p = F 0 := congrArg F (Subsingleton.elim _ _)
    simp [h, gramDensity, coneWeight_eq_prod, quadWeight]
  | succ n ih =>
    obtain ⟨K, hK₀, hK⟩ := ih
    exact exists_lintegral_bidiagonalGramEntries_succ β hα r hK₀ hK

/-- Where the last off-diagonal parameter vanishes, `quadWeight` is a function of the eigenvalues,
since the squares of the eigenvalues sum to the trace of `T²`. -/
private theorem quadWeight_eq_prod (r : ℝ) {p : Fin (n + 1) → ℝ × ℝ}
    (hp : (p (Fin.last n)).2 = 0) :
    quadWeight r p = ENNReal.ofReal
      (∏ i, Real.exp (r / 2 * orderedEigenvalues (tridiagonalModel p) i ^ 2)) := by
  have hsum : ∑ k, ((p k).1 ^ 2 + 2 * (p k).2 ^ 2) =
      ∑ i, orderedEigenvalues (tridiagonalModel p) i ^ 2 := by
    rw [sum_orderedEigenvalues_tridiagonalModel_sq, sum_add_distrib, ← mul_sum,
      Fin.sum_univ_castSucc fun k ↦ (p k).2 ^ 2]
    simp [hp]
  rw [quadWeight, hsum, mul_sum, Real.exp_sum]

/-- Without a shift the density is a function of the eigenvalues, where the last off-diagonal
parameter vanishes. -/
private theorem gramDensity_zero_ae_eq (β α r : ℝ) (n : ℕ) :
    gramDensity α r 0 =ᵐ[tridiagonalEntryLaw β r n] fun p ↦ ENNReal.ofReal (∏ i,
      (Set.Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * Real.exp (-r * t))
        (orderedEigenvalues (tridiagonalModel p) i) *
          Real.exp (r / 2 * orderedEigenvalues (tridiagonalModel p) i ^ 2)) := by
  have hprod {m : ℕ} (x : Fin m → ℝ) : 0 ≤ ∏ i, (Set.Ioi (0 : ℝ)).indicator
      (fun t ↦ t ^ α * Real.exp (-r * t)) (x i) :=
    prod_nonneg fun i _ ↦ Set.indicator_nonneg (fun t (ht : 0 < t) ↦ by positivity) _
  cases n with
  | zero => exact .of_forall fun p ↦ by simp [gramDensity, coneWeight_eq_prod, quadWeight]
  | succ n =>
    filter_upwards [ae_snd_last_eq_zero_tridiagonalEntryLaw β r n] with p hp
    simp only [gramDensity, neg_zero, tridiagonalCornerShift_zero, coneWeight_eq_prod,
      quadWeight_eq_prod r hp, prod_mul_distrib, ENNReal.ofReal_mul (hprod _)]

/-- **The bidiagonal model has a density with respect to the tridiagonal model.** For `α > -1` and
all real `β` and `r`, the law of the parameters of `B Bᵀ`, where `B` is the bidiagonal model with
the parameters `β`, `α` and `r`, has a density with respect to the entry law of the tridiagonal
model with the parameters `β` and `r`. The density is a function of the eigenvalues `xᵢ` alone, a
constant multiple of `∏ᵢ 1_{xᵢ > 0} xᵢ ^ α exp (-r xᵢ + (r / 2) xᵢ²)`.

For `β ≥ 0`, `r > 0` and `n > 0` the condition `α > -1` cannot be weakened to `α ≥ -1`: at `α = -1`
the last diagonal entry of `B` vanishes, so that `B Bᵀ` is almost surely singular and its law has no
such density. -/
theorem exists_map_bidiagonalGramEntries_eq_smul_withDensity (β : ℝ) (hα : -1 < α) (r : ℝ)
    (n : ℕ) :
    ∃ K : ℝ≥0∞, (bidiagonalEntryLaw β α r n).map bidiagonalGramEntries =
      K • (tridiagonalEntryLaw β r n).withDensity fun p ↦ ENNReal.ofReal (∏ i,
        (Set.Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * Real.exp (-r * t))
          (orderedEigenvalues (tridiagonalModel p) i) *
            Real.exp (r / 2 * orderedEigenvalues (tridiagonalModel p) i ^ 2)) := by
  obtain ⟨K, -, hK⟩ := exists_lintegral_bidiagonalGramEntries β hα r n
  refine ⟨K, Measure.ext_of_lintegral _ fun F hF ↦ ?_⟩
  have hG : Measurable (gramDensity α r 0 : (Fin n → ℝ × ℝ) → ℝ≥0∞) :=
    (measurable_uncurry_gramDensity α r).comp measurable_prodMk_left
  rw [lintegral_map hF measurable_bidiagonalGramEntries, lintegral_smul_measure, smul_eq_mul,
    ← withDensity_congr_ae (gramDensity_zero_ae_eq β α r n),
    lintegral_withDensity_eq_lintegral_mul _ hG hF]
  simpa using hK 0 F hF

/-- The law of the parameters of `B Bᵀ` is absolutely continuous with respect to the entry law of
the tridiagonal model with the same `β` and `r`. So what holds almost surely for the tridiagonal
model holds almost surely for `B Bᵀ`. -/
theorem quasiMeasurePreserving_bidiagonalGramEntries (β : ℝ) (hα : -1 < α) (r : ℝ) (n : ℕ) :
    QuasiMeasurePreserving bidiagonalGramEntries (bidiagonalEntryLaw β α r n)
      (tridiagonalEntryLaw β r n) := by
  refine ⟨measurable_bidiagonalGramEntries.aemeasurable, ?_⟩
  obtain ⟨K, hK⟩ := exists_map_bidiagonalGramEntries_eq_smul_withDensity β hα r n
  rw [hK]
  exact (withDensity_absolutelyContinuous _ _).smul_left K

/-- The eigenvalues of `B Bᵀ` are almost surely simple, for `α > -1` and all real `β` and `r`. -/
theorem ae_injective_orderedEigenvalues_rowGram_bidiagonalModel (β : ℝ) (hα : -1 < α) (r : ℝ)
    (n : ℕ) : ∀ᵐ q ∂bidiagonalEntryLaw β α r n,
      Function.Injective (orderedEigenvalues (rowGram (bidiagonalModel q))) := by
  simpa only [tridiagonalModel_bidiagonalGramEntries] using
    (quasiMeasurePreserving_bidiagonalGramEntries β hα r n).ae
      (ae_injective_orderedEigenvalues_tridiagonalModel β r n)

/-- The spectral weights of `B Bᵀ` are almost everywhere measurable functions of the entries of `B`,
for `α > -1` and all real `β` and `r`. -/
theorem aemeasurable_tridiagonalWeight_bidiagonalGramEntries (β : ℝ) (hα : -1 < α) (r : ℝ)
    (n : ℕ) : AEMeasurable (fun q ↦ WithLp.toLp 2 (tridiagonalWeight (bidiagonalGramEntries q)))
      (bidiagonalEntryLaw β α r (n + 1)) :=
  (aemeasurable_tridiagonalWeight β r n).comp_quasiMeasurePreserving
    (quasiMeasurePreserving_bidiagonalGramEntries β hα r (n + 1))

/-! ### The eigenvalues and the weights -/

/-- The law of the decreasing rearrangement of the beta ensemble with one-particle weight `w`. -/
private abbrev orderedLaw (β : ℝ) (w : ℝ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  (n.factorial : ℝ≥0∞) • (oneBodyBetaEnsemble β w n).restrict {x | StrictAnti x}

/-- The density `∏ᵢ 1_{xᵢ > 0} xᵢ ^ α exp (-r xᵢ + (r / 2) xᵢ²)` as a function of the
eigenvalues. -/
private def tilt (α r : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, (Set.Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * Real.exp (-r * t)) (x i) *
    Real.exp (r / 2 * x i ^ 2))

private theorem measurable_tilt (α r : ℝ) : Measurable (tilt α r : (Fin n → ℝ) → ℝ≥0∞) := by
  have : Measurable ((Set.Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-r * t)) :=
    Measurable.indicator (by fun_prop) measurableSet_Ioi
  unfold tilt
  fun_prop

/-- The density `tilt α r` turns the ordered beta ensemble with the one-particle weight
`exp (-(r / 2) t²)` into a multiple of the one with the weight `1_{t > 0} t ^ α exp (-r t)`. -/
private theorem exists_withDensity_tilt (hβ : 0 ≤ β) (hα : -1 < α) (r : ℝ) (n : ℕ) :
    ∃ C : ℝ≥0∞, (orderedLaw β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n).withDensity (tilt α r) =
      C • orderedLaw β ((Set.Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-r * t)) n := by
  rcases le_or_gt r 0 with hr | hr
  · -- In size zero both ensembles are point masses, and in positive size they vanish.
    cases n with
    | zero =>
      have htilt : tilt α r = (1 : (Fin 0 → ℝ) → ℝ≥0∞) := funext fun x ↦ by simp [tilt]
      exact ⟨1, by simp [htilt, orderedLaw]⟩
    | succ n => exact ⟨0, by simp [orderedLaw, hr]⟩
  have hwu : (fun t ↦ Real.exp (-(r / 2) * t ^ 2) * ((Set.Ioi (0 : ℝ)).indicator
      (fun t ↦ t ^ α * Real.exp (-r * t)) t * Real.exp (r / 2 * t ^ 2))) =
        (Set.Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-r * t) := by
    funext t
    rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  have h := withDensity_prod_oneBodyBetaEnsemble (β := β) (n := n)
    (w := fun t ↦ Real.exp (-(r / 2) * t ^ 2)) (u := fun t ↦ (Set.Ioi (0 : ℝ)).indicator
      (fun t ↦ t ^ α * Real.exp (-r * t)) t * Real.exp (r / 2 * t ^ 2))
    (.of_forall fun t ↦ mul_nonneg (Set.indicator_nonneg (fun t (ht : 0 < t) ↦ by positivity) t)
      (Real.exp_pos _).le)
    (oneBodyBetaPartition_nonneg β (.of_forall fun _ ↦ (Real.exp_pos _).le) n)
    (by rw [hwu]; exact oneBodyBetaPartition_laguerre_pos hβ hα hr n)
  rw [hwu] at h
  refine ⟨ENNReal.ofReal
    (oneBodyBetaPartition β ((Set.Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-r * t)) n /
      oneBodyBetaPartition β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n), ?_⟩
  rw [orderedLaw, withDensity_smul_measure,
    ← restrict_withDensity isOpen_setOf_strictAnti.measurableSet]
  unfold tilt
  rw [h, Measure.restrict_smul, smul_comm]

/-- The eigenvalue law of the tridiagonal model, reweighted by a function of the eigenvalues. -/
private theorem map_smul_withDensity_tilt (hβ : 0 ≤ β) (α r : ℝ) (n : ℕ) (K : ℝ≥0∞) :
    (K • (tridiagonalEntryLaw β r n).withDensity
      (tilt α r ∘ fun p ↦ orderedEigenvalues (tridiagonalModel p))).map
        (fun p ↦ orderedEigenvalues (tridiagonalModel p)) =
      K • (orderedLaw β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n).withDensity (tilt α r) := by
  have hm := (measurable_orderedEigenvalues_tridiagonalModel (n := n)).aemeasurable
    (μ := tridiagonalEntryLaw β r n)
  rw [Measure.map_smul _ measurable_orderedEigenvalues_tridiagonalModel.aemeasurable,
    Measure.map_withDensity_comp hm (measurable_tilt α r).aemeasurable,
    map_orderedEigenvalues_tridiagonalModel hβ]

/-- The density of the bidiagonal model with respect to the tridiagonal one, as a function of the
eigenvalues with its normalizing constant: the same multiple turns the ordered Hermite ensemble into
the ordered Laguerre ensemble. -/
private theorem exists_map_bidiagonalGramEntries_eq (hβ : 0 ≤ β) (hα : -1 < α) (r : ℝ) (n : ℕ) :
    ∃ K : ℝ≥0∞, (bidiagonalEntryLaw β α r n).map bidiagonalGramEntries =
        K • (tridiagonalEntryLaw β r n).withDensity
          (tilt α r ∘ fun p ↦ orderedEigenvalues (tridiagonalModel p)) ∧
      K • (orderedLaw β (fun t ↦ Real.exp (-(r / 2) * t ^ 2)) n).withDensity (tilt α r) =
        orderedLaw β ((Set.Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-r * t)) n := by
  rcases le_or_gt r 0 with hr | hr
  · -- In size zero all the laws are point masses, and in positive size they vanish.
    cases n with
    | zero =>
      have htilt : tilt α r = (1 : (Fin 0 → ℝ) → ℝ≥0∞) := funext fun x ↦ by simp [tilt]
      refine ⟨1, ?_, by simp [htilt, orderedLaw]⟩
      rw [htilt, Pi.one_comp, withDensity_one, one_smul, bidiagonalEntryLaw_zero_size,
        tridiagonalEntryLaw_zero_size, Measure.map_dirac' measurable_bidiagonalGramEntries]
      exact congrArg _ (Subsingleton.elim _ _)
    | succ n =>
      exact ⟨0, by simp [hr], by simp [orderedLaw, hr]⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞, (bidiagonalEntryLaw β α r n).map bidiagonalGramEntries =
      K • (tridiagonalEntryLaw β r n).withDensity
        (tilt α r ∘ fun p ↦ orderedEigenvalues (tridiagonalModel p)) :=
    exists_map_bidiagonalGramEntries_eq_smul_withDensity β hα r n
  obtain ⟨C, hC⟩ := exists_withDensity_tilt hβ hα r n
  refine ⟨K, hK, ?_⟩
  have := isProbabilityMeasure_bidiagonalEntryLaw hβ hα.le hr n
  have := isProbabilityMeasure_oneBodyBetaEnsemble_laguerre hβ hα hr n
  have hL : orderedLaw β ((Set.Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-r * t)) n
      Set.univ = 1 :=
    (isProbabilityMeasure_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble β _ n).measure_univ
  -- Both sides have total mass one, which identifies the constants.
  have h := map_smul_withDensity_tilt hβ α r n K
  rw [← hK, hC, smul_smul] at h
  have hKC := congrArg (· Set.univ) h
  simp only [Measure.map_apply measurable_orderedEigenvalues_tridiagonalModel MeasurableSet.univ,
    Measure.map_apply measurable_bidiagonalGramEntries MeasurableSet.univ, Set.preimage_univ,
    measure_univ, smul_apply, hL, smul_eq_mul, mul_one] at hKC
  rw [hC, smul_smul, ← hKC, one_smul]

/-- **The Dumitriu–Edelman theorem for the bidiagonal model.** For `β > 0`, `α > -1` and `r > 0`,
let `B` be the random lower bidiagonal matrix of size `n + 1` with the entry law
`TauCeti.Probability.bidiagonalEntryLaw β α r (n + 1)`: its entries are independent, with the laws
of `χ_{2 (α + 1) + β n}, …, χ_{2 (α + 1) + β}, χ_{2 (α + 1)}` on the diagonal and of
`χ_{β n}, …, χ_{2 β}, χ_β` below it, all divided by `√(2r)`. Then the decreasing eigenvalues and the
spectral weights of `B Bᵀ`, the squares of the first coordinates of its unit eigenvectors, are
independent. The eigenvalues have the law of the decreasing rearrangement of the beta ensemble with
density proportional to `∏ᵢ 1_{xᵢ > 0} xᵢ ^ α exp (-r xᵢ) ∏_{i<j} |xᵢ - xⱼ| ^ β`, and the weights
have the Dirichlet law with all parameters `β / 2`.

For `β = 0` the weights are those of a diagonal matrix, and `dirichletMeasure` is zero. At `α = -1`
the matrix `B Bᵀ` is singular, and the one-particle weight is not integrable. For `r ≤ 0` both sides
are zero. -/
theorem map_orderedEigenvalues_rowGram_bidiagonalModel_tridiagonalWeight (hβ : 0 < β)
    (hα : -1 < α) (r : ℝ) (n : ℕ) :
    (bidiagonalEntryLaw β α r (n + 1)).map (fun q ↦
        (orderedEigenvalues (rowGram (bidiagonalModel q)),
          WithLp.toLp 2 (tridiagonalWeight (bidiagonalGramEntries q)))) =
      (((n + 1).factorial : ℝ≥0∞) • (oneBodyBetaEnsemble β ((Set.Ioi (0 : ℝ)).indicator fun t ↦
        t ^ α * Real.exp (-r * t)) (n + 1)).restrict {x | StrictAnti x}).prod
          (dirichletMeasure fun _ ↦ β / 2) := by
  obtain ⟨K, hK, hK'⟩ := exists_map_bidiagonalGramEntries_eq hβ.le hα r (n + 1)
  set Λ : (Fin (n + 1) → ℝ × ℝ) → (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin (n + 1)) := fun p ↦
    (orderedEigenvalues (tridiagonalModel p), WithLp.toLp 2 (tridiagonalWeight p))
  have hΛ : AEMeasurable Λ (tridiagonalEntryLaw β r (n + 1)) :=
    measurable_orderedEigenvalues_tridiagonalModel.aemeasurable.prodMk
      (aemeasurable_tridiagonalWeight β r n)
  have hq := quasiMeasurePreserving_bidiagonalGramEntries β hα r (n + 1)
  have := isProbabilityMeasure_dirichletMeasure fun _ : Fin (n + 1) ↦ half_pos hβ
  have hΛ' : AEMeasurable Λ ((bidiagonalEntryLaw β α r (n + 1)).map bidiagonalGramEntries) :=
    hΛ.mono_ac hq.absolutelyContinuous
  simp only [← tridiagonalModel_bidiagonalGramEntries]
  calc _ = ((bidiagonalEntryLaw β α r (n + 1)).map bidiagonalGramEntries).map Λ :=
        (AEMeasurable.map_map_of_aemeasurable hΛ'
          measurable_bidiagonalGramEntries.aemeasurable).symm
    _ = K • ((tridiagonalEntryLaw β r (n + 1)).map Λ).withDensity (tilt α r ∘ Prod.fst) := by
        rw [hK, Measure.map_smul _ (hΛ.mono_ac (withDensity_absolutelyContinuous _ _)),
          ← Measure.map_withDensity_comp hΛ
            ((measurable_tilt α r).comp measurable_fst).aemeasurable]
        rfl
    _ = _ := by
        have h := congrArg (·.prod (dirichletMeasure fun _ : Fin (n + 1) ↦ β / 2)) hK'
        rw [Measure.prod_smul_left, prod_withDensity_left (measurable_tilt α r)] at h
        rw [map_orderedEigenvalues_tridiagonalWeight hβ]
        exact h

/-- **The eigenvalues of the bidiagonal model.** For `β ≥ 0`, `α > -1` and `r > 0`, the decreasing
eigenvalues of `B Bᵀ`, for the random lower bidiagonal matrix `B` with entry law
`TauCeti.Probability.bidiagonalEntryLaw β α r n`, have the law of the decreasing rearrangement of
the beta ensemble with one-particle weight `1_{t > 0} t ^ α exp (-r t)`. For `β = 0` the matrix is
diagonal. For `r ≤ 0` and `n > 0` there is no random matrix, and both sides are the zero measure. -/
theorem map_orderedEigenvalues_rowGram_bidiagonalModel (hβ : 0 ≤ β) (hα : -1 < α) (r : ℝ) (n : ℕ) :
    (bidiagonalEntryLaw β α r n).map
        (fun q ↦ orderedEigenvalues (rowGram (bidiagonalModel q))) =
      (n.factorial : ℝ≥0∞) • (oneBodyBetaEnsemble β ((Set.Ioi (0 : ℝ)).indicator fun t ↦
        t ^ α * Real.exp (-r * t)) n).restrict {x | StrictAnti x} := by
  obtain ⟨K, hK, hK'⟩ := exists_map_bidiagonalGramEntries_eq hβ hα r n
  simp only [← tridiagonalModel_bidiagonalGramEntries]
  refine (Measure.map_map measurable_orderedEigenvalues_tridiagonalModel
    measurable_bidiagonalGramEntries).symm.trans ?_
  rw [hK, map_smul_withDensity_tilt hβ]
  exact hK'

/-- **The spectral weights of the bidiagonal model.** The squares of the first coordinates of the
unit eigenvectors of `B Bᵀ` have the Dirichlet law with all parameters `β / 2`, whatever `α > -1`
and the scale of the entries. -/
theorem map_tridiagonalWeight_bidiagonalGramEntries (hβ : 0 < β) (hα : -1 < α) (hr : 0 < r)
    (n : ℕ) :
    (bidiagonalEntryLaw β α r (n + 1)).map
        (fun q ↦ WithLp.toLp 2 (tridiagonalWeight (bidiagonalGramEntries q))) =
      dirichletMeasure fun _ ↦ β / 2 := by
  have := isProbabilityMeasure_oneBodyBetaEnsemble_laguerre hβ.le hα hr (n + 1)
  have := isProbabilityMeasure_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble β
    ((Set.Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-r * t)) (n + 1)
  have := isProbabilityMeasure_dirichletMeasure fun _ : Fin (n + 1) ↦ half_pos hβ
  rw [← Measure.snd_map_prodMk₀ measurable_orderedEigenvalues_rowGram_bidiagonalModel.aemeasurable
      (aemeasurable_tridiagonalWeight_bidiagonalGramEntries β hα r n),
    map_orderedEigenvalues_rowGram_bidiagonalModel_tridiagonalWeight hβ hα, Measure.snd_prod]

/-- **Symmetric statistics of the eigenvalues of the bidiagonal model.** A statistic of the
eigenvalues of `B Bᵀ` that does not depend on their order has the law of the same statistic of the
beta ensemble. -/
theorem map_comp_orderedEigenvalues_rowGram_bidiagonalModel (hβ : 0 ≤ β) (hα : -1 < α) (r : ℝ)
    {X : Type*} [MeasurableSpace X] {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) :
    (bidiagonalEntryLaw β α r n).map
        (fun q ↦ F (orderedEigenvalues (rowGram (bidiagonalModel q)))) =
      (oneBodyBetaEnsemble β ((Set.Ioi (0 : ℝ)).indicator fun t ↦
        t ^ α * Real.exp (-r * t)) n).map F := by
  rw [← map_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble β _ hF hFσ,
    ← map_orderedEigenvalues_rowGram_bidiagonalModel hβ hα r n,
    Measure.map_map hF measurable_orderedEigenvalues_rowGram_bidiagonalModel]
  rfl

end TauCeti.Probability
