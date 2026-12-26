/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Measure.Support

/-!
# Parity and quadratic reduction of orthogonal polynomials

For any measure `μ` on `ℝ`, reflection commutes with the Gram–Schmidt definition of `monic μ n`,
giving `monic (μ.map (-·)) n = (-1)ⁿ (monic μ n)(-X)`, `α ↦ -α`, and `β ↦ β` with no moment or
support hypothesis. For an even measure (`μ.map (-·) = μ`) this yields
`(monic μ n)(-X) = (-1)ⁿ monic μ n` (DLMF 18.2.21), vanishing of opposite-parity coefficients, and
`alpha μ n = 0`; for any orthogonal system `p` with finite moments, parity holds up to `|supp μ|`
and `recB μ p n = 0`.

For an even measure, Gram–Schmidt splits into even and odd parts `monic μ (2 n) = (monic μ₀ n)(X²)`
and `monic μ (2 n + 1) = X (monic μ₁ n)(X²)` for `μ₀ = μ.map (x ↦ x²)` and
`μ₁ = (x² dμ).map (x ↦ x²)` (DLMF 18.2.22; Chihara, Ch. I, Theorem 8.1; Gautschi, Theorem 1.18),
with `α_n(μ₀) = β_{2n} + β_{2n+1}`, `β_{n+1}(μ₀) = β_{2n+1} β_{2n+2}`,
`α_n(μ₁) = β_{2n+1} + β_{2n+2}`, and `β_{n+1}(μ₁) = β_{2n+2} β_{2n+3}`. Composing with an affine
change of variable yields `t = 2 x² - 1` (DLMF 18.2.23), and density pushforwards identify the
image weights for `v(x²) dx` on `ℝ` and `v(2 x² - 1) dx` on `(-1, 1)`.

## Main results

* `monic_smul_measure`, `pairing_map_eval`, `IsOrthogonalityMeasure.map_eval`, `monic_map_neg`,
  `alpha_map_neg`, `beta_map_neg`, `monic_map_affine`: scaling, pushforwards, reflection, affine.
* `monic_comp_neg`, `coeff_monic_eq_zero_of_odd_add`, `orthonormal_comp_neg`,
  `IsOrthogonal.comp_neg`, `alpha_eq_zero`, `IsOrthogonal.recB_eq_zero`: parity and `α_n = 0`.
* `monic_even_odd`, `alpha_map_sq`, `beta_map_sq`, `alpha_withDensity_sq_map_sq`,
  `beta_withDensity_sq_map_sq`, `monic_map_sq_succ`, `monic_withDensity_sq_map_sq_succ`,
  `monic_even_odd_two_sq_sub_one`: quadratic reductions `t = x²` and `t = 2 x² - 1`.
* `volume_map_sq`, `withDensity_comp_sq_map_sq`, `withDensity_sq_mul_comp_sq_map_sq`,
  `withDensity_Ioo_comp_two_sq_sub_one_map`, `withDensity_Ioo_sq_mul_comp_two_sq_sub_one_map`.

## References

* Chihara, *An Introduction to Orthogonal Polynomials*, 1978, Ch. I, Thms. 4.3, 8.1.
* Gautschi, *Orthogonal Polynomials*, 2004, Thms. 1.17–1.18; Schmüdgen, *The Moment Problem*, 5.38.
* *NIST Digital Library of Mathematical Functions*, 18.2.21–18.2.23.
-/

public section

open MeasureTheory Polynomial
open scoped ENNReal

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]}

private theorem sum_comp_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (q : ℝ[X]) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_comp, ih]

private theorem coeff_comp_neg_X (q : ℝ[X]) (k : ℕ) :
    (q.comp (-X)).coeff k = (-1) ^ k * q.coeff k := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [add_comp, coeff_add, coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, neg_pow,
      show ((-1 : ℝ[X]) ^ n) = C ((-1 : ℝ) ^ n) by simp, ← mul_assoc, ← C_mul,
      C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
    by_cases h : n = k <;> simp [h, mul_comm]

/-! ## Scaling, pushforward, reflection, and affine transformations -/

/-- Scaling a measure by `c` scales the pairing by `c.toReal`. -/
theorem pairing_smul_measure (c : ℝ≥0∞) (μ : Measure ℝ) (p q : ℝ[X]) :
    pairing (c • μ) p q = c.toReal * pairing μ p q := by
  simp [pairing_def, integral_smul_measure, smul_eq_mul]

/-- Scaling a measure by a positive finite constant leaves `monic μ` unchanged. -/
theorem monic_smul_measure {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) (μ : Measure ℝ) (n : ℕ) :
    monic (c • μ) n = monic μ n := by
  have hcr : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hc₀, hc⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [monic_def, monic_def]; exact congrArg _ (Finset.sum_congr rfl fun k _ => by
      rw [ih k k.isLt, pairing_smul_measure, pairing_smul_measure, mul_div_mul_left _ _ hcr])

/-- **Change of variables in the pairing.** Pushing `μ` forward by a polynomial `r` composes both
arguments of the pairing with `r`. -/
theorem pairing_map_eval (μ : Measure ℝ) (r p q : ℝ[X]) :
    pairing (μ.map fun x => r.eval x) p q = pairing μ (p.comp r) (q.comp r) := by
  have hcont : Continuous fun x : ℝ => p.eval x * q.eval x := p.continuous.mul q.continuous
  rw [pairing_def, integral_map r.continuous.aemeasurable hcont.aestronglyMeasurable, pairing_def]
  simp only [eval_comp]

/-- If `μ` has finite moments, so does its pushforward by any polynomial `r`. -/
theorem integrable_pow_map_eval (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) (r : ℝ[X])
    (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (μ.map fun x => r.eval x) := by
  rw [integrable_map_measure (continuous_pow k).aestronglyMeasurable r.continuous.aemeasurable]
  simpa only [Function.comp_def, eval_pow, id] using
    TauCeti.integrable_eval_of_forall_integrable_pow (g := id) hint (r ^ k)

/-- Pushing an orthogonality measure forward by a nonconstant polynomial gives an orthogonality
measure. -/
theorem IsOrthogonalityMeasure.map_eval (hμ : IsOrthogonalityMeasure μ) {r : ℝ[X]}
    (hr : 0 < r.natDegree) : IsOrthogonalityMeasure (μ.map fun x => r.eval x) := by
  refine isOrthogonalityMeasure_iff_pairing_self_pos.2
    ⟨integrable_pow_map_eval hμ.integrable_pow r, fun q hq => ?_⟩
  rw [pairing_map_eval]; refine hμ.pairing_self_pos fun hcomp => hq ?_
  have hlc := leadingCoeff_comp (p := q) hr.ne'; rw [hcomp, leadingCoeff_zero] at hlc
  exact leadingCoeff_eq_zero.1 ((mul_eq_zero.1 hlc.symm).resolve_right
    (pow_ne_zero _ (leadingCoeff_ne_zero.2 fun h0 => by simp [h0] at hr)))

/-- Pushing an orthogonality measure forward by `x ↦ x²` preserves `IsOrthogonalityMeasure`. -/
theorem IsOrthogonalityMeasure.map_sq (hμ : IsOrthogonalityMeasure μ) :
    IsOrthogonalityMeasure (μ.map fun x => x ^ 2) := by
  rw [show (fun x : ℝ => x ^ 2) = fun x => (X ^ 2 : ℝ[X]).eval x by funext x; simp]
  exact hμ.map_eval (by simp)

/-- Multiplying an orthogonality measure by `x²` preserves `IsOrthogonalityMeasure`. -/
theorem IsOrthogonalityMeasure.withDensity_sq (hμ : IsOrthogonalityMeasure μ) :
    IsOrthogonalityMeasure (μ.withDensity fun x => ENNReal.ofReal (x ^ 2)) := by
  rw [show (fun x : ℝ => ENNReal.ofReal (x ^ 2)) = fun x => ENNReal.ofReal |(X ^ 2 : ℝ[X]).eval x|
    by funext x; simp [abs_of_nonneg (sq_nonneg x)]]
  exact hμ.withDensity_abs_eval (pow_ne_zero 2 X_ne_zero)

private theorem pairing_map_neg (μ : Measure ℝ) (p q : ℝ[X]) :
    pairing (μ.map fun x => -x) p q = pairing μ (p.comp (-X)) (q.comp (-X)) := by
  rw [show (fun x : ℝ => -x) = fun x => (-X : ℝ[X]).eval x by funext x; simp]
  exact pairing_map_eval μ (-X) p q

/-- **Reflection:** `monic (μ.map (x ↦ -x)) n = (-1)ⁿ (monic μ n)(-X)` for every measure `μ`. -/
theorem monic_map_neg (μ : Measure ℝ) (n : ℕ) :
    monic (μ.map fun x => -x) n = (-1) ^ n * (monic μ n).comp (-X) := by
  have hC (m : ℕ) : ((-1 : ℝ[X]) ^ m) = C ((-1 : ℝ) ^ m) := by simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hXn : (-1 : ℝ[X]) ^ n * (X ^ n : ℝ[X]).comp (-X) = X ^ n := by
      rw [X_pow_comp, ← mul_pow, neg_one_mul, neg_neg]
    rw [monic_def, monic_def, sub_comp, mul_sub, hXn, sum_comp_poly, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    have hk : ((-1 : ℝ) ^ (k : ℕ)) * ((-1 : ℝ) ^ (k : ℕ)) = 1 := by
      rw [← pow_add, Even.neg_one_pow ⟨k, rfl⟩]
    rw [ih k k.isLt, pairing_map_neg, pairing_map_neg, X_pow_comp, neg_pow, mul_comp, comp_assoc,
      neg_comp, X_comp, neg_neg, comp_X, hC, hC, C_comp, pairing_C_mul_left, pairing_C_mul_right,
      pairing_C_mul_left, pairing_C_mul_right, ← mul_assoc ((-1 : ℝ) ^ (k : ℕ)), hk, one_mul,
      smul_comp, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← C_mul,
      ← mul_assoc (C ((-1 : ℝ) ^ n)), ← C_mul]
    congr 1; apply congrArg C
    rw [show (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (k : ℕ) * pairing μ (X ^ n) (monic μ k)) /
        pairing μ (monic μ k) (monic μ k) * (-1 : ℝ) ^ (k : ℕ) =
        (-1 : ℝ) ^ n * (((-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ)) *
          (pairing μ (X ^ n) (monic μ k) / pairing μ (monic μ k) (monic μ k))) by ring,
      hk, one_mul]

private theorem monic_map_neg_comp_neg (μ : Measure ℝ) (n : ℕ) :
    (monic (μ.map fun x => -x) n).comp (-X) = C ((-1 : ℝ) ^ n) * monic μ n := by
  rw [monic_map_neg, mul_comp, show ((-1 : ℝ[X]) ^ n) = C ((-1 : ℝ) ^ n) by simp, C_comp,
    comp_assoc, neg_comp, X_comp, neg_neg, comp_X]

/-- Reflection preserves the squared norms of `monic μ`. -/
theorem normSq_monic_map_neg (μ : Measure ℝ) (n : ℕ) :
    normSq (μ.map fun x => -x) (monic (μ.map fun x => -x)) n = normSq μ (monic μ) n := by
  rw [normSq_def, pairing_map_neg, monic_map_neg_comp_neg, pairing_C_mul_left, pairing_C_mul_right,
    ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul, normSq_def]

/-- Reflection negates `alpha μ n`. -/
theorem alpha_map_neg (μ : Measure ℝ) (n : ℕ) : alpha (μ.map fun x => -x) n = -alpha μ n := by
  rw [alpha_def, normSqX_eq_pairing, pairing_map_neg, mul_comp, X_comp, monic_map_neg_comp_neg,
    show -X * (C ((-1 : ℝ) ^ n) * monic μ n) = C (-(-1 : ℝ) ^ n) * (X * monic μ n) by
      rw [C_neg]; ring,
    pairing_C_mul_left, pairing_C_mul_right, ← normSqX_eq_pairing, neg_mul, ← mul_assoc,
    ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul, normSq_monic_map_neg, neg_div, alpha_def]

/-- Reflection preserves `beta μ n`. -/
theorem beta_map_neg (μ : Measure ℝ) (n : ℕ) : beta (μ.map fun x => -x) n = beta μ n := by
  cases n
  · simp
  · rw [beta_succ, beta_succ, normSq_monic_map_neg, normSq_monic_map_neg]

/-- Pushing forward by `x ↦ a * x + b` (`a ≠ 0`) carries `μ.support` to its image. -/
theorem support_map_affine (μ : Measure ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (μ.map fun x => a * x + b).support = (fun x => a * x + b) '' μ.support :=
  Measure.support_map_homeomorph μ ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b))

/-- Pushing forward by `x ↦ a * x + b` (`a ≠ 0`) preserves support cardinality. -/
theorem encard_support_map_affine (μ : Measure ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (μ.map fun x => a * x + b).support.encard = μ.support.encard := by
  rw [support_map_affine μ ha b]
  exact Function.Injective.encard_image (fun _ _ h => mul_left_cancel₀ ha (add_right_cancel h)) _

private theorem affine_comp_inv {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (C a⁻¹ * (X - C b)).comp (C a * X + C b) = X := by
  simp only [mul_comp, sub_comp, C_comp, X_comp, add_sub_cancel_right, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ ha, C_1, one_mul]

/-- **Affine change of variable.** For `μ` with finite moments, `a ≠ 0`, `b : ℝ`, and
`n ≤ |supp μ|`, `monic (μ.map (a * · + b)) n = aⁿ (monic μ n)(a⁻¹ (X - b))`. -/
theorem monic_map_affine (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    monic (μ.map fun x => a * x + b) n =
      C (a ^ n) * (monic μ n).comp (C a⁻¹ * (X - C b)) := by
  set r : ℝ[X] := C a * X + C b; set s : ℝ[X] := C a⁻¹ * (X - C b)
  have hmap : (fun x : ℝ => a * x + b) = fun x => r.eval x := by funext x; simp [r]
  have hsdeg : s.natDegree = 1 := by rw [natDegree_C_mul (inv_ne_zero ha), natDegree_X_sub_C]
  have hmon : (C (a ^ n) * (monic μ n).comp s).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by omega),
      (monic_monic μ n).leadingCoeff, one_mul, leadingCoeff_mul, leadingCoeff_C,
      (monic_X_sub_C b).leadingCoeff, mul_one, natDegree_monic, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero n ha)]
  have hdeg : (C (a ^ n) * (monic μ n).comp s).natDegree = n := by
    rw [natDegree_C_mul (pow_ne_zero n ha), natDegree_comp, natDegree_monic, hsdeg, mul_one]
  refine (eq_monic (by rw [hmap]; exact integrable_pow_map_eval hint r)
    (by rwa [encard_support_map_affine μ ha b]) hmon hdeg fun q hq => ?_).symm
  have hrdeg : r.natDegree = 1 := by rw [natDegree_add_C, natDegree_C_mul_X _ ha]
  rw [hmap, pairing_map_eval, mul_comp, C_comp, comp_assoc, affine_comp_inv ha b, comp_X,
    pairing_C_mul_left,
    pairing_monic_eq_zero hint (by rw [natDegree_comp, hrdeg, mul_one]; exact hq), mul_zero]

/-- Equivalent form of `monic_map_affine`: `(monic (μ.map (a * · + b)) n)(a X + b) = aⁿ p_n`. -/
theorem comp_monic_map_affine (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (monic (μ.map fun x => a * x + b) n).comp (C a * X + C b) = C (a ^ n) * monic μ n := by
  rw [monic_map_affine hint ha b hn, mul_comp, C_comp, comp_assoc, affine_comp_inv ha b, comp_X]

/-! ## Even measures and parity -/

/-- All odd moments of an even measure vanish. -/
theorem integral_pow_odd_eq_zero (heven : μ.map (fun x => -x) = μ) (k : ℕ) :
    ∫ x, x ^ (2 * k + 1) ∂μ = 0 := by
  have h : ∫ x, x ^ (2 * k + 1) ∂μ = -(∫ x, x ^ (2 * k + 1) ∂μ) := by
    conv_lhs => rw [← heven]
    rw [integral_map continuous_neg.aemeasurable (continuous_pow _).aestronglyMeasurable]
    simp only [Odd.neg_pow ⟨k, rfl⟩, integral_neg]
  linarith

/-- For an even measure, any even polynomial is orthogonal to any odd polynomial. -/
theorem pairing_eq_zero_of_comp_neg (heven : μ.map (fun x => -x) = μ) {q r : ℝ[X]}
    (hq : q.comp (-X) = q) (hr : r.comp (-X) = -r) : pairing μ q r = 0 := by
  have h : pairing μ q r = -pairing μ q r := by
    conv_lhs => rw [← heven]
    rw [pairing_map_neg, hq, hr, pairing_neg_right]
  linarith

/-- **Parity of monic orthogonal polynomials** (DLMF 18.2.21; Chihara, Ch. I, Theorem 4.3;
Gautschi, Theorem 1.17; Schmüdgen, Proposition 5.38). For every even measure `μ`,
`(monic μ n)(-X) = (-1)ⁿ monic μ n`, with no moment or support hypothesis. -/
theorem monic_comp_neg (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    (monic μ n).comp (-X) = (-1) ^ n * monic μ n := by
  have h := monic_map_neg μ n; rw [heven] at h; conv_rhs => rw [h]
  rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨n, rfl⟩, one_mul]

/-- Pointwise parity for `monic μ n`: `p_n(-x) = (-1)ⁿ p_n(x)`. -/
theorem eval_monic_neg (heven : μ.map (fun x => -x) = μ) (n : ℕ) (x : ℝ) :
    (monic μ n).eval (-x) = (-1) ^ n * (monic μ n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (monic_comp_neg heven n)

private theorem coeff_eq_zero_of_comp_neg_eq {q : ℝ[X]} {n k : ℕ}
    (hq : q.comp (-X) = (-1) ^ n * q) (hodd : Odd (n + k)) : q.coeff k = 0 := by
  have hc := congrArg (fun r => r.coeff k) hq
  rw [coeff_comp_neg_X, show ((-1 : ℝ[X]) ^ n) = C ((-1 : ℝ) ^ n) by simp, coeff_C_mul] at hc
  have h2 := congrArg ((-1 : ℝ) ^ n * ·) hc
  rw [← mul_assoc, ← pow_add, hodd.neg_one_pow, ← mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨n, rfl⟩] at h2
  linarith

/-- For an even measure, coefficients of `monic μ n` of opposite parity vanish. -/
theorem coeff_monic_eq_zero_of_odd_add (heven : μ.map (fun x => -x) = μ) {n k : ℕ}
    (hodd : Odd (n + k)) : (monic μ n).coeff k = 0 :=
  coeff_eq_zero_of_comp_neg_eq (monic_comp_neg heven n) hodd

/-- Parity of orthonormal polynomials: `(orthonormal μ n)(-X) = (-1)ⁿ orthonormal μ n`. -/
theorem orthonormal_comp_neg (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    (orthonormal μ n).comp (-X) = (-1) ^ n * orthonormal μ n := by
  rw [orthonormal_def, mul_comp, C_comp, monic_comp_neg heven]; ring

/-- **Parity for an arbitrary orthogonal system** (DLMF 18.2.21). For an even measure with finite
moments and `n ≤ |supp μ|`, `(p n)(-X) = (-1)ⁿ p n`. -/
theorem IsOrthogonal.comp_neg (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hp : IsOrthogonal μ p) (heven : μ.map (fun x => -x) = μ) {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) : (p n).comp (-X) = (-1) ^ n * p n := by
  rw [hp.eq_C_leadingCoeff_mul_monic hint hn, mul_comp, C_comp, monic_comp_neg heven]; ring

/-- Coefficients of opposite parity vanish for an orthogonal system of an even measure. -/
theorem IsOrthogonal.coeff_eq_zero_of_odd_add (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hp : IsOrthogonal μ p) (heven : μ.map (fun x => -x) = μ) {n k : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) (hodd : Odd (n + k)) : (p n).coeff k = 0 :=
  coeff_eq_zero_of_comp_neg_eq (hp.comp_neg hint heven hn) hodd

/-- **Vanishing of `α_n`** (Chihara, Ch. I, Theorem 4.3; Gautschi, Theorem 1.17). For every even
measure `μ`, `alpha μ n = 0`, with no moment or support hypothesis. -/
theorem alpha_eq_zero (heven : μ.map (fun x => -x) = μ) (n : ℕ) : alpha μ n = 0 := by
  have h := alpha_map_neg μ n; rw [heven] at h; linarith

/-- For every even measure, `monic μ 1 = X`. -/
theorem monic_one_of_even (heven : μ.map (fun x => -x) = μ) : monic μ 1 = X := by
  rw [monic_one_eq_X_sub_C_alpha, alpha_eq_zero heven, C_0, sub_zero]

private theorem normSq_eq_zero_of_encard_le (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hp : IsOrthogonal μ p) {n : ℕ} (hn : μ.support.encard ≤ n) : normSq μ p n = 0 := by
  have hfin : μ.support.Finite := Set.finite_of_encard_le_coe hn
  rw [normSq_def]
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · exact pairing_eq_zero_of_forall_mem_support
      (fun x hx => absurd (hfin.mem_toFinset.2 hx) (by simp [hemp])) _
  · set q := Lagrange.interpolate hfin.toFinset id fun x => (p n).eval x
    have hqdeg : q.natDegree < n := by
      refine lt_of_lt_of_le ?_ (Nat.cast_le.1 (hfin.encard_eq_coe_toFinset_card.symm ▸ hn))
      rcases eq_or_ne q 0 with h0 | h0
      · rw [h0, natDegree_zero]; exact Finset.card_pos.2 hne
      · exact (natDegree_lt_iff_degree_lt h0).2 (Lagrange.degree_interpolate_lt _ (Set.injOn_id _))
    rw [show pairing μ (p n) (p n) = pairing μ (p n) (p n - q) + pairing μ (p n) q by
        rw [← pairing_add_right hint, sub_add_cancel],
      pairing_comm μ (p n) (p n - q), pairing_eq_zero_of_forall_mem_support (fun x hx => by
        rw [eval_sub, sub_eq_zero]
        exact (Lagrange.eval_interpolate_at_node (fun y => (p n).eval y)
          (Set.injOn_id _) (hfin.mem_toFinset.2 hx)).symm),
      hp.pairing_eq_zero_of_natDegree_lt hint hqdeg, add_zero]

/-- **Vanishing of `b_n` for an arbitrary orthogonal system.** For an even measure with finite
moments and any orthogonal system `p`, `recB μ p n = 0` for every `n`. -/
theorem IsOrthogonal.recB_eq_zero (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (hp : IsOrthogonal μ p) (heven : μ.map (fun x => -x) = μ) (n : ℕ) : recB μ p n = 0 := by
  rcases lt_or_ge (n : ℕ∞) μ.support.encard with hn | hn
  · set c := (p n).leadingCoeff
    have hpn : p n = C c * monic μ n := hp.eq_C_leadingCoeff_mul_monic hint hn.le
    rw [recB_def, normSqX_eq_pairing, normSq_def, hpn,
      show X * (C c * monic μ n) = C c * (X * monic μ n) by ring,
      pairing_C_mul_left, pairing_C_mul_right, pairing_C_mul_left, pairing_C_mul_right,
      ← mul_assoc, ← mul_assoc, ← sq, ← normSqX_eq_pairing, ← normSq_def,
      mul_div_mul_left _ _ (pow_ne_zero 2 (leadingCoeff_ne_zero.2 (hp.ne_zero n))),
      ← alpha_def, alpha_eq_zero heven]
  · rw [recB_def, normSq_eq_zero_of_encard_le hint hp hn, div_zero]

/-- **Even monic recurrence:** `p_{n+1} = X p_n - β_n p_{n-1}` for `n < |supp μ|`. -/
theorem monic_succ_of_even_of_lt_encard (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (heven : μ.map (fun x => -x) = μ) {n : ℕ} (hn : (n : ℕ∞) < μ.support.encard) :
    monic μ (n + 1) = X * monic μ n - C (beta μ n) * monic μ (n - 1) := by
  rw [monic_succ_of_lt_encard hint hn, alpha_eq_zero heven, C_0, sub_zero]

/-- **Even monic recurrence:** `p_{n+2} = X p_{n+1} - β_{n+1} p_n` for even measures. -/
theorem monic_add_two_of_even (hμ : IsOrthogonalityMeasure μ) (heven : μ.map (fun x => -x) = μ)
    (n : ℕ) : monic μ (n + 2) = X * monic μ (n + 1) - C (beta μ (n + 1)) * monic μ n := by
  rw [monic_add_two hμ, alpha_eq_zero heven, C_0, sub_zero]

/-- For an even orthogonality measure, `monic μ = monicThreeTerm 0 (beta μ)`. -/
theorem monic_eq_monicThreeTerm_zero (hμ : IsOrthogonalityMeasure μ)
    (heven : μ.map (fun x => -x) = μ) : monic μ = monicThreeTerm 0 (beta μ) := by
  rw [monic_eq_monicThreeTerm hμ]; congr 1; exact funext (alpha_eq_zero heven)

/-- **Even orthonormal recurrence:** `X q_n = √β_{n+1} q_{n+1} + √β_n q_{n-1}` (`n+1 < |supp|`). -/
theorem X_mul_orthonormal_of_even_of_lt_encard
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) (heven : μ.map (fun x => -x) = μ)
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℕ∞) < μ.support.encard) :
    X * orthonormal μ n =
      C √(beta μ (n + 1)) * orthonormal μ (n + 1) + C √(beta μ n) * orthonormal μ (n - 1) := by
  rw [X_mul_orthonormal_of_lt_encard hint hn, alpha_eq_zero heven, C_0, zero_mul, add_zero]

/-! ## Quadratic substitution for even measures -/

/-- The pairing of `μ.map (x ↦ x²)` is the pairing of `μ` on compositions with `X²`. -/
theorem pairing_map_sq (μ : Measure ℝ) (q r : ℝ[X]) :
    pairing (μ.map fun x => x ^ 2) q r = pairing μ (q.comp (X ^ 2)) (r.comp (X ^ 2)) := by
  rw [show (fun x : ℝ => x ^ 2) = fun x => (X ^ 2 : ℝ[X]).eval x by funext x; simp]
  exact pairing_map_eval μ (X ^ 2) q r

/-- The pairing of `(x² dμ).map (x ↦ x²)` is the pairing of `μ` on `X * q(X²)` and `X * r(X²)`. -/
theorem pairing_withDensity_sq_map_sq (μ : Measure ℝ) (q r : ℝ[X]) :
    pairing ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => x ^ 2) q r =
      pairing μ (X * q.comp (X ^ 2)) (X * r.comp (X ^ 2)) := by
  rw [pairing_map_sq, show (fun x : ℝ => ENNReal.ofReal (x ^ 2)) =
      fun x => ENNReal.ofReal |(X ^ 2 : ℝ[X]).eval x| by
        funext x; simp [abs_of_nonneg (sq_nonneg x)],
    pairing_withDensity_abs_eval, pairing_def]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [eval_mul, eval_pow, eval_X, abs_of_nonneg (sq_nonneg x)]; ring)

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ j : Fin (2 * n), f j) = (∑ k : Fin n, f (2 * k)) + ∑ k : Fin n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; abel

/-- Even-degree part of the quadratic reduction (`monic_even_odd`). -/
theorem monic_two_mul (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    monic μ (2 * n) = (monic (μ.map fun x => x ^ 2) n).comp (X ^ 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hXn : (X ^ n : ℝ[X]).comp (X ^ 2) = X ^ (2 * n) := by rw [X_pow_comp, ← pow_mul, mul_comm]
    rw [monic_def μ (2 * n), monic_def (μ.map fun x => x ^ 2) n, sub_comp, hXn, sum_comp_poly,
      sum_fin_two_mul n fun m =>
        (pairing μ (X ^ (2 * n)) (monic μ m) / pairing μ (monic μ m) (monic μ m)) • monic μ m]
    have hodd : (∑ k : Fin n, (pairing μ (X ^ (2 * n)) (monic μ (2 * k + 1)) /
        pairing μ (monic μ (2 * k + 1)) (monic μ (2 * k + 1))) • monic μ (2 * k + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [pairing_eq_zero_of_comp_neg heven (by rw [X_pow_comp, Even.neg_pow ⟨n, two_mul n⟩])
          (by rw [monic_comp_neg heven, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul]),
          zero_div, zero_smul]
    rw [hodd, add_zero]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by
      rw [ih k k.isLt, smul_comp, ← hXn, ← pairing_map_sq, ← pairing_map_sq])

/-- Odd-degree part of the quadratic reduction (`monic_even_odd`). -/
theorem monic_two_mul_add_one (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    monic μ (2 * n + 1) =
      X * (monic ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => x ^ 2) n).comp
        (X ^ 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hXn : X * (X ^ n : ℝ[X]).comp (X ^ 2) = X ^ (2 * n + 1) := by
      rw [X_pow_comp, ← pow_mul, mul_comm 2 n, ← pow_succ']
    have h0 (m : ℕ) : pairing μ (X ^ (2 * n + 1)) (monic μ (2 * m)) = 0 := by
      rw [pairing_comm]; exact pairing_eq_zero_of_comp_neg heven
        (by rw [monic_comp_neg heven, Even.neg_one_pow ⟨m, two_mul m⟩, one_mul])
        (by rw [X_pow_comp, Odd.neg_pow ⟨n, rfl⟩])
    rw [monic_def μ (2 * n + 1), monic_def _ n, sub_comp, mul_sub, hXn, sum_comp_poly,
      Finset.mul_sum, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, h0 n, zero_div, zero_smul, add_zero]
    rw [sum_fin_two_mul n fun m =>
        (pairing μ (X ^ (2 * n + 1)) (monic μ m) / pairing μ (monic μ m) (monic μ m)) • monic μ m,
      Finset.sum_eq_zero fun k _ => by rw [h0, zero_div, zero_smul], zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by
      rw [ih k k.isLt, smul_comp, mul_smul_comm, ← hXn, ← pairing_withDensity_sq_map_sq,
        ← pairing_withDensity_sq_map_sq])

/-- **Quadratic reduction of an even measure** (DLMF 18.2.22; Chihara, Ch. I, Theorem 8.1;
Gautschi, Theorem 1.18). -/
theorem monic_even_odd (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    monic μ (2 * n) = (monic (μ.map fun x => x ^ 2) n).comp (X ^ 2) ∧
      monic μ (2 * n + 1) =
        X * (monic ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => x ^ 2) n).comp
          (X ^ 2) :=
  ⟨monic_two_mul heven n, monic_two_mul_add_one heven n⟩

/-- Squared norms of `monic (μ.map (x ↦ x²))` equal the even-degree squared norms of `monic μ`. -/
theorem normSq_monic_map_sq (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    normSq (μ.map fun x => x ^ 2) (monic (μ.map fun x => x ^ 2)) n =
      normSq μ (monic μ) (2 * n) := by
  rw [normSq_def, normSq_def, pairing_map_sq, ← monic_two_mul heven]

/-- Squared norms of `monic ((x² dμ).map (x ↦ x²))` equal odd-degree squared norms of `monic μ`. -/
theorem normSq_monic_withDensity_sq_map_sq (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    normSq ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => x ^ 2)
        (monic ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => x ^ 2)) n =
      normSq μ (monic μ) (2 * n + 1) := by
  rw [normSq_def, normSq_def, pairing_withDensity_sq_map_sq, ← monic_two_mul_add_one heven]

private theorem normSq_div_eq_mul_beta (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (m : ℕ) :
    normSq μ (monic μ) (m + 2) / normSq μ (monic μ) m = beta μ (m + 1) * beta μ (m + 2) := by
  rw [beta_succ, beta_succ]
  by_cases h : normSq μ (monic μ) (m + 1) = 0
  · rw [normSq_monic_eq_zero_of_le hint h (by omega), h, zero_div, zero_div, zero_mul]
  · rw [div_mul_div_comm, mul_comm _ (normSq μ (monic μ) (m + 2)), mul_div_mul_right _ _ h]

/-- For an even measure with finite moments, `β_{n+1}(μ.map (x ↦ x²)) = β_{2n+1}(μ) β_{2n+2}(μ)`. -/
theorem beta_map_sq (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    beta (μ.map fun x => x ^ 2) (n + 1) = beta μ (2 * n + 1) * beta μ (2 * n + 2) := by
  rw [beta_succ, normSq_monic_map_sq heven, normSq_monic_map_sq heven,
    show 2 * (n + 1) = 2 * n + 2 by omega, normSq_div_eq_mul_beta hint]

/-- For an even measure with finite moments, `β_{n+1}((x² dμ).map (x ↦ x²)) = β_{2n+2} β_{2n+3}`. -/
theorem beta_withDensity_sq_map_sq (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    beta ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => x ^ 2) (n + 1) =
      beta μ (2 * n + 2) * beta μ (2 * n + 3) := by
  rw [beta_succ, normSq_monic_withDensity_sq_map_sq heven,
    normSq_monic_withDensity_sq_map_sq heven, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega,
    normSq_div_eq_mul_beta hint]

private theorem pairing_X_mul_monic_self_of_even
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) (heven : μ.map (fun x => -x) = μ) (m : ℕ) :
    pairing μ (X * monic μ m) (X * monic μ m) / normSq μ (monic μ) m =
      beta μ m + beta μ (m + 1) := by
  rcases lt_or_ge (m : ℕ∞) μ.support.encard with hm | hm
  · have hrec : X * monic μ m = monic μ (m + 1) + C (beta μ m) * monic μ (m - 1) := by
      have h := monic_succ_of_even_of_lt_encard hint heven hm; linear_combination -h
    have horth : pairing μ (monic μ (m + 1)) (monic μ (m - 1)) = 0 :=
      pairing_monic_monic_eq_zero hint (by omega)
    rw [show pairing μ (X * monic μ m) (X * monic μ m) =
        normSq μ (monic μ) (m + 1) + beta μ m ^ 2 * normSq μ (monic μ) (m - 1) by
          rw [hrec, pairing_add_left hint, pairing_add_right hint, pairing_add_right hint,
            pairing_C_mul_left, pairing_C_mul_right, pairing_C_mul_left, pairing_C_mul_right,
            pairing_comm μ (monic μ (m - 1)), horth, ← normSq_def, ← normSq_def]; ring,
      add_div, ← beta_succ]
    cases m with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, beta_succ μ k, add_comm]; congr 1
      rw [sq, mul_assoc, div_mul_cancel₀ _
          ((normSq_monic_pos_iff hint).2 ((Nat.cast_le.2 k.le_succ).trans_lt hm)).ne',
        mul_div_cancel_right₀ _ ((normSq_monic_pos_iff hint).2 hm).ne']
  · rw [(normSq_monic_eq_zero_iff hint).2 hm, div_zero, beta_eq_zero_of_encard_le hint hm,
      beta_eq_zero_of_encard_le hint (hm.trans (Nat.cast_le.2 m.le_succ)), add_zero]

/-- For an even measure with finite moments, `α_n(μ.map (x ↦ x²)) = β_{2n}(μ) + β_{2n+1}(μ)`. -/
theorem alpha_map_sq (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    alpha (μ.map fun x => x ^ 2) n = beta μ (2 * n) + beta μ (2 * n + 1) := by
  rw [alpha_def, normSqX_eq_pairing, pairing_map_sq, mul_comp, X_comp, ← monic_two_mul heven,
    show X ^ 2 * monic μ (2 * n) = X * (X * monic μ (2 * n)) by ring, pairing_X_mul,
    normSq_monic_map_sq heven, pairing_X_mul_monic_self_of_even hint heven]

/-- For an even measure with finite moments, `α_n((x² dμ).map (x ↦ x²)) = β_{2n+1} + β_{2n+2}`. -/
theorem alpha_withDensity_sq_map_sq (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    alpha ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => x ^ 2) n =
      beta μ (2 * n + 1) + beta μ (2 * n + 2) := by
  rw [alpha_def, normSqX_eq_pairing, pairing_withDensity_sq_map_sq, mul_comp, X_comp,
    show X * (X ^ 2 * (monic _ n).comp (X ^ 2)) = X * (X * (X * (monic _ n).comp (X ^ 2))) by ring,
    ← monic_two_mul_add_one heven, pairing_X_mul, normSq_monic_withDensity_sq_map_sq heven,
    pairing_X_mul_monic_self_of_even hint heven]

private theorem comp_sq_injective {q r : ℝ[X]} (h : q.comp (X ^ 2) = r.comp (X ^ 2)) : q = r := by
  rw [← sub_eq_zero]; by_contra hne
  have hlc : ((q - r).comp (X ^ 2)).leadingCoeff = (q - r).leadingCoeff := by
    rw [leadingCoeff_comp (by simp), (monic_X_pow 2).leadingCoeff, one_pow, mul_one]
  rw [sub_comp, h, sub_self, leadingCoeff_zero] at hlc
  exact leadingCoeff_ne_zero.2 hne hlc.symm

/-- Intertwining relation `r_{n+1} = X s_n - β_{2n+1} r_n` (Chihara, Ch. I, (8.5)). -/
theorem monic_map_sq_succ (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (heven : μ.map (fun x => -x) = μ) {n : ℕ} (hn : ((2 * n + 1 : ℕ) : ℕ∞) < μ.support.encard) :
    monic (μ.map fun x => x ^ 2) (n + 1) =
      X * monic ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => x ^ 2) n -
        C (beta μ (2 * n + 1)) * monic (μ.map fun x => x ^ 2) n := by
  refine comp_sq_injective ?_
  have h := monic_succ_of_even_of_lt_encard hint heven hn
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, Nat.add_sub_cancel] at h
  rw [← monic_two_mul heven, h, sub_comp, mul_comp, mul_comp, X_comp, C_comp,
    monic_two_mul heven, monic_two_mul_add_one heven]; ring

/-- Intertwining relation `s_{n+1} = r_{n+1} - β_{2n+2} s_n` (Chihara, Ch. I, (8.4)). -/
theorem monic_withDensity_sq_map_sq_succ (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ)
    (heven : μ.map (fun x => -x) = μ) {n : ℕ} (hn : ((2 * n + 2 : ℕ) : ℕ∞) < μ.support.encard) :
    monic ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => x ^ 2) (n + 1) =
      monic (μ.map fun x => x ^ 2) (n + 1) -
        C (beta μ (2 * n + 2)) *
          monic ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => x ^ 2) n := by
  refine comp_sq_injective (mul_left_cancel₀ X_ne_zero ?_)
  have h := monic_succ_of_even_of_lt_encard hint heven hn
  rw [show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by omega, show 2 * n + 2 - 1 = 2 * n + 1 by omega,
    show 2 * n + 2 = 2 * (n + 1) by omega] at h
  rw [← monic_two_mul_add_one heven, h, sub_comp, mul_comp, C_comp, monic_two_mul heven,
    monic_two_mul_add_one heven]; ring_nf

/-! ## Quadratic substitution `t = 2 x² - 1` -/

private theorem map_two_sq_sub_one_eq (μ : Measure ℝ) :
    μ.map (fun x : ℝ => 2 * x ^ 2 - 1) = (μ.map fun x => x ^ 2).map (fun t => 2 * t - 1) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl

private theorem monic_map_sq_comp_eq_two_sq_sub_one
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) {n : ℕ}
    (hn : (n : ℕ∞) ≤ (μ.map fun x => x ^ 2).support.encard) :
    (monic (μ.map fun x => x ^ 2) n).comp (X ^ 2) =
      (C (2 ^ n : ℝ)⁻¹ * monic (μ.map fun x => 2 * x ^ 2 - 1) n).comp (2 * X ^ 2 - 1) := by
  have hint2 : ∀ k : ℕ, Integrable (fun t : ℝ => t ^ k) (μ.map fun x => x ^ 2) := fun k => by
    rw [show (fun x : ℝ => x ^ 2) = fun x => (X ^ 2 : ℝ[X]).eval x by funext x; simp]
    exact integrable_pow_map_eval hint (X ^ 2) k
  have haff := comp_monic_map_affine hint2 (a := 2) (by norm_num) (-1) hn
  rw [show (fun t : ℝ => 2 * t + (-1 : ℝ)) = fun t => 2 * t - 1 by funext t; ring,
    ← map_two_sq_sub_one_eq] at haff
  simp only [map_neg, map_one, ← sub_eq_add_neg, C_ofNat] at haff
  rw [mul_comp, C_comp, show (2 : ℝ[X]) * X ^ 2 - 1 = ((2 : ℝ[X]) * X - 1).comp (X ^ 2) by simp,
    ← comp_assoc, haff, mul_comp, C_comp, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), C_1, one_mul]

/-- Even-degree reduction under `t = 2 x² - 1` for `n ≤ |supp (μ.map (x ↦ x²))|`. -/
theorem monic_two_mul_two_sq_sub_one_of_le_encard
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) (heven : μ.map (fun x => -x) = μ)
    {n : ℕ} (hn : (n : ℕ∞) ≤ (μ.map fun x => x ^ 2).support.encard) :
    monic μ (2 * n) =
      (C (2 ^ n : ℝ)⁻¹ * monic (μ.map fun x => 2 * x ^ 2 - 1) n).comp (2 * X ^ 2 - 1) := by
  rw [monic_two_mul heven, monic_map_sq_comp_eq_two_sq_sub_one hint hn]

/-- Odd-degree reduction under `t = 2 x² - 1` for `n ≤ |supp ((x² dμ).map (x ↦ x²))|`. -/
theorem monic_two_mul_add_one_two_sq_sub_one_of_le_encard
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ) (heven : μ.map (fun x => -x) = μ)
    {n : ℕ} (hn : (n : ℕ∞) ≤
      ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => x ^ 2).support.encard) :
    monic μ (2 * n + 1) =
      X * (C (2 ^ n : ℝ)⁻¹ *
        monic ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => 2 * x ^ 2 - 1) n).comp
          (2 * X ^ 2 - 1) := by
  rw [monic_two_mul_add_one heven, monic_map_sq_comp_eq_two_sq_sub_one (fun k => by
    rw [integrable_withDensity_iff_integrable_smul'
      ((continuous_pow 2).measurable.ennreal_ofReal) (by simp)]
    simpa [ENNReal.toReal_ofReal (sq_nonneg _), ← pow_add] using hint (2 + k)) hn]

/-- **Quadratic reduction under `t = 2 x² - 1`** (DLMF 18.2.23). For an even orthogonality measure
`μ`, `monic μ (2 n) = r(2 X² - 1)` and `monic μ (2 n + 1) = X s(2 X² - 1)` where `r` and `s` are
`2⁻ⁿ` times the monic orthogonal polynomials of `μ.map (2 x² - 1)` and `(x² dμ).map (2 x² - 1)`. -/
theorem monic_even_odd_two_sq_sub_one (hμ : IsOrthogonalityMeasure μ)
    (heven : μ.map (fun x => -x) = μ) (n : ℕ) :
    ∃ r s : ℝ[X],
      monic μ (2 * n) = r.comp (2 * X ^ 2 - 1) ∧ monic μ (2 * n + 1) = X * s.comp (2 * X ^ 2 - 1) ∧
      r = C (2 ^ n)⁻¹ * monic (μ.map fun x => 2 * x ^ 2 - 1) n ∧
      s = C (2 ^ n)⁻¹ *
        monic ((μ.withDensity fun x => ENNReal.ofReal (x ^ 2)).map fun x => 2 * x ^ 2 - 1) n :=
  ⟨_, _, monic_two_mul_two_sq_sub_one_of_le_encard hμ.integrable_pow heven
      (hμ.map_sq.natCast_le_encard_support n),
    monic_two_mul_add_one_two_sq_sub_one_of_le_encard hμ.integrable_pow heven
      (hμ.withDensity_sq.map_sq.natCast_le_encard_support n), rfl, rfl⟩

/-! ## Density pushforward formulas for even weights -/

/-- Pushing `f(φ(x)) dμ(x)` forward by `φ` gives `f d(φ_* μ)`. -/
theorem map_withDensity_comp (μ : Measure ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) : (μ.withDensity fun x => f (φ x)).map φ = (μ.map φ).withDensity f := by
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    ← lintegral_indicator (hφ hs), ← lintegral_indicator hs, lintegral_map (hf.indicator hs) hφ]
  rfl

private theorem volume_map_neg : (volume : Measure ℝ).map (fun x => -x) = volume := by
  have h := Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)
  rw [show (fun x : ℝ => (-1 : ℝ) * x) = fun x => -x by funext x; ring] at h; simpa using h

/-- An even density `f` against Lebesgue measure gives an even measure. -/
theorem map_neg_volume_withDensity_of_even {f : ℝ → ℝ≥0∞} (heven : ∀ x, f (-x) = f x) :
    (volume.withDensity f).map (fun x => -x) = volume.withDensity f := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  have h := lintegral_map_equiv (s.indicator f) (MeasurableEquiv.neg ℝ) (μ := volume)
  rw [show Measure.map (MeasurableEquiv.neg ℝ) volume = volume from volume_map_neg] at h
  rw [h]; refine lintegral_congr fun x => ?_
  change ((fun y => -y) ⁻¹' s).indicator f x = s.indicator f (-x)
  by_cases hx : -x ∈ s
  · rw [Set.indicator_of_mem (show x ∈ (fun y => -y) ⁻¹' s from hx), Set.indicator_of_mem hx, heven]
  · rw [Set.indicator_of_notMem (show x ∉ (fun y => -y) ⁻¹' s from hx), Set.indicator_of_notMem hx]

private theorem setLIntegral_Ioi_comp_sq {g : ℝ → ℝ≥0∞} :
    ∫⁻ x in Set.Ioi (0 : ℝ), g (x ^ 2) ∂volume =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * √t)⁻¹ * g t ∂volume := by
  have himg : Real.sqrt '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := Set.ext fun x =>
    ⟨fun ⟨_, ht, h⟩ => h ▸ Real.sqrt_pos.2 ht,
      fun hx => ⟨x ^ 2, sq_pos_of_pos hx, Real.sqrt_sq hx.le⟩⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun t ht => by simpa [one_div] using (Real.hasDerivAt_sqrt ht.ne').hasDerivWithinAt)
    (fun x hx y hy h => by rw [← Real.sq_sqrt hx.le, ← Real.sq_sqrt hy.le, h]) (fun x => g (x ^ 2))
  rw [himg] at h; rw [h]; refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [← mul_inv, mul_comm (√t), abs_of_nonneg (by positivity), Real.sq_sqrt ht.le]

/-- Pushing Lebesgue measure on `ℝ` forward by `x ↦ x²` gives `(√t)⁻¹ dt` on `(0, ∞)`. -/
theorem volume_map_sq :
    volume.map (fun x : ℝ => x ^ 2) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t => ENNReal.ofReal (√t)⁻¹ := by
  ext s hs
  rw [Measure.map_apply (continuous_pow 2).measurable hs, withDensity_apply _ hs,
    ← lintegral_indicator hs, ← setLIntegral_one,
    ← lintegral_indicator ((continuous_pow 2).measurable hs)]
  have hsplit : ∫⁻ x, ((fun x : ℝ => x ^ 2) ⁻¹' s).indicator (fun _ => 1) x ∂volume =
      (∫⁻ x in Set.Iio (0 : ℝ), s.indicator 1 (x ^ 2) ∂volume) +
        ∫⁻ x in Set.Ioi (0 : ℝ), s.indicator 1 (x ^ 2) ∂volume := by
    have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0 : Set ℝ) =ᵐ[volume] Set.univ := by
      rw [MeasureTheory.ae_eq_univ, Set.compl_union]
      exact measure_mono_null (fun _ ⟨h1, h2⟩ => le_antisymm (not_lt.1 h2) (not_lt.1 h1))
        (Real.volume_singleton (a := (0 : ℝ)))
    rw [← setLIntegral_univ, ← setLIntegral_congr hae,
      lintegral_union measurableSet_Ioi (Set.disjoint_left.2 fun _ h1 h2 => lt_asymm h1 h2)]; rfl
  have hneg : ∫⁻ x in Set.Iio (0 : ℝ), s.indicator 1 (x ^ 2) ∂volume =
      ∫⁻ x in Set.Ioi (0 : ℝ), s.indicator 1 (x ^ 2) ∂volume := by
    have h := lintegral_map_equiv ((Set.Iio (0 : ℝ)).indicator fun x => s.indicator 1 (x ^ 2))
      (MeasurableEquiv.neg ℝ) (μ := volume)
    rw [show Measure.map (MeasurableEquiv.neg ℝ) volume = volume from volume_map_neg] at h
    rw [← lintegral_indicator measurableSet_Iio, h, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    change (Set.Iio (0 : ℝ)).indicator (fun y => s.indicator 1 (y ^ 2)) (-x) =
      (Set.Ioi (0 : ℝ)).indicator (fun y => s.indicator 1 (y ^ 2)) x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (show -x ∈ Set.Iio (0 : ℝ) from neg_lt_zero.2 hx),
        Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx), neg_sq]
    · rw [Set.indicator_of_notMem (show -x ∉ Set.Iio (0 : ℝ) by simpa using hx),
        Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from hx)]
  rw [hsplit, hneg, setLIntegral_Ioi_comp_sq, ← lintegral_add_left']
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 * √t)⁻¹ + (2 * √t)⁻¹ = (√t)⁻¹ by
        rw [mul_inv, ← add_mul, show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_mul]]
    simp [Set.indicator]
  · exact (Real.continuous_sqrt.measurable.const_mul 2).inv.ennreal_ofReal.aemeasurable.mul
      (measurable_const.indicator hs).aemeasurable

private theorem withDensity_ofReal_withDensity_sq (ν : Measure ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (ν.withDensity fun x => ENNReal.ofReal (f x)).withDensity (fun x => ENNReal.ofReal (x ^ 2)) =
      ν.withDensity fun x => ENNReal.ofReal (x ^ 2 * f x) := by
  rw [← withDensity_mul _ hf.ennreal_ofReal (by fun_prop)]
  exact withDensity_congr_ae (.of_forall fun x => by
    dsimp only [Pi.mul_apply]; rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg x)])

/-- **DLMF 18.2.22, even:** pushing `v(x²) dx` by `x ↦ x²` gives `(√t)⁻¹ v(t) dt` on `(0, ∞)`. -/
theorem withDensity_comp_sq_map_sq {v : ℝ → ℝ} (hv : Measurable v) :
    (volume.withDensity fun x => ENNReal.ofReal (v (x ^ 2))).map (fun x => x ^ 2) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t => ENNReal.ofReal ((√t)⁻¹ * v t) := by
  rw [map_withDensity_comp volume (continuous_pow 2).measurable hv.ennreal_ofReal, volume_map_sq,
    ← withDensity_mul _ (by fun_prop) hv.ennreal_ofReal]
  exact withDensity_congr_ae (.of_forall fun t => by
    simp [ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg t))])

/-- **DLMF 18.2.22, odd:** pushing `x² v(x²) dx` by `x ↦ x²` gives `√t v(t) dt` on `(0, ∞)`. -/
theorem withDensity_sq_mul_comp_sq_map_sq {v : ℝ → ℝ} (hv : Measurable v) :
    ((volume.withDensity fun x => ENNReal.ofReal (v (x ^ 2))).withDensity fun x =>
        ENNReal.ofReal (x ^ 2)).map (fun x => x ^ 2) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t => ENNReal.ofReal (√t * v t) := by
  rw [withDensity_ofReal_withDensity_sq volume (f := fun x => v (x ^ 2))
      (hv.comp (continuous_pow 2).measurable),
    withDensity_comp_sq_map_sq (v := fun t => t * v t) (measurable_id.mul hv)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← mul_assoc, inv_mul_eq_div,
    show t / √t = √t by rw [div_eq_iff (Real.sqrt_pos.2 ht).ne', Real.mul_self_sqrt ht.le]]

private theorem volume_restrict_Ioo_map_sq :
    (volume.restrict (Set.Ioo (-1 : ℝ) 1)).map (fun x => x ^ 2) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t => ENNReal.ofReal (√t)⁻¹ := by
  have hres : volume.restrict (Set.Ioo (-1 : ℝ) 1) =
      volume.withDensity fun x => (Set.Ioo (0 : ℝ) 1).indicator 1 (x ^ 2) := by
    rw [← withDensity_indicator_one measurableSet_Ioo]; refine withDensity_congr_ae ?_
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ 0)] with x hx
    have hiff : x ∈ Set.Ioo (-1 : ℝ) 1 ↔ x ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
      simp only [Set.mem_Ioo]
      exact ⟨fun ⟨_, _⟩ => ⟨sq_pos_of_ne_zero hx, by nlinarith⟩,
        fun ⟨_, _⟩ => abs_lt.1 (by nlinarith [sq_abs x])⟩
    by_cases h : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.2 h)]
  rw [hres, map_withDensity_comp volume (continuous_pow 2).measurable
      (measurable_one.indicator measurableSet_Ioo), volume_map_sq,
    withDensity_indicator measurableSet_Ioo, withDensity_one,
    restrict_withDensity measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.2 Set.Ioo_subset_Ioi_self]

/-- Pushing Lebesgue measure on `(-1, 1)` by `2 x² - 1` gives `(√2)⁻¹ (√(1 + t))⁻¹ dt`. -/
theorem volume_restrict_Ioo_map_two_sq_sub_one :
    (volume.restrict (Set.Ioo (-1 : ℝ) 1)).map (fun x => 2 * x ^ 2 - 1) =
      ENNReal.ofReal (√2)⁻¹ • (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity fun t =>
        ENNReal.ofReal (√(1 + t))⁻¹ := by
  have hvol : volume.map (fun t : ℝ => 2 * t - 1) = ENNReal.ofReal (2⁻¹ : ℝ) • volume := by
    rw [show (fun t : ℝ => 2 * t - 1) = (fun u => u + (-1 : ℝ)) ∘ fun t => 2 * t by
        funext t; simp [sub_eq_add_neg],
      ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left (by norm_num),
      Measure.map_smul _ (by fun_prop), map_add_right_eq_self]; norm_num
  have hf : (Set.Ioo (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (√t)⁻¹) = fun t =>
      (Set.Ioo (-1 : ℝ) 1).indicator (fun u => ENNReal.ofReal (√((1 + u) / 2))⁻¹) (2 * t - 1) :=
    funext fun t => by
      have hiff : t ∈ Set.Ioo (0 : ℝ) 1 ↔ 2 * t - 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
        simp only [Set.mem_Ioo]; constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
      · simp only [Set.indicator_of_mem ht, Set.indicator_of_mem (hiff.1 ht)]; congr 2; ring_nf
      · simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hiff.2 ht)]
  rw [map_two_sq_sub_one_eq, volume_restrict_Ioo_map_sq, ← withDensity_indicator measurableSet_Ioo,
    hf, map_withDensity_comp volume (by fun_prop) ((by fun_prop : Measurable fun u : ℝ =>
      ENNReal.ofReal (√((1 + u) / 2))⁻¹).indicator measurableSet_Ioo),
    hvol, withDensity_smul_measure, withDensity_indicator measurableSet_Ioo,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Real.sqrt_div (by linarith [hu.left]), inv_div, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [div_eq_mul_inv, ← mul_assoc]; congr 1
  exact mul_right_cancel₀ (Real.sqrt_pos.2 two_pos).ne' (by
    rw [mul_assoc, Real.mul_self_sqrt two_pos.le, inv_mul_cancel₀ two_ne_zero,
      inv_mul_cancel₀ (Real.sqrt_pos.2 two_pos).ne'])

/-- **DLMF 18.2.23, even density:** pushing `v(2 x² - 1) dx` on `(-1, 1)` by `2 x² - 1`. -/
theorem withDensity_Ioo_comp_two_sq_sub_one_map {v : ℝ → ℝ} (hv : Measurable v) :
    ((volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity fun x =>
        ENNReal.ofReal (v (2 * x ^ 2 - 1))).map (fun x => 2 * x ^ 2 - 1) =
      ENNReal.ofReal (√2)⁻¹ • (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity fun t =>
        ENNReal.ofReal ((√(1 + t))⁻¹ * v t) := by
  rw [map_withDensity_comp _ (by fun_prop) hv.ennreal_ofReal,
    volume_restrict_Ioo_map_two_sq_sub_one, withDensity_smul_measure,
    ← withDensity_mul _ (by fun_prop) hv.ennreal_ofReal]
  exact congrArg _ (withDensity_congr_ae (.of_forall fun t => by
    simp [ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _))]))

/-- **DLMF 18.2.23, odd density:** pushing `x² v(2 x² - 1) dx` on `(-1, 1)` by `2 x² - 1`. -/
theorem withDensity_Ioo_sq_mul_comp_two_sq_sub_one_map {v : ℝ → ℝ} (hv : Measurable v) :
    (((volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity fun x =>
        ENNReal.ofReal (v (2 * x ^ 2 - 1))).withDensity fun x =>
          ENNReal.ofReal (x ^ 2)).map (fun x => 2 * x ^ 2 - 1) =
      ENNReal.ofReal (2 * √2)⁻¹ • (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity fun t =>
        ENNReal.ofReal (√(1 + t) * v t) := by
  rw [withDensity_ofReal_withDensity_sq _ (f := fun x => v (2 * x ^ 2 - 1))
      (hv.comp (by fun_prop)),
    show (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity (fun x =>
        ENNReal.ofReal (x ^ 2 * v (2 * x ^ 2 - 1))) =
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity fun x =>
        ENNReal.ofReal (((1 + (2 * x ^ 2 - 1)) / 2) * v (2 * x ^ 2 - 1)) from
      withDensity_congr_ae (.of_forall fun x => by
        dsimp only; rw [show (1 + (2 * x ^ 2 - 1)) / 2 = x ^ 2 by ring]),
    withDensity_Ioo_comp_two_sq_sub_one_map (v := fun t => (1 + t) / 2 * v t)
      (((measurable_const.add measurable_id).div_const 2).mul hv),
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1t : 0 < 1 + t := by linarith [ht.left]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_inv, show (√2)⁻¹ * ((√(1 + t))⁻¹ * ((1 + t) / 2 * v t)) =
      (2 : ℝ)⁻¹ * (√2)⁻¹ * (((√(1 + t))⁻¹ * (1 + t)) * v t) by ring,
    mul_left_cancel₀ (Real.sqrt_pos.2 h1t).ne' (by
      rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 h1t).ne', one_mul,
        Real.mul_self_sqrt h1t.le] : √(1 + t) * ((√(1 + t))⁻¹ * (1 + t)) = √(1 + t) * √(1 + t))]

/-! ## Sharpness examples -/

/-- Necessity of evenness (`heven`) in `monic_comp_neg` and `alpha_eq_zero`: `μ = δ₁`. -/
example :
    (monic (Measure.dirac (1 : ℝ)) 1).comp (-X) ≠ (-1) ^ 1 * monic (Measure.dirac (1 : ℝ)) 1 ∧
      alpha (Measure.dirac (1 : ℝ)) 0 = 1 := by
  have hm : monic (Measure.dirac (1 : ℝ)) 1 = X - 1 := by rw [monic_one]; simp
  refine ⟨fun h => ?_, by rw [alpha_def, normSqX_def, normSq_def, pairing_def]; simp⟩
  have h0 := congrArg (eval 0) h; simp [hm] at h0; norm_num at h0

/-- Necessity of finite moments in `monic_map_affine` and `monic_even_odd_two_sq_sub_one`. -/
example :
    monic (volume.map fun x : ℝ => 1 * x + 1) 1 ≠
        C ((1 : ℝ) ^ 1) * (monic volume 1).comp (C (1 : ℝ)⁻¹ * (X - C 1)) ∧
      monic volume 2 ≠
        (C (2 ^ 1 : ℝ)⁻¹ * monic (volume.map fun x : ℝ => 2 * x ^ 2 - 1) 1).comp
          (2 * X ^ 2 - 1) := by
  have hvol1 : monic (volume : Measure ℝ) 1 = X := by rw [monic_one]; simp [Measure.real]
  have hvol2 : monic (volume : Measure ℝ) 2 = X ^ 2 := monic_eq_X_pow fun k _ hint =>
    hint.hasFiniteIntegral.ne <| top_le_iff.1 <| (by simp : (⊤ : ℝ≥0∞) =
        ∫⁻ _ in Set.Ici (1 : ℝ), 1 ∂volume).trans_le <|
      (setLIntegral_mono' measurableSet_Ici fun x hx => by
        rw [Real.eNorm_eq_ofReal ((even_two_mul k).pow_nonneg x)]
        exact ENNReal.one_le_ofReal.2 (one_le_pow₀ hx)).trans (setLIntegral_le_lintegral _ _)
  have hmap1 : monic (volume.map fun x : ℝ => 2 * x ^ 2 - 1) 1 = X := by
    rw [monic_one, show (volume.map fun x : ℝ => 2 * x ^ 2 - 1).real Set.univ = 0 by
      rw [Measure.real, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp]; simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show (volume.map fun x : ℝ => 1 * x + 1) = volume by
      simpa using map_add_right_eq_self volume (1 : ℝ), hvol1] at h
    have h0 := congrArg (eval 0) h; simp at h0
  · rw [hvol2, hmap1] at h; have h0 := congrArg (eval 0) h; norm_num [eval_comp] at h0

/-- Necessity of support cardinality in `monic_even_odd_two_sq_sub_one` (`δ_{-1} + δ₁`, `n = 2`). -/
example :
    let μ : Measure ℝ := Measure.dirac (-1) + Measure.dirac 1
    μ.map (fun x => -x) = μ ∧
      monic μ 4 ≠
        (C (2 ^ 2 : ℝ)⁻¹ * monic (μ.map fun x => 2 * x ^ 2 - 1) 2).comp (2 * X ^ 2 - 1) := by
  intro μ
  have heven : μ.map (fun x => -x) = μ := by
    rw [Measure.map_add _ _ measurable_neg, Measure.map_dirac' measurable_neg,
      Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  have hm2 : monic (Measure.dirac (1 : ℝ)) 2 = X ^ 2 - 1 := by
    rw [monic_def, Fin.sum_univ_two]; simp [pairing_def, monic_one]
  have hmap (f : ℝ → ℝ) (hf : Measurable f) (h1 : f (-1) = 1) (h2 : f 1 = 1) :
      μ.map f = (2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
    rw [Measure.map_add _ _ hf, Measure.map_dirac' hf, Measure.map_dirac' hf, h1, h2, two_smul]
  refine ⟨heven, fun h => ?_⟩
  rw [show (4 : ℕ) = 2 * 2 from rfl, monic_two_mul heven 2,
    hmap _ (by fun_prop) (by norm_num) (by norm_num),
    hmap _ (by fun_prop) (by norm_num) (by norm_num),
    monic_smul_measure (by norm_num) (by norm_num), hm2] at h
  have h0 := congrArg (eval 0) h; norm_num [eval_comp] at h0

/-- Necessity of `n ≤ |supp μ|` in `IsOrthogonal.comp_neg`: for `μ = δ₀` (support size `1`),
`p n = if n = 2 then X² + X else Xⁿ` is `IsOrthogonal μ p` yet `p 2` is not even. -/
example :
    let μ : Measure ℝ := Measure.dirac 0
    let p : ℕ → ℝ[X] := fun n => if n = 2 then X ^ 2 + X else X ^ n
    μ.map (fun x => -x) = μ ∧ IsOrthogonal μ p ∧ (p 2).comp (-X) ≠ (-1) ^ 2 * p 2 := by
  intro μ p
  have hp0 {n : ℕ} (hn : n ≠ 0) : (p n).eval 0 = 0 := by
    by_cases h2 : n = 2 <;> simp [p, h2, zero_pow hn]
  have h2deg : (X ^ 2 + X : ℝ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  refine ⟨by rw [Measure.map_dirac' measurable_neg, neg_zero],
    ⟨fun n => by by_cases h : n = 2 <;> simp [p, h, h2deg],
     fun n => by
       by_cases h : n = 2 <;> simp [p, h]
       exact fun h0 => by rw [h0, natDegree_zero] at h2deg; omega,
     fun m n hmn => ?_⟩, fun h => ?_⟩
  · simp only [μ, pairing_def, integral_dirac]
    by_cases hm : m = 0
    · rw [hp0 (show n ≠ 0 by omega), mul_zero]
    · rw [hp0 hm, zero_mul]
  · have h1 := congrArg (eval 1) h; simp [p] at h1; norm_num at h1

end TauCeti.OrthogonalPolynomials
