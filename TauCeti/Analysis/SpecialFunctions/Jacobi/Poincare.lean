/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Inequalities.Hardy.Interval
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Analysis.OrthogonalPolynomials.LeastSquares
import TauCeti.Analysis.SpecialFunctions.Jacobi.HilbertBasis
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# Integration by parts and a Poincaré inequality for the Jacobi measures

Let `g` be differentiable on `(-1, 1)` with a derivative `g'` that is square integrable for the
Jacobi measure with parameters `α + 1` and `β + 1`, where `-1 < α` and `-1 < β`. Nothing is assumed
on `g` at the end points. Then `g` is itself square integrable for the Jacobi measure with
parameters `α` and `β`: this is the qualitative form of a weighted Hardy inequality. It makes the
boundary terms vanish when `g'` is integrated by parts against a polynomial, and with the Jacobi
differential equation it gives

`∫ g' (Pₙ^{(α,β)})' ∂(jacobiMeasure (α + 1) (β + 1)) =
  n (n + α + β + 1) ∫ g Pₙ^{(α,β)} ∂(jacobiMeasure α β)`.

Parseval's identity for `g` and Bessel's inequality for `g'` then yield the sharp Poincaré
inequality for functions orthogonal to the first `n` Jacobi polynomials.

## Main statements

* `Polynomial.memLp_two_jacobiMeasure_of_hasDerivAt`: the square integrability of `g`.
* `Polynomial.integral_mul_eval_jacobiMeasure_add_one_add_one`: integration by parts against a
  polynomial.
* `Polynomial.integral_mul_eval_derivative_jacobi_jacobiMeasure`: integration by parts against the
  derivative of a Jacobi polynomial.
* `Polynomial.mul_integral_sq_jacobiMeasure_le`: the Poincaré inequality.

* `Polynomial.memLp_two_jacobiMeasure_of_forall_hasDerivAt` propagates square integrability
  down a derivative chain.
* `Polynomial.integral_mul_eval_jacobiMeasure_eq_zero_of_forall_hasDerivAt` propagates
  orthogonality up the chain.
* `Polynomial.prod_mul_integral_sq_jacobiMeasure_le` iterates the inequality between orders.

## References

* J. Shen, T. Tang and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011, Section 3.5.
* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, Ch. IV.
-/

public section

open Filter MeasureTheory Real Set TauCeti.OrthogonalPolynomials Topology

namespace Polynomial

variable {α β : ℝ} {g g' : ℝ → ℝ}

/-! ### The boundary behaviour -/

/-- On the right half of the interval the Jacobi weight bounds the one-sided weight. -/
private theorem one_sub_rpow_le_mul {a b s x : ℝ} (hb : -1 < b) (has : a < s)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 - x) ^ (s + 1) ≤ (1 - x) ^ (a + 1) * (1 + x) ^ (b + 1) :=
  (rpow_le_rpow_of_exponent_ge (by linarith [hx.2]) (by linarith [hx.1]) (by linarith)).trans
    (le_mul_of_one_le_right (rpow_nonneg (by linarith [hx.2]) _)
      (one_le_rpow (by linarith [hx.1]) (by linarith)))

/-- On the right half, absorb the factor from the opposite endpoint into the constant. -/
private theorem exists_sq_le_on_Ico {σ τ : ℝ} (hβ : -1 < β) (hσ : 0 < σ) (hασ : α < σ)
    (hτ : 0 < τ) (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hint : IntegrableOn (fun t ↦ (1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) * g' t ^ 2)
      (Ioo (-1) 1)) :
    ∃ M, ∀ x ∈ Ico (0 : ℝ) 1, g x ^ 2 ≤ M * ((1 - x) ^ (-σ) * (1 + x) ^ (-τ)) := by
  obtain ⟨M₁, hM₁, h₁⟩ := TauCeti.exists_sq_mul_sub_rpow_le (a := 0) (b := 1) hσ
    (φ := fun t ↦ (1 - t) ^ (α + 1) * (1 + t) ^ (β + 1) * g' t ^ 2)
    (fun t ht ↦ (hg t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg t ⟨by linarith [ht.1], ht.2⟩).hasDerivWithinAt)
    (hint.mono_set (Ioo_subset_Ioo_left (by norm_num))) fun t ht ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (one_sub_rpow_le_mul hβ hασ ht) (sq_nonneg _)
  -- The weight `(1 + x) ^ (-s)` is at least `2 ^ (-s)`.
  have h2 {s y : ℝ} (hs : 0 < s) (hy : 0 < y) (hy2 : y ≤ 2) : 1 ≤ 2 ^ s * y ^ (-s) := by
    rw [rpow_neg hy.le, ← div_eq_mul_inv, one_le_div (rpow_pos_of_pos hy s)]
    exact rpow_le_rpow hy.le hy2 hs.le
  refine ⟨M₁ * 2 ^ τ, fun x hx ↦ ?_⟩
  have hx₁ : 0 < 1 - x := by linarith [hx.2]
  have hx₂ : 0 < 1 + x := by linarith [hx.1]
  have h := h₁ x hx
  rw [← le_div_iff₀ (rpow_pos_of_pos hx₁ σ), div_eq_mul_inv, ← rpow_neg hx₁.le] at h
  calc g x ^ 2 ≤ M₁ * (1 - x) ^ (-σ) * (2 ^ τ * (1 + x) ^ (-τ)) :=
        h.trans (le_mul_of_one_le_right (by positivity) (h2 hτ hx₂ (by linarith [hx.2])))
    _ = _ := by ring

/-- A differentiable function on `(-1, 1)` whose derivative is square integrable for the Jacobi
measure with parameters `α + 1` and `β + 1` satisfies `g² ≤ M (1 - x) ^ (-σ) (1 + x) ^ (-τ)` for
some `σ < α + 1` and `τ < β + 1`. -/
private theorem exists_sq_le_of_memLp_deriv (hα : -1 < α) (hβ : -1 < β)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : MemLp g' 2 (jacobiMeasure (α + 1) (β + 1))) :
    ∃ σ < α + 1, ∃ τ < β + 1, ∃ M, ∀ x ∈ Ioo (-1 : ℝ) 1,
      g x ^ 2 ≤ M * ((1 - x) ^ (-σ) * (1 + x) ^ (-τ)) := by
  obtain ⟨σ, hσ', hσα⟩ := exists_between (by grind : max 0 α < α + 1)
  obtain ⟨τ, hτ', hτβ⟩ := exists_between (by grind : max 0 β < β + 1)
  obtain ⟨hσ, hασ⟩ := max_lt_iff.1 hσ'
  obtain ⟨hτ, hβτ⟩ := max_lt_iff.1 hτ'
  have hint := integrable_jacobiMeasure_iff.1 hg'.integrable_sq
  simp only [smul_eq_mul] at hint
  have href : IntegrableOn (fun t ↦ (1 - t) ^ (β + 1) * (1 + t) ^ (α + 1) * (-g' (-t)) ^ 2)
      (Ioo (-1) 1) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 hint
    have hs : (fun t : ℝ ↦ -t) ⁻¹' Ioo (-1) 1 = Ioo (-1) 1 := by
      simpa only [zero_sub, neg_neg] using Set.preimage_const_sub_Ioo (0 : ℝ) (-1) 1
    rw [hs] at h
    simpa only [Function.comp_def, sub_neg_eq_add, ← sub_eq_add_neg, neg_sq, mul_comm] using h
  obtain ⟨M₁, h₁⟩ := exists_sq_le_on_Ico hβ hσ hασ hτ hg hint
  obtain ⟨M₂, h₂⟩ := exists_sq_le_on_Ico hα hτ hβτ hσ
    (g := fun t ↦ g (-t)) (g' := fun t ↦ -g' (-t))
    (fun t ht ↦ ((hg (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
      (hasDerivAt_neg t)).congr_deriv (mul_neg_one _)) href
  refine ⟨σ, hσα, τ, hτβ, max M₁ M₂, fun x hx ↦ ?_⟩
  have hx₁ : 0 < 1 - x := by linarith [hx.2]
  have hx₂ : 0 < 1 + x := by linarith [hx.1]
  rcases le_or_gt 0 x with h0 | h0
  · exact (h₁ x ⟨h0, hx.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    simpa only [neg_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm] using
      h₂ (-x) ⟨by linarith, by linarith [hx.1]⟩

/-- **Weighted Hardy inequality, qualitative form.** Let `α, β > -1`.
If `g` is differentiable on `(-1, 1)` and its
derivative is square integrable for the Jacobi measure with parameters `α + 1` and `β + 1`, then
`g` is square integrable for the Jacobi measure with parameters `α` and `β`. -/
theorem memLp_two_jacobiMeasure_of_hasDerivAt (hα : -1 < α) (hβ : -1 < β)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : MemLp g' 2 (jacobiMeasure (α + 1) (β + 1))) : MemLp g 2 (jacobiMeasure α β) := by
  obtain ⟨σ, hσ, τ, hτ, M, hM⟩ := exists_sq_le_of_memLp_deriv hα hβ hg hg'
  have hmeas : AEStronglyMeasurable g (jacobiMeasure α β) :=
    aestronglyMeasurable_jacobiMeasure_of_continuousOn α β
      fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
  refine (memLp_two_iff_integrable_sq hmeas).2 <|
    ((integrable_one_sub_rpow_mul_one_add_rpow_jacobiMeasure (s := -σ) (t := -τ)
      (by linarith) (by linarith)).const_mul M).mono' (hmeas.pow 2) ?_
  filter_upwards [ae_mem_Ioo_jacobiMeasure α β] with x hx
  rw [norm_of_nonneg (sq_nonneg _)]
  exact hM x hx

/-- Let `α, β > -1`. If `D (j + 1)` is the derivative of `D j` on `(-1, 1)` for `j < m` and `D m`
is square integrable for the Jacobi measure with parameters `α + m`, `β + m`, then so is every `D j`
with `j ≤ m`, for parameters `α + j`, `β + j`. -/
theorem memLp_two_jacobiMeasure_of_forall_hasDerivAt
    (hα : -1 < α) (hβ : -1 < β) {D : ℕ → ℝ → ℝ} {m : ℕ}
    (hD : ∀ j < m, ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hm : MemLp (D m) 2 (jacobiMeasure (α + m) (β + m))) {j : ℕ} (hj : j ≤ m) :
    MemLp (D j) 2 (jacobiMeasure (α + j) (β + j)) := by
  induction hj using Nat.decreasingInduction with
  | self => exact hm
  | of_succ j hj ih =>
    have := j.cast_nonneg (α := ℝ)
    refine memLp_two_jacobiMeasure_of_hasDerivAt (by linarith) (by linarith) (hD j hj) ?_
    simpa only [Nat.cast_add_one, add_assoc] using ih

/-! ### Integration by parts -/

/-- The boundary term of the integration by parts tends to `0` at both end points. -/
private theorem tendsto_mul_mul_eval_nhds_zero (hα : -1 < α) (hβ : -1 < β)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : MemLp g' 2 (jacobiMeasure (α + 1) (β + 1))) (q : ℝ[X]) {l : Filter ℝ} (c : ℝ)
    (hl : l ≤ 𝓝 c) (hmem : Ioo (-1 : ℝ) 1 ∈ l) (hc : c = 1 ∨ c = -1) :
    Tendsto (fun x ↦ (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) * (g x * q.eval x)) l (𝓝 0) := by
  obtain ⟨σ, hσ, τ, hτ, M, hM⟩ := exists_sq_le_of_memLp_deriv hα hβ hg hg'
  have hA : 0 < 2 * (α + 1) - σ := by linarith
  have hB : 0 < 2 * (β + 1) - τ := by linarith
  set H : ℝ → ℝ := fun x ↦ √(M * q.eval x ^ 2 *
    ((1 - x) ^ (2 * (α + 1) - σ) * (1 + x) ^ (2 * (β + 1) - τ)))
  have hH : Continuous H := by
    have h₁ : Continuous fun x : ℝ ↦ (1 - x) ^ (2 * (α + 1) - σ) :=
      (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).rpow_const fun _ ↦ .inr hA.le
    have h₂ : Continuous fun x : ℝ ↦ (1 + x) ^ (2 * (β + 1) - τ) :=
      (by fun_prop : Continuous fun x : ℝ ↦ 1 + x).rpow_const fun _ ↦ .inr hB.le
    exact ((continuous_const.mul (q.continuous.pow 2)).mul (h₁.mul h₂)).sqrt
  have hHc : H c = 0 := by
    rcases hc with rfl | rfl <;> simp [H, hA.ne', hB.ne']
  refine squeeze_zero_norm' ?_ (hHc ▸ (hH.tendsto c).mono_left hl)
  filter_upwards [hmem] with x hx
  have hx₁ : 0 < 1 - x := by linarith [hx.2]
  have hx₂ : 0 < 1 + x := by linarith [hx.1]
  refine abs_le_sqrt ?_
  have h := mul_le_mul_of_nonneg_left (hM x hx) (mul_nonneg (sq_nonneg (q.eval x))
    (mul_pos (rpow_pos_of_pos hx₁ (2 * (α + 1))) (rpow_pos_of_pos hx₂ (2 * (β + 1)))).le)
  simp only [rpow_sub hx₁, rpow_sub hx₂, rpow_neg hx₁.le, rpow_neg hx₂.le, two_mul,
    rpow_add hx₁, rpow_add hx₂] at h ⊢
  convert h using 1 <;> ring

/-- **Integration by parts for the Jacobi measures.** The integral of `g' q` with parameters
`α + 1` and `β + 1` is the integral of `g ((α - β + (α + β + 2) x) q - (1 - x ^ 2) q')` with
parameters `α` and `β`, for every polynomial `q`. There are no boundary terms.
Here `α, β > -1` and `g'` is the derivative of `g` on `(-1, 1)`, square integrable for
`jacobiMeasure (α + 1) (β + 1)`. -/
theorem integral_mul_eval_jacobiMeasure_add_one_add_one (hα : -1 < α) (hβ : -1 < β)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : MemLp g' 2 (jacobiMeasure (α + 1) (β + 1))) (q : ℝ[X]) :
    ∫ x, g' x * q.eval x ∂jacobiMeasure (α + 1) (β + 1) =
      ∫ x, g x * ((C (α - β) + C (α + β + 2) * X) * q - (1 - X ^ 2) * derivative q).eval x
        ∂jacobiMeasure α β := by
  set r := (C (α - β) + C (α + β + 2) * X) * q - (1 - X ^ 2) * derivative q
  have hα' : -1 < α + 1 := by linarith
  have hβ' : -1 < β + 1 := by linarith
  set F : ℝ → ℝ := fun x ↦ (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) * (g x * q.eval x)
  have hF (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt F
      ((1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) * (g' x * q.eval x) -
        (1 - x) ^ α * (1 + x) ^ β * (g x * r.eval x)) x := by
    have hx₁ : 1 - x ≠ 0 := by linarith [hx.2]
    have hx₂ : 1 + x ≠ 0 := by linarith [hx.1]
    have h := ((((hasDerivAt_id x).const_sub 1).rpow_const (p := α + 1) (.inl hx₁)).mul
      (((hasDerivAt_id x).const_add 1).rpow_const (p := β + 1) (.inl hx₂))).mul
        ((hg x hx).mul (q.hasDerivAt x))
    refine h.congr_deriv ?_
    simp only [id, Pi.mul_apply, r, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_one,
      eval_pow, add_sub_cancel_right, rpow_add_one hx₁, rpow_add_one hx₂]
    ring
  have hi₁ := integrable_jacobiMeasure_iff.1 (hg'.integrable_mul
    ((isOrthogonalityMeasure_jacobiMeasure hα' hβ').memLp_eval (p := 2) ENNReal.ofNat_ne_top q))
  have hi₂ := integrable_jacobiMeasure_iff.1
    ((memLp_two_jacobiMeasure_of_hasDerivAt hα hβ hg hg').integrable_mul
      ((isOrthogonalityMeasure_jacobiMeasure hα hβ).memLp_eval (p := 2) ENNReal.ofNat_ne_top r))
  simp only [smul_eq_mul, Pi.mul_apply] at hi₁ hi₂
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num) hF
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).2 (hi₁.sub hi₂))
    (tendsto_mul_mul_eval_nhds_zero hα hβ hg hg' q (-1) nhdsWithin_le_nhds
      (Ioo_mem_nhdsGT (by norm_num)) (.inr rfl))
    (tendsto_mul_mul_eval_nhds_zero hα hβ hg hg' q 1 nhdsWithin_le_nhds
      (Ioo_mem_nhdsLT (by norm_num)) (.inl rfl))
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    integral_sub hi₁ hi₂, sub_self, sub_eq_zero] at h
  simpa only [integral_jacobiMeasure, smul_eq_mul] using h

/-- Integration by parts against the derivative of a Jacobi polynomial. By the Jacobi differential
equation the polynomial factor on the right is a multiple of the Jacobi polynomial itself.
Here `α, β > -1` and `g'` is the derivative of `g` on `(-1, 1)`, square integrable for
`jacobiMeasure (α + 1) (β + 1)`. -/
theorem integral_mul_eval_derivative_jacobi_jacobiMeasure (hα : -1 < α) (hβ : -1 < β)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : MemLp g' 2 (jacobiMeasure (α + 1) (β + 1))) (n : ℕ) :
    ∫ x, g' x * (derivative (jacobi α β n)).eval x ∂jacobiMeasure (α + 1) (β + 1) =
      n * (n + α + β + 1) * ∫ x, g x * (jacobi α β n).eval x ∂jacobiMeasure α β := by
  have h : (C (α - β) + C (α + β + 2) * X) * derivative (jacobi α β n) -
      (1 - X ^ 2) * derivative (derivative (jacobi α β n)) =
        C (n * (n + α + β + 1)) * jacobi α β n := by
    have := one_sub_X_sq_mul_derivative_derivative_jacobi α β n
    rw [← neg_sub α β, C_neg] at this
    linear_combination -this
  rw [integral_mul_eval_jacobiMeasure_add_one_add_one hα hβ hg hg', h, ← integral_const_mul]
  simp only [eval_C_mul, mul_left_comm]

/-! ### The Poincaré inequality -/

/-- **Poincaré inequality for the Jacobi measures.** If `g` is orthogonal to the Jacobi polynomials
of degree less than `n`, then `n (n + α + β + 1) ∫ g²` is at most `∫ g'²`, where the second integral
has parameters `α + 1` and `β + 1`. There is equality for `g = Pₙ^{(α,β)}`.
Here `α, β > -1` and `g'` is the derivative of `g` on `(-1, 1)`, square integrable for
`jacobiMeasure (α + 1) (β + 1)`. -/
theorem mul_integral_sq_jacobiMeasure_le (hα : -1 < α) (hβ : -1 < β)
    (hg : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : MemLp g' 2 (jacobiMeasure (α + 1) (β + 1))) {n : ℕ}
    (horth : ∀ k < n, ∫ x, g x * (jacobi α β k).eval x ∂jacobiMeasure α β = 0) :
    n * (n + α + β + 1) * ∫ x, g x ^ 2 ∂jacobiMeasure α β ≤
      ∫ x, g' x ^ 2 ∂jacobiMeasure (α + 1) (β + 1) := by
  set μ' := jacobiMeasure (α + 1) (β + 1)
  set p' : ℕ → ℝ[X] := fun k ↦ derivative (jacobi α β k)
  have hμ' := isOrthogonalityMeasure_jacobiMeasure (α := α + 1) (β := β + 1) (by linarith)
    (by linarith)
  -- The derivatives of the Jacobi polynomials are orthogonal for `μ'`.
  have hp (j k : ℕ) : pairing μ' (p' j) (p' k) =
      k * (k + α + β + 1) * if j = k then jacobiNormSq α β k else 0 := by
    rw [pairing_def, ← integral_jacobi_mul_jacobi_jacobiMeasure hα hβ]
    exact integral_mul_eval_derivative_jacobi_jacobiMeasure hα hβ
      (fun x _ ↦ (jacobi α β j).hasDerivAt x) (hμ'.memLp_eval ENNReal.ofNat_ne_top _) k
  have hsum := hasSum_norm_integral_mul_jacobi_sq hα hβ
    (memLp_two_jacobiMeasure_of_hasDerivAt hα hβ hg hg')
  simp only [Algebra.algebraMap_self_apply, Real.norm_eq_abs, sq_abs] at hsum
  refine hasSum_le_of_sum_le (hsum.mul_left _) fun s ↦
    (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_normSq_mul_sq_le_integral_sq (p := p') (s := s)
      (fun i _ j _ hij ↦ (hp i j).trans (by rw [ite_eq_right hij, mul_zero])) hg')
  rw [normSq_def, hp, ite_eq_left rfl,
    integral_mul_eval_derivative_jacobi_jacobiMeasure hα hβ hg hg']
  rcases lt_or_ge k n with hk | hk
  · simp [horth k hk]
  rcases k.eq_zero_or_pos with rfl | hk0
  · simp [Nat.le_zero.1 hk]
  have hh := jacobiNormSq_pos hα hβ k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkn : (n : ℝ) ≤ k := by exact_mod_cast hk
  have : 0 < (k : ℝ) * (k + α + β + 1) := mul_pos (by linarith) (by linarith)
  have hle : (n : ℝ) * (n + α + β + 1) ≤ k * (k + α + β + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hkn)
      (by linarith [n.cast_nonneg (α := ℝ)] : (0 : ℝ) ≤ k + n + α + β + 1)]
  refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
  field_simp

variable {N : ℕ}

/-- If the derivative chain starts orthogonal to polynomials of degree at most `N` and its
last term is square integrable for the shifted measure, then for `j ≤ m`, `D j` is orthogonal
to every polynomial `q` with `q.natDegree + j ≤ N` for the corresponding shifted measure. -/
theorem integral_mul_eval_jacobiMeasure_eq_zero_of_forall_hasDerivAt
    (hα : -1 < α) (hβ : -1 < β) {D : ℕ → ℝ → ℝ}
    {m : ℕ} (hD : ∀ j < m, ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hm : MemLp (D m) 2 (jacobiMeasure (α + m) (β + m)))
    (h0 : ∀ q : ℝ[X], q.natDegree ≤ N → ∫ x, D 0 x * q.eval x ∂jacobiMeasure α β = 0)
    {j : ℕ} (hj : j ≤ m) {q : ℝ[X]} (hq : q.natDegree + j ≤ N) :
    ∫ x, D j x * q.eval x ∂jacobiMeasure (α + j) (β + j) = 0 := by
  induction j generalizing q with
  | zero => simpa using h0 q hq
  | succ j ih =>
    have := j.cast_nonneg (α := ℝ)
    have hL := memLp_two_jacobiMeasure_of_forall_hasDerivAt hα hβ hD hm hj
    simp only [Nat.cast_add_one, ← add_assoc] at hL ⊢
    rw [integral_mul_eval_jacobiMeasure_add_one_add_one (by linarith) (by linarith) (hD j hj) hL]
    refine ih (by omega) ?_
    refine (add_le_add_left ((natDegree_sub_le _ _).trans
      (max_le (c := q.natDegree + 1) ?_ ?_)) j).trans (by omega)
    · exact (natDegree_mul_le_of_le (m := 1) (by compute_degree) le_rfl).trans (by omega)
    · rcases eq_or_ne q.natDegree 0 with h | h
      · simp [derivative_of_natDegree_zero h]
      · exact (natDegree_mul_le_of_le (m := 2) (by compute_degree)
          (natDegree_derivative_le q)).trans (by omega)

/-- Iterated Poincaré inequality for `α, β > -1`. Let `D` be a derivative chain on `(-1, 1)`,
measuring each `D j` with Jacobi parameters `α + j`, `β + j`. Suppose `D m` is square integrable
and `D 0` is orthogonal to all polynomials of degree at most `N`. For `l ≤ k ≤ m` and `k ≤ N + 1`,
`∏_{l ≤ j < k} (N + 1 - j)(N + α + β + 2 + j)` times the squared norm of `D l` is at most
the squared norm of `D k`. -/
theorem prod_mul_integral_sq_jacobiMeasure_le (hα : -1 < α) (hβ : -1 < β) {D : ℕ → ℝ → ℝ}
    {m : ℕ} (hD : ∀ j < m, ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (D j) (D (j + 1) x) x)
    (hm : MemLp (D m) 2 (jacobiMeasure (α + m) (β + m)))
    (h0 : ∀ q : ℝ[X], q.natDegree ≤ N → ∫ x, D 0 x * q.eval x ∂jacobiMeasure α β = 0)
    {l k : ℕ} (hkN : k ≤ N + 1) (hlk : l ≤ k) (hk : k ≤ m) :
    (∏ j ∈ Finset.Ico l k, ((N + 1 - j : ℝ) * (N + α + β + 2 + j))) *
        ∫ x, D l x ^ 2 ∂jacobiMeasure (α + l) (β + l) ≤
      ∫ x, D k x ^ 2 ∂jacobiMeasure (α + k) (β + k) := by
  induction k, hlk using Nat.le_induction with
  | base => simp
  | succ k hlk ih =>
    have hkN : k ≤ N := by omega
    have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
    have := k.cast_nonneg (α := ℝ)
    have hL := memLp_two_jacobiMeasure_of_forall_hasDerivAt hα hβ hD hm hk
    simp only [Nat.cast_add_one, ← add_assoc] at hL ⊢
    have h := mul_integral_sq_jacobiMeasure_le (n := N + 1 - k) (by linarith) (by linarith)
      (hD k hk) hL fun i hi ↦
        integral_mul_eval_jacobiMeasure_eq_zero_of_forall_hasDerivAt hα hβ hD hm h0 (by omega)
          (by have := natDegree_jacobi_le (α + k) (β + k) i; omega)
    rw [Nat.cast_sub (by omega), Nat.cast_add_one] at h
    rw [Finset.prod_Ico_succ_top hlk, mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (ih (by omega) (by omega))
      (mul_nonneg (by linarith) (by linarith))).trans ((le_of_eq ?_).trans h)
    ring

end Polynomial
