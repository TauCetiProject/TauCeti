/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Parity
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Polynomial.EvenComp
import TauCeti.Analysis.OrthogonalPolynomials.Map

/-!
# Quadratic substitution in the orthogonal polynomials of an even measure

The monic orthogonal polynomials of an even measure `μ` on `ℝ` split into two systems in the
variable `x²`: those of even degree `2n` are `rₙ(x²)`, where `rₙ` is the monic orthogonal polynomial
of degree `n` of the image of `μ` under `x ↦ x²`, and those of odd degree `2n + 1` are `x sₙ(x²)`,
where `sₙ` belongs to the image of `x² dμ`. For the monic system of the Gram–Schmidt recursion this
holds for every even measure, with the conventions of `TauCeti.OrthogonalPolynomials.monic` where
moments are infinite or the support is finite. For finite moments and at least `2n`
support points, an affine change gives the analogous formulas for `2x² - 1` with factor `2⁻ⁿ`.
This includes every even orthogonality measure.

## Main results

* `TauCeti.OrthogonalPolynomials.monic_even_odd`: the reduction for `x²`.
* `TauCeti.OrthogonalPolynomials.monic_even_odd_two_sq_sub_one`: the reduction for `2x² - 1`.
* `monic_even_odd_two_sq_sub_one_of_le_encard`: the shifted formula for finite moments and at
  least `2n` support points.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 8.1, p. 41.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.18, p. 7.
-/

public section

open MeasureTheory Polynomial
open scoped ENNReal

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

/-! ## The substitution in the polynomials -/

private theorem pairing_map_sq (μ : Measure ℝ) (p q : ℝ[X]) :
    pairing (μ.map fun x ↦ x ^ 2) p q = pairing μ (p.comp (X ^ 2)) (q.comp (X ^ 2)) := by
  have h := pairing_map_eval μ (X ^ 2) p q
  simpa only [eval_pow, eval_X] using h

private theorem pairing_map_sq_withDensity_sq (μ : Measure ℝ) (p q : ℝ[X]) :
    pairing ((μ.withDensity fun x ↦ ENNReal.ofReal (x ^ 2)).map fun x ↦ x ^ 2) p q =
      pairing μ (X * p.comp (X ^ 2)) (X * q.comp (X ^ 2)) := by
  have h := pairing_X_pow_mul_X_pow_mul μ 1 (p.comp (X ^ 2)) (q.comp (X ^ 2))
  simp only [pow_one, mul_one, eval_pow, eval_X, abs_sq] at h
  rw [pairing_map_sq, h]

/-- **Quadratic substitution (DLMF 18.2.22, in measure form).** The monic orthogonal polynomials
of an even measure `μ` are `rₙ(x²)` in degree `2n` and `x sₙ(x²)` in degree `2n + 1`, where `rₙ` and
`sₙ` are the monic orthogonal polynomials of the images of `μ` and of `x² dμ` under `x ↦ x²`. -/
theorem monic_even_odd (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) :
    monic μ (2 * n) = (monic (μ.map fun x ↦ x ^ 2) n).comp (X ^ 2) ∧
      monic μ (2 * n + 1) =
        X * (monic ((μ.withDensity fun x ↦ ENNReal.ofReal (x ^ 2)).map fun x ↦ x ^ 2) n).comp
          (X ^ 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hX (k : ℕ) : (X ^ (2 * k) : ℝ[X]) = (X ^ k : ℝ[X]).comp (X ^ 2) := by
      rw [X_pow_comp, pow_mul]
    have split (g : ℕ → ℝ[X]) :
        ∑ k : Fin (2 * n), g k = ∑ j : Fin n, (g (2 * j.val) + g (2 * j.val + 1)) := by
      rw [← Finset.sum_range g, Finset.sum_range_two_mul, ← Finset.sum_add_distrib,
        Finset.sum_range]
    have hzero (p q : ℝ[X]) :
        pairing μ (p.comp (X ^ 2)) (X * q.comp (X ^ 2)) = 0 :=
      pairing_eq_zero_of_comp_neg heven (comp_sq_comp_neg _) (X_mul_comp_sq_comp_neg _)
    have hE : monic μ (2 * n) = (monic (μ.map fun x ↦ x ^ 2) n).comp (X ^ 2) := by
      rw [monic_def, monic_def _ n, sub_comp, sum_comp, ← hX]
      rw [split fun k ↦ (pairing μ (X ^ (2 * n)) (monic μ k) /
        pairing μ (monic μ k) (monic μ k)) • monic μ k]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      obtain ⟨h₀, h₁⟩ := ih j j.isLt
      rw [h₀, h₁, hX, hzero]
      simp only [zero_div, zero_smul, add_zero, pairing_map_sq, smul_comp]
    refine ⟨hE, ?_⟩
    rw [monic_def, monic_def _ n, sub_comp, sum_comp, mul_sub, ← hX, ← pow_succ']
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [split fun k ↦ (pairing μ (X ^ (2 * n + 1)) (monic μ k) /
      pairing μ (monic μ k) (monic μ k)) • monic μ k]
    rw [pow_succ', hX, hE, Finset.mul_sum]
    rw [pairing_comm μ (X * _), hzero]
    simp only [zero_div, zero_smul, add_zero]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    obtain ⟨h₀, h₁⟩ := ih j j.isLt
    rw [h₀, h₁, pairing_comm μ (X * _) ((monic _ _).comp _), hzero]
    simp only [zero_div, zero_smul, zero_add, pairing_map_sq_withDensity_sq, smul_comp,
      mul_smul_comm]

private theorem comp_sq_affine {ν : Measure ℝ} {n : ℕ}
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν)
    (hpos : ∀ k < n, 0 < pairing (ν.map fun x ↦ x ^ 2)
      (monic (ν.map fun x ↦ x ^ 2) k) (monic (ν.map fun x ↦ x ^ 2) k)) :
    (monic (ν.map fun x ↦ x ^ 2) n).comp (X ^ 2) =
        C (2 ^ n)⁻¹ * (monic (ν.map fun x ↦ 2 * x ^ 2 - 1) n).comp (2 * X ^ 2 - 1) := by
  set ρ := ν.map fun x ↦ x ^ 2
  have hm (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) ρ := by
    have h := integrable_pow_map_eval hint (X ^ 2) k
    simpa only [ρ, eval_pow, eval_X] using h
  have hn : (n : ℕ∞) ≤ ρ.support.encard := by
    cases n with
    | zero => simp
    | succ m =>
      have h := (normSq_monic_pos_iff hm (n := m)).1 (by
        rw [normSq_def]
        exact hpos m m.lt_succ_self)
      exact_mod_cast Order.add_one_le_of_lt h
  have h := monic_map_affine_comp hm hn 2 (-1)
  have hP : (C 2 * X + C (-1) : ℝ[X]).comp (X ^ 2) = 2 * X ^ 2 - 1 := by
    rw [add_comp, C_mul_comp, X_comp, C_comp, C_neg, C_1, map_ofNat, sub_eq_add_neg]
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  have h' := congrArg (fun p : ℝ[X] ↦ C (2 ^ n)⁻¹ * p.comp (X ^ 2)) h
  simp only [mul_comp, C_comp, ← mul_assoc, ← C_mul, comp_assoc, hP] at h'
  rw [inv_mul_cancel₀ (by positivity), C_1, one_mul] at h'
  rw [← h']
  simp only [Function.comp_def, sub_eq_add_neg]

/-- Let `μ` be an even measure with finite moments and at least `2n` support points.
Its monic orthogonal polynomials are `2⁻ⁿ rₙ(2x² - 1)` in degree `2n` and
`2⁻ⁿ x sₙ(2x² - 1)` in degree `2n + 1`, where `rₙ` and `sₙ` are the degree-`n` monic
orthogonal polynomials of the images of `μ` and `x² dμ` under `x ↦ 2x² - 1`, respectively. -/
theorem monic_even_odd_two_sq_sub_one_of_le_encard
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (heven : μ.map (fun x ↦ -x) = μ) {n : ℕ} (hn : ((2 * n : ℕ) : ℕ∞) ≤ μ.support.encard) :
    monic μ (2 * n) =
        C (2 ^ n)⁻¹ * (monic (μ.map fun x ↦ 2 * x ^ 2 - 1) n).comp (2 * X ^ 2 - 1) ∧
      monic μ (2 * n + 1) =
        X * (C (2 ^ n)⁻¹ * (monic ((μ.withDensity fun x ↦ ENNReal.ofReal (x ^ 2)).map
          fun x ↦ 2 * x ^ 2 - 1) n).comp (2 * X ^ 2 - 1)) := by
  have hw (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k)
      (μ.withDensity fun x ↦ ENNReal.ofReal (x ^ 2)) := by
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
    simpa [ENNReal.toReal_ofReal (sq_nonneg _), pow_add] using hint (2 + k)
  rw [(monic_even_odd heven n).1, (monic_even_odd heven n).2]
  refine ⟨comp_sq_affine hint ?_, congrArg (X * ·) (comp_sq_affine hw ?_)⟩
  · intro k hk
    rw [pairing_map_sq, ← (monic_even_odd heven k).1]
    exact pairing_monic_self_pos hint ((Nat.cast_lt.2 (by omega : 2 * k < 2 * n)).trans_le hn)
  · intro k hk
    rw [pairing_map_sq_withDensity_sq, ← (monic_even_odd heven k).2]
    exact pairing_monic_self_pos hint
      ((Nat.cast_lt.2 (by omega : 2 * k + 1 < 2 * n)).trans_le hn)

/-- **Quadratic substitution (DLMF 18.2.23, in measure form).** The monic orthogonal polynomials
of an even orthogonality measure `μ` are `2⁻ⁿ rₙ(2x² - 1)` in degree `2n` and `2⁻ⁿ x sₙ(2x² - 1)` in
degree `2n + 1`, where `rₙ` and `sₙ` are the monic orthogonal polynomials of the images of `μ` and
of `x² dμ` under `x ↦ 2x² - 1`. -/
theorem monic_even_odd_two_sq_sub_one (hμ : IsOrthogonalityMeasure μ)
    (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) :
    monic μ (2 * n) =
        C (2 ^ n)⁻¹ * (monic (μ.map fun x ↦ 2 * x ^ 2 - 1) n).comp (2 * X ^ 2 - 1) ∧
      monic μ (2 * n + 1) =
        X * (C (2 ^ n)⁻¹ * (monic ((μ.withDensity fun x ↦ ENNReal.ofReal (x ^ 2)).map
          fun x ↦ 2 * x ^ 2 - 1) n).comp (2 * X ^ 2 - 1)) := by
  exact monic_even_odd_two_sq_sub_one_of_le_encard hμ.integrable_pow heven
    (hμ.natCast_le_encard_support _)

end TauCeti.OrthogonalPolynomials
