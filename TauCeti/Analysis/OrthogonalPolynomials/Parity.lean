/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthogonal polynomials of reflected and of even measures

Reflecting a measure `μ` on `ℝ` in the origin replaces its monic orthogonal polynomials `pₙ(x)` by
`(-1)ⁿ pₙ(-x)`, changes the sign of the recurrence coefficients `αₙ`, and keeps the `βₙ`. Hence for
an even measure, `μ.map (fun x ↦ -x) = μ`, the polynomial `pₙ` has the parity of `n`, and `αₙ = 0`.
For the monic system of the Gram–Schmidt recursion these statements hold for every measure, with
the conventions of `TauCeti.OrthogonalPolynomials.monic` where moments are infinite or the support
is finite.

## Main results

* `TauCeti.OrthogonalPolynomials.pairing_map_neg`: the pairing of a reflected measure.
* `TauCeti.OrthogonalPolynomials.monic_map_neg`, `alpha_map_neg`, `beta_map_neg`: the monic system
  of a reflected measure and its recurrence coefficients.
* `TauCeti.OrthogonalPolynomials.monic_comp_neg`, `orthonormal_comp_neg`: parity for an even
  measure; `eval_neg_monic` is the pointwise form (DLMF 18.2.21).
* `TauCeti.OrthogonalPolynomials.alpha_eq_zero`: `αₙ = 0` for an even measure.
* `TauCeti.OrthogonalPolynomials.IsOrthogonal.comp_neg`, `IsOrthogonal.recB_eq_zero`: the same for
  every orthogonal system, if the moments are finite.
* `TauCeti.OrthogonalPolynomials.IsOrthogonal.normSq_eq_zero_of_encard_support_lt`: `hₙ = 0` if the
  support has fewer than `n` points, for every measure.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 4.3, p. 21.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.17, p. 6.
* *NIST Digital Library of Mathematical Functions*, 18.2.21, <https://dlmf.nist.gov/18.2.E21>.
* B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
  `DLMF/OrthogonalPolynomials/GeneralIdentities.lean`, has the parity of every orthogonal system
  (`symmetric_measure_parity`), with a different proof.
-/

public section

open MeasureTheory Polynomial

namespace TauCeti.OrthogonalPolynomials

/-- The factor `(-1) ^ n` as a constant polynomial. -/
private theorem neg_one_pow_eq_C (n : ℕ) : ((-1) ^ n : ℝ[X]) = C ((-1) ^ n) := by simp

/-! ## Reflected measures -/

section Reflection

variable (μ : Measure ℝ)

/-- The pairing of the reflected measure is the pairing of the reflected polynomials. -/
theorem pairing_map_neg (p q : ℝ[X]) :
    pairing (μ.map fun x ↦ -x) p q = pairing μ (p.comp (-X)) (q.comp (-X)) := by
  rw [pairing_def, pairing_def]
  refine ((MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map _).trans ?_
  simp [eval_comp]

/-- The monic orthogonal polynomials of the reflected measure are `(-1)ⁿ pₙ(-x)`. -/
theorem monic_map_neg (n : ℕ) :
    monic (μ.map fun x ↦ -x) n = (-1) ^ n * (monic μ n).comp (-X) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [monic_def, monic_def μ n, sub_comp, mul_sub, X_pow_comp, sum_comp, Finset.mul_sum]
    congr 1
    · rw [← mul_pow, neg_one_mul, neg_neg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (monic (μ.map fun x ↦ -x) k).comp (-X) = C ((-1) ^ (k : ℕ)) * monic μ k := by
      rw [ih k k.isLt, neg_one_pow_eq_C, mul_comp, C_comp, comp_assoc]
      simp
    have hs : ((-1) ^ (k : ℕ) * (-1) ^ (k : ℕ) : ℝ) = 1 := by simp [← mul_pow]
    rw [pairing_map_neg, pairing_map_neg, hk, X_pow_comp, neg_pow, ih k k.isLt, smul_comp]
    simp only [neg_one_pow_eq_C, pairing_C_mul_left, pairing_C_mul_right, smul_eq_C_mul,
      ← mul_assoc, ← C_mul, hs, one_mul]
    congr 2
    linear_combination (-1) ^ n * pairing μ (X ^ n) (monic μ k) /
      pairing μ (monic μ k) (monic μ k) * hs

/-- Reflection keeps the squared norms `hₙ` of the monic orthogonal polynomials. -/
theorem normSq_monic_map_neg (n : ℕ) :
    normSq (μ.map fun x ↦ -x) (monic (μ.map fun x ↦ -x)) n = normSq μ (monic μ) n := by
  rw [normSq_def, normSq_def, monic_map_neg, pairing_map_neg, neg_one_pow_eq_C, mul_comp, C_comp,
    comp_assoc, pairing_C_mul_left, pairing_C_mul_right, ← mul_assoc, ← mul_pow]
  simp

/-- Reflection changes the sign of the integrals `∫ x pₙ(x)² dμ`. -/
theorem normSqX_monic_map_neg (n : ℕ) :
    normSqX (μ.map fun x ↦ -x) (monic (μ.map fun x ↦ -x)) n = -normSqX μ (monic μ) n := by
  rw [normSqX_eq_pairing, normSqX_eq_pairing, monic_map_neg, pairing_map_neg, neg_one_pow_eq_C,
    mul_comp, mul_comp, C_comp, X_comp, comp_assoc, mul_left_comm, pairing_C_mul_left,
    pairing_C_mul_right, ← mul_assoc, ← mul_pow]
  simp

/-- Reflection changes the sign of the recurrence coefficients `αₙ`. -/
theorem alpha_map_neg (n : ℕ) : alpha (μ.map fun x ↦ -x) n = -alpha μ n := by
  rw [alpha_def, alpha_def, normSqX_monic_map_neg, normSq_monic_map_neg, neg_div]

/-- Reflection keeps the recurrence coefficients `βₙ`. -/
theorem beta_map_neg (n : ℕ) : beta (μ.map fun x ↦ -x) n = beta μ n := by
  simp only [beta_def, normSq_monic_map_neg]

end Reflection

/-! ## Even measures -/

variable {μ : Measure ℝ}

/-- **Parity (DLMF 18.2.21)**: for an even measure, `pₙ(-x) = (-1)ⁿ pₙ(x)` for the monic orthogonal
polynomials, as an identity of polynomials. -/
theorem monic_comp_neg (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) :
    (monic μ n).comp (-X) = (-1) ^ n * monic μ n := by
  conv_rhs => rw [← heven, monic_map_neg, ← mul_assoc, ← mul_pow]
  simp

/-- **Parity (DLMF 18.2.21)**, pointwise: `pₙ(-x) = (-1)ⁿ pₙ(x)` for the monic orthogonal
polynomials of an even measure. -/
theorem eval_neg_monic (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) (x : ℝ) :
    (monic μ n).eval (-x) = (-1) ^ n * (monic μ n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (monic_comp_neg heven n)

/-- The orthonormal polynomials of an even measure have the parity of their degree. -/
theorem orthonormal_comp_neg (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) :
    (orthonormal μ n).comp (-X) = (-1) ^ n * orthonormal μ n := by
  rw [orthonormal_def, mul_comp, C_comp, monic_comp_neg heven, mul_left_comm]

/-- For an even measure the recurrence coefficients `αₙ` vanish. -/
theorem alpha_eq_zero (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) : alpha μ n = 0 := by
  have h := alpha_map_neg μ n
  rw [heven] at h
  linarith

namespace IsOrthogonal

variable {p : ℕ → ℝ[X]}

/-- **Parity (DLMF 18.2.21)** for every orthogonal system: if `μ` is even with finite moments and
its support has at least `n` points, then `pₙ(-x) = (-1)ⁿ pₙ(x)`. -/
theorem comp_neg (hp : IsOrthogonal μ p) (hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (heven : μ.map (fun x ↦ -x) = μ) {n : ℕ} (hn : (n : ℕ∞) ≤ μ.support.encard) :
    (p n).comp (-X) = (-1) ^ n * p n := by
  rw [hp.eq_C_leadingCoeff_mul_monic hint hn, mul_comp, C_comp, monic_comp_neg heven,
    mul_left_comm]

/-- If the support of `μ` has fewer than `n` points, then the squared norm `hₙ` of every orthogonal
system is `0`. No moment need be finite; if `pₙ²` is not integrable, then `hₙ = 0` by convention. -/
theorem normSq_eq_zero_of_encard_support_lt (hp : IsOrthogonal μ p) {n : ℕ}
    (hn : μ.support.encard < n) : normSq μ p n = 0 := by
  have hfin : μ.support.Finite := Set.finite_of_encard_le_coe hn.le
  rw [normSq_def]
  by_cases hi : Integrable (fun x ↦ (p n).eval x * (p n).eval x) μ
  swap
  · rw [pairing_def, integral_undef hi]
  -- On the finite support `pₙ q` is dominated by a multiple of `pₙ²`.
  have hint (q : ℝ[X]) : Integrable (fun x ↦ (p n).eval x * q.eval x) μ := by
    obtain ⟨c, hc⟩ := (hfin.image fun x ↦ ‖q.eval x / (p n).eval x‖).bddAbove
    refine (hi.const_mul c).mono' (by fun_prop) ?_
    filter_upwards [Measure.support_mem_ae] with x hx
    rcases eq_or_ne ((p n).eval x) 0 with h₀ | h₀
    · simp [h₀]
    calc ‖(p n).eval x * q.eval x‖ = ‖q.eval x / (p n).eval x‖ * ((p n).eval x * (p n).eval x) := by
          rw [← Real.norm_of_nonneg (mul_self_nonneg ((p n).eval x)), ← norm_mul]
          congr 1
          field
      _ ≤ c * ((p n).eval x * (p n).eval x) :=
          mul_le_mul_of_nonneg_right (hc ⟨x, hx, rfl⟩) (mul_self_nonneg _)
  -- So the pairing with `pₙ` is linear, and vanishes on the polynomials of degree less than `n`.
  let L : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := pairing μ (p n)
      map_add' := fun q r ↦ by
        simp only [pairing_def, eval_add, mul_add]
        exact integral_add (hint q) (hint r)
      map_smul' := fun c q ↦ pairing_smul_right μ c (p n) q }
  have hL : degreeLT ℝ n ≤ L.ker := by
    rw [← hp.span_image_Iio, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact hp.pairing_eq_zero n k (ne_of_gt hk)
  -- Reduce `pₙ` modulo the nodal polynomial `w` of the support, which vanishes on the support.
  set w := Lagrange.nodal hfin.toFinset (id : ℝ → ℝ)
  have hdeg : w.degree < n := by
    rw [Lagrange.degree_nodal]
    exact_mod_cast hfin.encard_eq_coe_toFinset_card ▸ hn
  have hr : L (p n %ₘ w) = 0 :=
    hL (mem_degreeLT.2 ((degree_modByMonic_lt _ Lagrange.nodal_monic).trans hdeg))
  have hq : L (w * (p n /ₘ w)) = 0 := by
    refine (pairing_comm μ _ _).trans (pairing_eq_zero_of_forall_mem_support (fun x hx ↦ ?_) _)
    have h₀ : w.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) (hfin.mem_toFinset.2 hx)
    rw [eval_mul, h₀, zero_mul]
  calc L (p n) = L (p n %ₘ w + w * (p n /ₘ w)) := by rw [modByMonic_add_div]
    _ = 0 := by rw [map_add, hr, hq, add_zero]

/-- For an even measure with finite moments, the second-form recurrence coefficients `Bₙ` of every
orthogonal system vanish. -/
theorem recB_eq_zero (hp : IsOrthogonal μ p) (hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (heven : μ.map (fun x ↦ -x) = μ) (n : ℕ) : recB μ p n = 0 := by
  rw [recB_def]
  rcases le_or_gt (n : ℕ∞) μ.support.encard with hn | hn
  · have h : normSqX μ (monic μ) n = 0 := by
      have := normSqX_monic_map_neg μ n
      rw [heven] at this
      linarith
    rw [normSqX_eq_pairing] at h
    rw [normSqX_eq_pairing, hp.eq_C_leadingCoeff_mul_monic hint hn, mul_left_comm,
      pairing_C_mul_left, pairing_C_mul_right, h]
    simp
  · rw [hp.normSq_eq_zero_of_encard_support_lt hn, div_zero]

end IsOrthogonal

end TauCeti.OrthogonalPolynomials
