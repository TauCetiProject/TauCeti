/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.MeasureTheory.Measure.WithDensity.Folding
import TauCeti.MeasureTheory.Measure.WithDensity.Mul

/-!
# Quadratic substitution in the orthogonal polynomials of an even measure

The monic orthogonal polynomials of an even measure `μ` on `ℝ` split into two systems in the
variable `x²`: those of even degree `2n` are `rₙ(x²)`, where `rₙ` is the monic orthogonal polynomial
of degree `n` of the image of `μ` under `x ↦ x²`, and those of odd degree `2n + 1` are `x sₙ(x²)`,
where `sₙ` belongs to the image of `x² dμ`. For the monic system of the Gram–Schmidt recursion this
holds for every even measure, with the conventions of `TauCeti.OrthogonalPolynomials.monic` where
moments are infinite or the support is finite. An affine change of variable gives the same
statement for `2x² - 1`, the substitution that relates the Gegenbauer and the Jacobi polynomials.

## Main results

* `TauCeti.OrthogonalPolynomials.monic_even_odd`: the reduction for `x²`.
* `TauCeti.OrthogonalPolynomials.monic_even_odd_two_sq_sub_one`: the reduction for `2x² - 1`.
* `TauCeti.OrthogonalPolynomials.monic_map_affine_comp`: the monic orthogonal polynomials of the
  image of a measure under `x ↦ a x + b`.
* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.map_eval`: the image of an orthogonality
  measure under a nonconstant polynomial is an orthogonality measure.
* `TauCeti.OrthogonalPolynomials.map_sq_withDensity`, `map_sq_withDensity_sq`,
  `map_two_sq_sub_one_withDensity`, `map_two_sq_sub_one_withDensity_sq`: the image measures for
  `μ = v(x²) dx` on `ℝ` and for `μ = v(2x² - 1) dx` on `(-1, 1)` (DLMF 18.2.22, 18.2.23).

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. I,
  Theorem 8.1, p. 41.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.18, p. 7.
* *NIST Digital Library of Mathematical Functions*, 18.2.22 and 18.2.23,
  <https://dlmf.nist.gov/18.2.E22>.
-/

public section

open MeasureTheory Polynomial Set
open scoped ENNReal Pointwise

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ}

/-! ## Images under a polynomial -/

/-- The pairing of the image of `μ` under a polynomial `P` is the pairing of the compositions
with `P`. -/
theorem pairing_map_eval (μ : Measure ℝ) (P p q : ℝ[X]) :
    pairing (μ.map fun x ↦ P.eval x) p q = pairing μ (p.comp P) (q.comp P) := by
  rw [pairing_def, pairing_def, integral_map P.continuous.aemeasurable (by fun_prop)]
  simp only [eval_comp]

/-- The image of an orthogonality measure under a nonconstant polynomial is an orthogonality
measure. -/
theorem IsOrthogonalityMeasure.map_eval (hμ : IsOrthogonalityMeasure μ) {P : ℝ[X]}
    (hP : P.natDegree ≠ 0) : IsOrthogonalityMeasure (μ.map fun x ↦ P.eval x) := by
  refine isOrthogonalityMeasure_iff_pairing_self_pos.2 ⟨fun n ↦ ?_, fun q hq ↦ ?_⟩
  · refine (integrable_map_measure (continuous_pow n).aestronglyMeasurable
      P.continuous.aemeasurable).2 ?_
    simpa [Function.comp_def] using hμ.integrable_eval (P ^ n)
  · rw [pairing_map_eval]
    refine hμ.pairing_self_pos fun h ↦ ?_
    rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
    · exact hq h
    · exact hP (by rw [h, natDegree_C])

/-- **Affine change of variable.** Let `μ` have finite moments and at least `n` support points.
The monic orthogonal polynomial of degree `n` of the image of `μ` under `x ↦ a x + b`, taken at
`a x + b`, is `aⁿ` times that of `μ` at `x`. -/
theorem monic_map_affine_comp (hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) {n : ℕ}
    (hn : (n : ℕ∞) ≤ μ.support.encard) (a b : ℝ) :
    (monic (μ.map fun x ↦ a * x + b) n).comp (C a * X + C b) = C (a ^ n) * monic μ n := by
  have hP : (fun x : ℝ ↦ a * x + b) = fun x ↦ (C a * X + C b : ℝ[X]).eval x := by simp
  set ν := μ.map fun x ↦ a * x + b
  have hν (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) ν := by
    refine (integrable_map_measure (continuous_pow k).aestronglyMeasurable (by fun_prop)).2 ?_
    have := integrable_eval_mul_eval hint ((C a * X + C b) ^ k) 1
    simpa [Function.comp_def] using this
  rcases eq_or_ne a 0 with rfl | ha
  · -- the image is a point mass at `b`, and `p n` is orthogonal to `1`
    rcases n.eq_zero_or_pos with rfl | hn0
    · simp
    have h1 : 0 < pairing μ 1 1 := pairing_self_pos_of_natDegree_lt hint one_ne_zero
      ((by simpa using hn0 : ((1 : ℝ[X]).natDegree : ℕ∞) < n).trans_le hn)
    have h0 := pairing_map_eval μ (C 0 * X + C b) (monic ν n) 1
    rw [← hP, pairing_monic_eq_zero hν (by simpa using hn0), eq_comm, C_0,
      zero_mul, zero_add, comp_C, one_comp, ← mul_one (C _), pairing_C_mul_left] at h0
    rw [zero_pow hn0.ne', C_0, zero_mul, zero_mul, zero_add, comp_C,
      (mul_eq_zero_iff_right h1.ne').1 h0, C_0]
  · -- `a⁻ⁿ` times the left side is monic and orthogonal to all polynomials of lower degree
    have hdeg : (C a * X + C b : ℝ[X]).natDegree = 1 := natDegree_linear ha
    have hinv : (C a⁻¹ * (X - C b) : ℝ[X]).comp (C a * X + C b) = X := by
      simp [← mul_assoc, ← C_mul, ha]
    have key : C (a ^ n)⁻¹ * (monic ν n).comp (C a * X + C b) = monic μ n := by
      refine eq_monic hint hn ?_ ?_ fun q hq ↦ ?_
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by simp [hdeg]),
          (monic_monic ν n).leadingCoeff, natDegree_monic, leadingCoeff_linear ha, one_mul,
          inv_mul_cancel₀ (pow_ne_zero n ha)]
      · rw [natDegree_C_mul (inv_ne_zero (pow_ne_zero n ha)), natDegree_comp, hdeg,
          natDegree_monic, mul_one]
      · have hq' : q = (q.comp (C a⁻¹ * (X - C b))).comp (C a * X + C b) := by
          rw [comp_assoc, hinv, comp_X]
        have hdegq : (q.comp (C a⁻¹ * (X - C b))).natDegree < n := by
          rw [natDegree_comp, natDegree_C_mul (inv_ne_zero ha), natDegree_X_sub_C, mul_one]
          exact hq
        rw [pairing_C_mul_left, hq', ← pairing_map_eval, ← hP, pairing_monic_eq_zero hν hdegq,
          mul_zero]
    rw [← key, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (pow_ne_zero n ha), C_1, one_mul]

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

/-- For an even measure, the pairing of polynomials of opposite parity vanishes. -/
private theorem pairing_eq_zero_of_comp_neg (heven : μ.map (fun x ↦ -x) = μ) {p q : ℝ[X]}
    (hp : p.comp (-X) = p) (hq : q.comp (-X) = -q) : pairing μ p q = 0 := by
  have h := pairing_map_neg μ p q
  rw [heven, hp, hq, pairing_neg_right] at h
  linarith

private theorem comp_sq_comp_neg (p : ℝ[X]) : (p.comp (X ^ 2)).comp (-X) = p.comp (X ^ 2) := by
  rw [comp_assoc, X_pow_comp, neg_sq]

private theorem X_mul_comp_sq_comp_neg (p : ℝ[X]) :
    (X * p.comp (X ^ 2)).comp (-X) = -(X * p.comp (X ^ 2)) := by
  rw [mul_comp, X_comp, comp_sq_comp_neg, neg_mul]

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
    have hE : monic μ (2 * n) = (monic (μ.map fun x ↦ x ^ 2) n).comp (X ^ 2) := by
      rw [monic_def, monic_def _ n, sub_comp, sum_comp, ← hX,
        ← Finset.sum_range fun k ↦ (pairing μ (X ^ (2 * n)) (monic μ k) /
          pairing μ (monic μ k) (monic μ k)) • monic μ k, Finset.sum_range_two_mul,
        ← Finset.sum_add_distrib, Finset.sum_range]
      refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
      obtain ⟨h₀, h₁⟩ := ih j j.isLt
      rw [h₀, h₁, hX, pairing_eq_zero_of_comp_neg heven (comp_sq_comp_neg _)
        (X_mul_comp_sq_comp_neg _), zero_div, zero_smul, add_zero, ← pairing_map_sq,
        ← pairing_map_sq, smul_comp]
    refine ⟨hE, ?_⟩
    rw [monic_def, monic_def _ n, sub_comp, sum_comp, mul_sub, ← hX, ← pow_succ',
      ← Finset.sum_range fun k ↦ (pairing μ (X ^ (2 * n + 1)) (monic μ k) /
        pairing μ (monic μ k) (monic μ k)) • monic μ k, Finset.sum_range_succ,
      Finset.sum_range_two_mul, ← Finset.sum_add_distrib, Finset.sum_range,
      Finset.mul_sum, pow_succ', hX, hE,
      pairing_comm μ (X * _), pairing_eq_zero_of_comp_neg heven (comp_sq_comp_neg _)
        (X_mul_comp_sq_comp_neg _), zero_div, zero_smul, add_zero]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    obtain ⟨h₀, h₁⟩ := ih j j.isLt
    rw [h₀, h₁, pairing_comm μ (X * _) ((monic _ _).comp _),
      pairing_eq_zero_of_comp_neg heven (comp_sq_comp_neg _) (X_mul_comp_sq_comp_neg _), zero_div,
      zero_smul, zero_add, ← pairing_map_sq_withDensity_sq, ← pairing_map_sq_withDensity_sq,
      smul_comp, mul_smul_comm]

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
  have hdeg : (X ^ 2 : ℝ[X]).natDegree ≠ 0 := by simp
  -- both cases are the affine change of variable `2t - 1` in `t = x²`
  have key {ν : Measure ℝ} (hν : IsOrthogonalityMeasure ν) :
      (monic (ν.map fun x ↦ x ^ 2) n).comp (X ^ 2) =
        C (2 ^ n)⁻¹ * (monic (ν.map fun x ↦ 2 * x ^ 2 - 1) n).comp (2 * X ^ 2 - 1) := by
    have hsq : IsOrthogonalityMeasure (ν.map fun x ↦ x ^ 2) := by
      simpa only [eval_pow, eval_X] using hν.map_eval hdeg
    have h := monic_map_affine_comp hsq.integrable_pow (hsq.natCast_le_encard_support n) 2 (-1)
    have hP : (C 2 * X + C (-1) : ℝ[X]).comp (X ^ 2) = 2 * X ^ 2 - 1 := by
      rw [add_comp, C_mul_comp, X_comp, C_comp, C_neg, C_1, map_ofNat, sub_eq_add_neg]
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
    have h' := congrArg (fun p : ℝ[X] ↦ C (2 ^ n)⁻¹ * p.comp (X ^ 2)) h
    simp only [mul_comp, C_comp, ← mul_assoc, ← C_mul, comp_assoc, hP] at h'
    rw [inv_mul_cancel₀ (by positivity), C_1, one_mul] at h'
    rw [← h']
    simp only [Function.comp_def, sub_eq_add_neg]
  have hw : IsOrthogonalityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (x ^ 2)) := by
    have h := hμ.withDensity_abs_eval (pow_ne_zero 2 X_ne_zero)
    simpa only [eval_pow, eval_X, abs_sq] using h
  rw [(monic_even_odd heven n).1, (monic_even_odd heven n).2, key hμ, key hw]
  exact ⟨rfl, rfl⟩

/-! ## The image measures for a weight -/

/-- **The image of an even weight under `x ↦ x²` (DLMF 18.2.22).** The measure `v(x²) dx` on `ℝ`
is carried by squaring to `t^(-1/2) v(t) dt` on `(0, ∞)`. -/
theorem map_sq_withDensity (v : ℝ → ℝ≥0∞) :
    (volume.withDensity fun x ↦ v (x ^ 2)).map (fun x ↦ x ^ 2) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        fun t ↦ ENNReal.ofReal (t ^ (-1 / 2 : ℝ)) * v t := by
  have himage : (fun x : ℝ ↦ x ^ 2) '' Ioi 0 = Ioi 0 :=
    Real.sqPartialHomeomorph.image_source_eq_target
  have hvol : (volume : Measure ℝ) = volume.restrict (Ioi 0) + volume.restrict (-Ioi 0) := by
    rw [neg_Ioi, neg_zero, Measure.restrict_congr_set Iio_ae_eq_Iic, ← compl_Ioi,
      Measure.restrict_add_restrict_compl measurableSet_Ioi]
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h := MeasureTheory.map_withDensity_abs_deriv_mul_add_neg measurableSet_Ioi
    (φ := fun x ↦ x ^ 2) (φ' := fun x ↦ 2 * x) (fun x _ ↦ neg_sq x)
    (fun x _ ↦ (hderiv x).hasDerivWithinAt)
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) Real.sqPartialHomeomorph.injOn
    fun t ↦ ENNReal.ofReal (t ^ (-1 / 2 : ℝ) / 2) * v t
  rw [← hvol, himage] at h
  convert h using 1
  · refine congrArg _ (withDensity_congr_ae ?_)
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    have hsq : (x ^ 2) ^ (-1 / 2 : ℝ) = |x|⁻¹ := by
      rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg x)]
      norm_num [Real.rpow_neg_one]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hsq, abs_mul, abs_two,
      show 2 * |x| * (|x|⁻¹ / 2) = 1 by field_simp [abs_ne_zero.2 hx], ENNReal.ofReal_one, one_mul]
  · congr 1
    funext t
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      mul_div_cancel₀ _ two_ne_zero]

/-- **The image of `x² v(x²) dx` under `x ↦ x²` (DLMF 18.2.22).** For the odd degrees, squaring
carries `x²` times the measure `v(x²) dx` on `ℝ` to `t^(1/2) v(t) dt` on `(0, ∞)`. -/
theorem map_sq_withDensity_sq (v : ℝ → ℝ≥0∞) :
    ((volume.withDensity fun x ↦ v (x ^ 2)).withDensity
        fun x ↦ ENNReal.ofReal (x ^ 2)).map (fun x ↦ x ^ 2) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        fun t ↦ ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * v t := by
  rw [← withDensity_mul_of_ae_ne_top _ (by fun_prop) (by simp),
    map_sq_withDensity fun t ↦ v t * ENNReal.ofReal t]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _),
    ← Real.rpow_add_one (ne_of_gt ht), mul_comm]
  norm_num

/-- **The image of an even weight under `x ↦ 2x² - 1` (DLMF 18.2.23).** The measure
`v(2x² - 1) dx` on `(-1, 1)` is carried by `x ↦ 2x² - 1` to `(2(1 + t))^(-1/2) v(t) dt` on
`(-1, 1)`. -/
theorem map_two_sq_sub_one_withDensity (v : ℝ → ℝ≥0∞) :
    ((volume.restrict (Ioo (-1) 1)).withDensity fun x ↦ v (2 * x ^ 2 - 1)).map
        (fun x ↦ 2 * x ^ 2 - 1) =
      (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
        fun t ↦ ENNReal.ofReal ((2 * (1 + t)) ^ (-1 / 2 : ℝ)) * v t := by
  have himage : (fun x : ℝ ↦ 2 * x ^ 2 - 1) '' Ioo 0 1 = Ioo (-1) 1 := by
    ext t
    refine ⟨?_, fun ht ↦ ⟨√((1 + t) / 2), ⟨Real.sqrt_pos.2 (by linarith [ht.1]), ?_⟩, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      constructor <;> nlinarith [hx.1, hx.2]
    · rw [Real.sqrt_lt' one_pos]
      linarith [ht.2]
    · simp only
      rw [Real.sq_sqrt (by linarith [ht.1])]
      ring
  have hinj : InjOn (fun x : ℝ ↦ 2 * x ^ 2 - 1) (Ioo 0 1) := fun x hx y hy hxy ↦
    (sq_eq_sq₀ hx.1.le hy.1.le).1 (by linarith)
  have hvol : volume.restrict (Ioo (-1 : ℝ) 1) =
      volume.restrict (Ioo 0 1) + volume.restrict (-Ioo 0 1) := by
    rw [neg_Ioo, neg_zero, add_comm, Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := (0 : ℝ))),
      ← Measure.restrict_union (disjoint_left.2 fun x (hx : x ∈ Ioo (-1) 0)
        (hx' : x ∈ Ico 0 1) ↦ hx.2.not_ge hx'.1)
        measurableSet_Ico, Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)]
  have hderiv (x : ℝ) : HasDerivAt (fun x ↦ 2 * x ^ 2 - 1) (4 * x) x :=
    (((hasDerivAt_pow 2 x).const_mul 2).sub_const 1).congr_deriv (by norm_num; ring)
  have h := MeasureTheory.map_withDensity_abs_deriv_mul_add_neg measurableSet_Ioo
    (φ := fun x ↦ 2 * x ^ 2 - 1) (φ' := fun x ↦ 4 * x) (fun x _ ↦ by rw [neg_sq])
    (fun x _ ↦ (hderiv x).hasDerivWithinAt)
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) hinj
    fun t ↦ ENNReal.ofReal ((2 * (1 + t)) ^ (-1 / 2 : ℝ) / 2) * v t
  rw [← hvol, himage] at h
  convert h using 1
  · refine congrArg _ (withDensity_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with x hx
    have hsq : (2 * (1 + (2 * x ^ 2 - 1))) ^ (-1 / 2 : ℝ) = (2 * |x|)⁻¹ := by
      rw [show 2 * (1 + (2 * x ^ 2 - 1)) = (2 * |x|) ^ 2 by rw [mul_pow, sq_abs]; ring,
        ← Real.rpow_natCast_mul (by positivity)]
      norm_num [Real.rpow_neg_one]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hsq, abs_mul, abs_of_pos four_pos,
      show 4 * |x| * ((2 * |x|)⁻¹ / 2) = 1 by field_simp [abs_ne_zero.2 hx]; norm_num,
      ENNReal.ofReal_one, one_mul]
  · congr 1
    funext t
    rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      mul_div_cancel₀ _ two_ne_zero]

/-- **The image of `x² v(2x² - 1) dx` under `x ↦ 2x² - 1` (DLMF 18.2.23).** For the odd degrees,
`x ↦ 2x² - 1` carries `x²` times the measure `v(2x² - 1) dx` on `(-1, 1)` to
`(2(1 + t))^(1/2) / 4 v(t) dt` on `(-1, 1)`. -/
theorem map_two_sq_sub_one_withDensity_sq (v : ℝ → ℝ≥0∞) :
    (((volume.restrict (Ioo (-1) 1)).withDensity fun x ↦ v (2 * x ^ 2 - 1)).withDensity
        fun x ↦ ENNReal.ofReal (x ^ 2)).map (fun x ↦ 2 * x ^ 2 - 1) =
      (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
        fun t ↦ ENNReal.ofReal ((2 * (1 + t)) ^ (1 / 2 : ℝ) / 4) * v t := by
  have hx (x : ℝ) : v (2 * x ^ 2 - 1) * ENNReal.ofReal (x ^ 2) =
      (fun t ↦ v t * ENNReal.ofReal ((1 + t) / 2)) (2 * x ^ 2 - 1) := by
    simp only
    congr 2
    ring
  rw [← withDensity_mul_of_ae_ne_top _ (by fun_prop) (by simp), funext hx,
    map_two_sq_sub_one_withDensity fun t ↦ v t * ENNReal.ofReal ((1 + t) / 2)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht' : 0 < 2 * (1 + t) := by linarith [ht.1]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht'.le _), mul_comm (v t),
    show (1 + t) / 2 = 2 * (1 + t) / 4 by ring, ← mul_div_assoc, ← Real.rpow_add_one ht'.ne']
  norm_num

end TauCeti.OrthogonalPolynomials
