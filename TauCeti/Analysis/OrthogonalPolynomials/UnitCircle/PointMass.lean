/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Recursion
public import TauCeti.MeasureTheory.Group.Circle
-- Proof-only: the moments of normalized arc length, and the measures carried by finitely many
-- points.
import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.BernsteinSzego
import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Support

/-!
# Orthogonal polynomials of arc length with an added point mass

Let `m` be normalized arc length on the unit circle, `ζ` a point of the circle and `a, b ≥ 0`. For
the measure `μ = a m + b δ_ζ` with `a ≠ 0` everything in the theory of orthogonal polynomials on
the unit circle is explicit: the monic orthogonal polynomials are
`Φₙ = zⁿ - b / (a + n b) ∑_{j<n} ζⁿ⁻ʲ zʲ`, the Verblunsky coefficients are
`αₙ = b conj ζⁿ⁺¹ / (a + (n + 1) b)`, and
`∏_{j<n} (1 - |αⱼ|²) = a (a + (n + 1) b) / ((a + b) (a + n b))`. The products converge to
`a / (a + b)`, the share of the total mass that is carried by the arc length. So `∑ |αₙ|² < ∞`,
although `μ` has a singular part, and `αₙ` decays only like `1 / n` if `b ≠ 0`.

For `a = b = 1 / 2` and `ζ = 1` the coefficients are `1 / (n + 2)` and the products are
`(n + 2) / (2 (n + 1))`.

## Main statements

* `TauCeti.isNontrivial_smul_normalizedCircleArcLength_add_smul_dirac_iff`: `a m + b δ_ζ` is
  nontrivial if and only if `a ≠ 0`.
* `TauCeti.monicOP_smul_normalizedCircleArcLength_add_smul_dirac`: the monic orthogonal polynomials.
* `TauCeti.verblunsky_smul_normalizedCircleArcLength_add_smul_dirac`: the Verblunsky coefficients.
* `TauCeti.verblunskyProd_smul_normalizedCircleArcLength_add_smul_dirac`: their products.
* `TauCeti.polyInner_monicOP_self_smul_normalizedCircleArcLength_add_smul_dirac`: the squared norms
  `‖Φₙ‖² = a (a + (n + 1) b) / (a + n b)`.
* `TauCeti.tendsto_verblunskyProd_smul_normalizedCircleArcLength_add_smul_dirac`: the products
  converge to `a / (a + b)`, also for `a = 0` if `b ≠ 0`.

## References

* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), arXiv:math/0502485v1: the
  definitions of the orthogonal polynomials and the Verblunsky coefficients.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ComplexConjugate
open scoped NNReal Topology

namespace TauCeti

variable {a b : ℝ≥0} {ζ : Circle}

/-- The moments of `a m + b δ_ζ`. -/
private theorem circleMoment_smul_add_smul_dirac (a b : ℝ≥0) (ζ : Circle) (k : ℤ) :
    (a • normalizedCircleArcLength + b • Measure.dirac ζ).circleMoment k =
      (if k = 0 then (a : ℂ) else 0) + b * (ζ : ℂ) ^ k := by
  rw [Measure.circleMoment_add, ENNReal.smul_def, ENNReal.smul_def,
    Measure.circleMoment_smul, Measure.circleMoment_smul,
    Measure.circleMoment_normalizedCircleArcLength, Measure.circleMoment_dirac]
  simp

/-- The measure `a m + b δ_ζ` is nontrivial if and only if `a ≠ 0`: a finite set can carry the
point mass, but no multiple of the arc length. -/
theorem isNontrivial_smul_normalizedCircleArcLength_add_smul_dirac_iff :
    IsNontrivial (a • normalizedCircleArcLength + b • Measure.dirac ζ) ↔ a ≠ 0 := by
  refine ⟨?_, fun ha ↦ isNontrivial_iff.2 fun s hs ↦ ?_⟩
  · rintro h rfl
    exact isNontrivial_iff.1 h {ζ} (by simp)
  · rw [add_apply, add_eq_zero, smul_apply, smul_eq_zero_iff_right ha] at hs
    exact isNontrivial_iff.1 (IsNontrivial.of_nullSingletonClass
      (μ := normalizedCircleArcLength)) s hs.1

/-! ## The orthogonal polynomials -/

/-- **The monic orthogonal polynomials of arc length with a point mass.** For `a ≠ 0` they are
`Φₙ = zⁿ - b / (a + n b) ∑_{j<n} ζⁿ⁻ʲ zʲ`. -/
theorem monicOP_smul_normalizedCircleArcLength_add_smul_dirac (ha : a ≠ 0) (b : ℝ≥0) (ζ : Circle)
    (n : ℕ) :
    monicOP (a • normalizedCircleArcLength + b • Measure.dirac ζ) n =
      X ^ n - ∑ j ∈ Finset.range n, C (b / (a + n * b) * (ζ : ℂ) ^ (n - j)) * X ^ j := by
  have hμ := isNontrivial_smul_normalizedCircleArcLength_add_smul_dirac_iff
    (b := b) (ζ := ζ) |>.2 ha
  have hdeg : (∑ j ∈ Finset.range n, C (b / (a + n * b) * (ζ : ℂ) ^ (n - j)) * X ^ j).degree <
      (n : WithBot ℕ) := by
    simpa only [Finset.sum_range] using
      degree_sum_fin_lt fun j : Fin n ↦ (b / (a + n * b) * (ζ : ℂ) ^ (n - (j : ℕ)) : ℂ)
  refine monicOP_eq_of_forall_polyInner_X_pow_eq_zero (fun _ _ ↦ hμ.polyInner_self_eq_zero_iff.1)
    (monic_X_pow_sub hdeg) (natDegree_eq_of_degree_eq_some ?_) fun i hi ↦ ?_
  · rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hD : (a + n * b : ℂ) ≠ 0 := by
    have : 0 < (a + n * b : ℝ≥0) := by positivity
    exact_mod_cast this.ne'
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      b / (a + n * b) * (ζ : ℂ) ^ (n - j) *
          ((if (j : ℤ) - i = 0 then (a : ℂ) else 0) + b * (ζ : ℂ) ^ ((j : ℤ) - i)) =
        (if j = i then b / (a + n * b) * (ζ : ℂ) ^ (n - i) * a else 0) +
          b / (a + n * b) * b * (ζ : ℂ) ^ ((n : ℤ) - i) := by
    have hpow : (ζ : ℂ) ^ (n - j) * (ζ : ℂ) ^ ((j : ℤ) - i) = (ζ : ℂ) ^ ((n : ℤ) - i) := by
      rw [← zpow_natCast, ← zpow_add₀ ζ.coe_ne_zero, Nat.cast_sub (Finset.mem_range.1 hj).le]
      ring_nf
    rw [mul_add, ← hpow]
    congr 1
    · by_cases hji : j = i
      · simp [hji]
      · simp [hji, sub_eq_zero]
    · ring
  have hni : ((n : ℤ) - i) ≠ 0 := by lia
  have hz : (ζ : ℂ) ^ (n - i) = (ζ : ℂ) ^ ((n : ℤ) - i) := by
    rw [← zpow_natCast, Nat.cast_sub hi.le]
  rw [polyInner_sub_right, polyInner_sum_right]
  simp only [polyInner_C_mul_right, polyInner_X_pow_X_pow, circleMoment_smul_add_smul_dirac]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' _ _ _,
    ite_eq_left (Finset.mem_range.2 hi), ite_eq_right hni, hz]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linear_combination -(b * (ζ : ℂ) ^ ((n : ℤ) - i)) * mul_inv_cancel₀ hD

/-- **The Verblunsky coefficients of arc length with a point mass.** For `a ≠ 0` they are
`αₙ = b conj ζⁿ⁺¹ / (a + (n + 1) b)`. -/
theorem verblunsky_smul_normalizedCircleArcLength_add_smul_dirac (ha : a ≠ 0) (b : ℝ≥0)
    (ζ : Circle) (n : ℕ) :
    verblunsky (a • normalizedCircleArcLength + b • Measure.dirac ζ) n =
      b * conj (ζ : ℂ) ^ (n + 1) / (a + (n + 1) * b) := by
  rw [verblunsky_def, monicOP_smul_normalizedCircleArcLength_add_smul_dirac ha]
  simp [coeff_X_pow, Finset.sum_range_succ', div_mul_eq_mul_div]

/-- The products `∏_{j<n} (1 - |αⱼ|²)` for arc length with a point mass. -/
theorem verblunskyProd_smul_normalizedCircleArcLength_add_smul_dirac (ha : a ≠ 0) (b : ℝ≥0)
    (ζ : Circle) (n : ℕ) :
    verblunskyProd (a • normalizedCircleArcLength + b • Measure.dirac ζ) n =
      a * (a + (n + 1) * b) / ((a + b) * (a + n * b)) := by
  induction n with
  | zero =>
    have : (0 : ℝ) < a + b := by positivity
    simp
    field_simp
  | succ n ih =>
    have h1 : (0 : ℝ) < a + (n + 1) * b := by positivity
    have hnorm : ‖verblunsky (a • normalizedCircleArcLength + b • Measure.dirac ζ) n‖ =
        b / (a + (n + 1) * b) := by
      have hc : (a + (n + 1) * b : ℂ) = ((a + (n + 1) * b : ℝ) : ℂ) := by push_cast; ring
      rw [verblunsky_smul_normalizedCircleArcLength_add_smul_dirac ha, hc, norm_div,
        Complex.norm_of_nonneg h1.le]
      simp
    rw [verblunskyProd_def, Finset.prod_range_succ, ← verblunskyProd_def, ih, hnorm]
    push_cast
    field_simp
    ring

/-- The squared norms `‖Φₙ‖²` for arc length with a point mass. -/
theorem polyInner_monicOP_self_smul_normalizedCircleArcLength_add_smul_dirac (ha : a ≠ 0)
    (b : ℝ≥0) (ζ : Circle) (n : ℕ) :
    polyInner (a • normalizedCircleArcLength + b • Measure.dirac ζ)
        (monicOP (a • normalizedCircleArcLength + b • Measure.dirac ζ) n)
        (monicOP (a • normalizedCircleArcLength + b • Measure.dirac ζ) n) =
      ((a * (a + (n + 1) * b) / (a + n * b) : ℝ) : ℂ) := by
  have hmass : (a • normalizedCircleArcLength + b • Measure.dirac ζ).real Set.univ = a + b := by
    simpa [← Complex.ofReal_inj] using circleMoment_smul_add_smul_dirac a b ζ 0
  rw [polyInner_monicOP_self (isNontrivial_smul_normalizedCircleArcLength_add_smul_dirac_iff.2 ha),
    hmass, verblunskyProd_smul_normalizedCircleArcLength_add_smul_dirac ha]
  congr 1
  field_simp

/-- **The limit of the products.** For `a m + b δ_ζ` with `a` and `b` not both zero,
`∏_{j<n} (1 - |αⱼ|²) → a / (a + b)`, the share of the total mass that is carried by the arc
length. -/
theorem tendsto_verblunskyProd_smul_normalizedCircleArcLength_add_smul_dirac (h : a + b ≠ 0)
    (ζ : Circle) :
    Tendsto (verblunskyProd (a • normalizedCircleArcLength + b • Measure.dirac ζ)) atTop
      (𝓝 (a / (a + b))) := by
  rcases eq_or_ne a 0 with rfl | ha
  · -- One point carries the measure, so the first coefficient has modulus one.
    have hb : b ≠ 0 := by simpa using h
    have : NeZero (b • Measure.dirac ζ) := ⟨smul_ne_zero hb (Measure.dirac_ne_zero)⟩
    have h0 : ‖verblunsky (b • Measure.dirac ζ) 0‖ = 1 := by
      refine (norm_verblunsky_of_card (s := {ζ}) (by simp) (fun t ht ↦ ?_) (by simp)).2
      rw [Finset.card_singleton, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
      rintro rfl
      simp [hb] at ht
    simp only [zero_smul, zero_add, NNReal.coe_zero, zero_div]
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    rw [verblunskyProd_def, Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp [h0])]
  · have hab : (a + b : ℝ) ≠ 0 := by positivity
    -- The products are `a / (a + b) * (1 + b / (a + n b))`.
    have hlim : Tendsto (fun n : ℕ ↦ (b : ℝ) / (a + n * b)) atTop (𝓝 0) := by
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      · have hb' : (0 : ℝ) < b := by positivity
        exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
          (tendsto_natCast_atTop_atTop.atTop_mul_const hb'))
    have h1 := (hlim.const_add 1).const_mul ((a : ℝ) / (a + b))
    rw [add_zero, mul_one] at h1
    refine h1.congr fun n ↦ ?_
    rw [verblunskyProd_smul_normalizedCircleArcLength_add_smul_dirac ha]
    field_simp
    ring

end TauCeti
