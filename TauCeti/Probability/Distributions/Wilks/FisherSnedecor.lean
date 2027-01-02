/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.FisherSnedecor.Basic
public import TauCeti.Probability.Distributions.Wilks.Symmetry
import TauCeti.Probability.Distributions.Beta.Product

/-!
# Exact F laws for Wilks' lambda in one and two dimensions

For a single response, let `E > 0` and `H ≥ 0` be the error and hypothesis sums of squares
with positive degrees of freedom `ν` and `q`, respectively. Wilks' lambda is `Λ = E / (E + H)`,
so the ratio of mean squares `(H / q) / (E / ν)` equals `(ν / q) * ((1 - Λ) / Λ)`.

`TauCeti.Probability.map_wilksMeasure_one_left_eq_fisherSnedecorMeasure` shows that
if `Λ` has law `wilksMeasure 1 ν q`, this ratio has law `F(q, ν)`. The measure identity
also holds when either degree is zero, in which case both measures vanish.

The single-hypothesis-degree law follows by symmetry. In dimension two the square root
of `Λ` has the `Beta(ν - 1, q)` law by the geometric mean identity for independent beta
variables. Scaling `(1 - √Λ) / √Λ` by `(ν - 1) / q` gives the `F(2 q, 2 (ν - 1))` law.
Symmetry also yields the exact transformation for two hypothesis degrees of freedom.

## References

* A. C. Rencher and W. F. Christensen, *Methods of Multivariate Analysis*, 3rd ed.,
  Wiley, 2012, Section 6.1.3, Table 6.1, p. 176 (the four exact transformations).

* J. I. Marden, *Multivariate Statistics: Old School*, 2015, Exercise 7.6.7
  (the single-response case with positive degrees of freedom).
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

/-- In dimension one, the image of Wilks' law under `x ↦ (ν / q) * ((1 - x) / x)` is
`F(q, ν)`. If either degree of freedom is zero, both measures are zero. -/
theorem map_wilksMeasure_one_left_eq_fisherSnedecorMeasure (ν q : ℕ) :
    (wilksMeasure 1 ν q).map (fun x ↦ (ν : ℝ) / q * ((1 - x) / x)) =
      fisherSnedecorMeasure q ν := by
  rw [wilksMeasure_one_left]
  exact betaMeasure_map_eq_fisherSnedecorMeasure (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- With one hypothesis degree of freedom and positive dimension `p`, the image of `Λ(p, ν, 1)`
under `x ↦ ((ν - p + 1) / p) * ((1 - x) / x)` is `F(p, ν - p + 1)`. When `ν < p`, both sides
are the zero measure. -/
theorem map_wilksMeasure_one_right_eq_fisherSnedecorMeasure {p : ℕ} (hp : 1 ≤ p) (ν : ℕ) :
    (wilksMeasure p ν 1).map (fun x ↦ ((ν : ℝ) - p + 1) / p * ((1 - x) / x)) =
      fisherSnedecorMeasure p ((ν : ℝ) - p + 1) := by
  rcases lt_or_ge ν p with hlt | hle
  · rw [wilksMeasure_of_lt hlt, Measure.map_zero, fisherSnedecorMeasure_of_not_pos]
    intro h
    have hlt' : (ν : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith [h.2]
  · have hcast : (((ν + 1 - p : ℕ) : ℝ)) = (ν : ℝ) - p + 1 := by
      rw [Nat.cast_sub (by omega : p ≤ ν + 1), Nat.cast_add, Nat.cast_one]
      ring
    rw [wilksMeasure_symm hp le_rfl, ← hcast]
    exact map_wilksMeasure_one_left_eq_fisherSnedecorMeasure (ν + 1 - p) p

/-- In dimension two, the square root of Wilks' lambda has law `Beta(ν - 1, q)`.
If `ν < 2` or `q = 0`, both sides are the zero measure. -/
theorem map_sqrt_wilksMeasure_two_left (ν q : ℕ) :
    (wilksMeasure 2 ν q).map Real.sqrt = betaMeasure ((ν : ℝ) - 1) q := by
  rcases lt_or_ge ν 2 with hν | hν
  · rw [wilksMeasure_of_lt hν, Measure.map_zero]
    rcases (by omega : ν = 0 ∨ ν = 1) with rfl | rfl
    · have hg : Gamma (-1) = 0 := by simpa using Gamma_neg_nat_eq_zero 1
      have hz : betaPDF (-1) q = 0 := by
        funext x
        simp [betaPDF, betaPDFReal, beta, hg]
      rw [Nat.cast_zero, zero_sub, betaMeasure, hz, withDensity_zero]
    · simp
  let a := ((ν : ℝ) - 1) / 2
  let b := (q : ℝ) / 2
  have ha : 0 ≤ a := by
    have : (2 : ℝ) ≤ ν := by exact_mod_cast hν
    dsimp [a]
    linarith
  have hb : 0 ≤ b := by unfold b; positivity
  let μ := fun i : Fin 2 ↦ betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) b
  have h0 : μ 0 = betaMeasure (a + 1 / 2) b := by
    simp only [μ, Fin.val_zero, Nat.cast_zero, sub_zero, a]
    congr 1
    ring
  have h1 : μ 1 = betaMeasure a b := by simp [μ, a]
  have h := map_sqrt_mul_prod_betaMeasure ha hb
  rw [← h0, ← h1, ← (measurePreserving_piFinTwo μ).map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  rw [wilksMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, MeasurableEquiv.piFinTwo_apply, Fin.prod_univ_two, μ, a, b,
    mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h

/-- In dimension two, the image of `Λ(2, ν, q)` under `x ↦ ((ν - 1) / q) * ((1 - √x) / √x)` is
`F(2 q, 2 (ν - 1))`. Outside `2 ≤ ν` and `1 ≤ q`, both sides are the zero measure. -/
theorem map_wilksMeasure_two_left_eq_fisherSnedecorMeasure (ν q : ℕ) :
    (wilksMeasure 2 ν q).map (fun x ↦ ((ν : ℝ) - 1) / q * ((1 - √x) / √x)) =
      fisherSnedecorMeasure (2 * q) (2 * ((ν : ℝ) - 1)) := by
  rcases lt_or_ge ν 2 with hν | hν
  · rw [wilksMeasure_of_lt hν, Measure.map_zero, fisherSnedecorMeasure_of_not_pos]
    intro h
    have hν' : (ν : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hν
    linarith [h.2]
  have hcomp : (fun x : ℝ ↦ ((ν : ℝ) - 1) / q * ((1 - √x) / √x)) =
      (fun y : ℝ ↦ 2 * ((ν : ℝ) - 1) / (2 * q) * ((1 - y) / y)) ∘ Real.sqrt := by
    ext x
    simp only [Function.comp_apply]
    rw [mul_div_mul_left _ _ two_ne_zero]
  have h2q : (0 : ℝ) ≤ 2 * q := by positivity
  have h2ν : (0 : ℝ) ≤ 2 * ((ν : ℝ) - 1) := by
    have : (2 : ℝ) ≤ ν := by exact_mod_cast hν
    linarith
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_sqrt_wilksMeasure_two_left]
  simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
    betaMeasure_map_eq_fisherSnedecorMeasure h2q h2ν

/-- With two hypothesis degrees of freedom and positive dimension `p`, the image of `Λ(p, ν, 2)`
under `x ↦ ((ν - p + 1) / p) * ((1 - √x) / √x)` is `F(2 p, 2 (ν - p + 1))`. When `ν < p`, both
sides are the zero measure. -/
theorem map_wilksMeasure_two_right_eq_fisherSnedecorMeasure {p : ℕ} (hp : 1 ≤ p) (ν : ℕ) :
    (wilksMeasure p ν 2).map (fun x ↦ ((ν : ℝ) - p + 1) / p * ((1 - √x) / √x)) =
      fisherSnedecorMeasure (2 * p) (2 * ((ν : ℝ) - p + 1)) := by
  rcases lt_or_ge ν p with hlt | hle
  · rw [wilksMeasure_of_lt hlt, Measure.map_zero, fisherSnedecorMeasure_of_not_pos]
    intro h
    have hlt' : (ν : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith [h.2]
  · have hcast : (((ν + 2 - p : ℕ) : ℝ) - 1) = (ν : ℝ) - p + 1 := by
      rw [Nat.cast_sub (by omega : p ≤ ν + 2), Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [wilksMeasure_symm hp (by decide), ← hcast]
    exact map_wilksMeasure_two_left_eq_fisherSnedecorMeasure (ν + 2 - p) p

/-! ### Sharpness check -/

-- Positivity `1 ≤ p` is necessary for the `q = 1` and `q = 2` laws: at `p = 0`, `Λ(0, ν, 1)` is
-- the Dirac mass at `1`, so its pushforward is a probability measure while `F(0, ν + 1) = 0`.
example (ν : ℕ) :
    (wilksMeasure 0 ν 1).map (fun x ↦ ((ν : ℝ) - (0 : ℕ) + 1) / (0 : ℕ) * ((1 - x) / x)) ≠
      fisherSnedecorMeasure (0 : ℕ) ((ν : ℝ) - (0 : ℕ) + 1) := by
  intro h
  have hp : IsProbabilityMeasure
      ((wilksMeasure 0 ν 1).map (fun x ↦ ((ν : ℝ) - (0 : ℕ) + 1) / (0 : ℕ) * ((1 - x) / x))) := by
    rw [wilksMeasure_zero_left]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [h, Nat.cast_zero, fisherSnedecorMeasure_of_not_pos (by simp)] at hp
  exact not_isProbabilityMeasure_zero hp

end TauCeti.Probability
