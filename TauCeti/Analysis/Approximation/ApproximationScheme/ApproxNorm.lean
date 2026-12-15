/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.ApproximationScheme.ApproxError
public import TauCeti.Analysis.MeanInequalities.DyadicCondensation
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Approximation quasi-norms

For an approximation scheme `A` for a quasi-norm `N` on `X`, a smoothness `s : ℝ` and an exponent
`0 < q ≤ ∞`, the decay of the errors of best approximation `E_n(f)` is measured by two
quasi-norms:

* Pietsch's quasi-norm `‖((n + 1)^{s - 1/q} E_n(f))_{n ≥ 0}‖_{ℓ_q}`
  (`TauCeti.ApproximationScheme.approxNorm`), whose finiteness defines Pietsch's approximation
  space `A^s_q`;
* the dyadic quasi-norm `N f + ‖(2^{ks} E_{2^k}(f))_{k ≥ 0}‖_{ℓ_q}`
  (`TauCeti.ApproximationScheme.approxNormDyadic`), which only samples the errors at the dyadic
  levels `2^k` and is the form used with Jackson and Bernstein inequalities, block
  decompositions and the E-functional.

Since `n ↦ E_n(f)` is antitone, the dyadic condensation of weighted `ℓ_q` norms
(`TauCeti.exists_eLpNorm_add_one_rpow_mul_le_of_antitone`,
`TauCeti.exists_add_eLpNorm_two_rpow_mul_le_of_antitone`) shows that the two quasi-norms are
equivalent, with constants depending only on `s` and `q`, and not on the scheme, the quasi-norm
or its quasi-triangle constant. The comparison holds for every real `s`. In particular both
quasi-norms define the same approximation space.

The `ℓ_q` quasi-norm of a sequence is its `L^q` seminorm `eLpNorm · q count` for the counting
measure; for `q = ∞` the weight of Pietsch's quasi-norm is `(n + 1)^s`, since `1 / q = 0`.

## Main definitions

* `TauCeti.ApproximationScheme.approxNorm`: Pietsch's approximation quasi-norm.
* `TauCeti.ApproximationScheme.approxNormDyadic`: the dyadic approximation quasi-norm.

## Main results

* `TauCeti.ApproximationScheme.exists_approxNorm_le_mul_approxNormDyadic` and
  `TauCeti.ApproximationScheme.exists_approxNormDyadic_le_mul_approxNorm`: the two quasi-norms
  are equivalent, with constants depending only on `s` and `q`.
* `TauCeti.ApproximationScheme.approxNorm_lt_top_iff_approxNormDyadic_lt_top`: they have the same
  finiteness domain.
* `TauCeti.ApproximationScheme.approxNorm_top`, `TauCeti.ApproximationScheme.approxNorm_eq_tsum`,
  `TauCeti.ApproximationScheme.approxNormDyadic_top`,
  `TauCeti.ApproximationScheme.approxNormDyadic_eq_tsum`: the explicit supremum (`q = ∞`) and
  series (`0 < q < ∞`) forms of both quasi-norms.
* `TauCeti.ApproximationScheme.approxNorm_zero_top`: at `s = 0`, `q = ∞` Pietsch's quasi-norm is
  `N f`, and `TauCeti.ApproximationScheme.approxNormDyadic_zero_top_le` bounds the dyadic one by
  `2 N f`.

## References

* A. Pietsch, *Approximation spaces*, J. Approx. Theory 32 (1981), 115–134.
* R. A. DeVore, *Nonlinear approximation*, Acta Numer. 7 (1998), 51–150, §4.1.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer,
  1993, Chapter 7.
-/

public section

noncomputable section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace TauCeti

namespace ApproximationScheme

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {N : QuasiENorm 𝕜 X}
  (A : ApproximationScheme N)

/-- **Pietsch's approximation quasi-norm** `‖((n + 1)^{s - 1/q} E_n(f))_{n ≥ 0}‖_{ℓ_q}` of `f`,
the `ℓ_q` quasi-norm, for the counting measure, of the errors of best approximation weighted by
`(n + 1)^{s - 1/q}`. -/
def approxNorm (s : ℝ) (q : ℝ≥0∞) (f : X) : ℝ≥0∞ :=
  eLpNorm (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * A.approxError n f) q count

theorem approxNorm_def (s : ℝ) (q : ℝ≥0∞) (f : X) :
    A.approxNorm s q f =
      eLpNorm (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * A.approxError n f) q count :=
  (rfl)

/-- For `q = ∞`, Pietsch's approximation quasi-norm is `sup_n (n + 1)^s E_n(f)`. -/
theorem approxNorm_top (s : ℝ) (f : X) :
    A.approxNorm s ∞ f = ⨆ n : ℕ, ((n : ℝ≥0∞) + 1) ^ s * A.approxError n f := by
  simp only [approxNorm_def, eLpNorm_count_top, eNorm_eq_self, ENNReal.toReal_top, div_zero,
    sub_zero]

/-- For `0 < q < ∞`, Pietsch's approximation quasi-norm is
`(∑_n ((n + 1)^{s - 1/q} E_n(f))^q)^{1/q}`. -/
theorem approxNorm_eq_tsum (s : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) (f : X) :
    A.approxNorm s q f = (∑' n : ℕ,
      (((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * A.approxError n f) ^ q.toReal) ^ (1 / q.toReal) := by
  simp only [approxNorm_def, eLpNorm_count_eq_tsum hq0 hq, eNorm_eq_self]

/-- The **dyadic approximation quasi-norm** `N f + ‖(2^{ks} E_{2^k}(f))_{k ≥ 0}‖_{ℓ_q}` of `f`,
which samples the errors of best approximation at the dyadic levels `2^k`. -/
def approxNormDyadic (s : ℝ) (q : ℝ≥0∞) (f : X) : ℝ≥0∞ :=
  N f + eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) q count

theorem approxNormDyadic_def (s : ℝ) (q : ℝ≥0∞) (f : X) :
    A.approxNormDyadic s q f =
      N f + eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) q count :=
  (rfl)

/-- For `q = ∞`, the dyadic approximation quasi-norm is `N f + sup_k 2^{ks} E_{2^k}(f)`. -/
theorem approxNormDyadic_top (s : ℝ) (f : X) :
    A.approxNormDyadic s ∞ f = N f + ⨆ k : ℕ, (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f := by
  simp only [approxNormDyadic_def, eLpNorm_count_top, eNorm_eq_self]

/-- For `0 < q < ∞`, the dyadic approximation quasi-norm is
`N f + (∑_k (2^{ks} E_{2^k}(f))^q)^{1/q}`. -/
theorem approxNormDyadic_eq_tsum (s : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) (f : X) :
    A.approxNormDyadic s q f = N f + (∑' k : ℕ,
      ((2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) ^ q.toReal) ^ (1 / q.toReal) := by
  simp only [approxNormDyadic_def, eLpNorm_count_eq_tsum hq0 hq, eNorm_eq_self]

/-- The quasi-norm is at most the dyadic approximation quasi-norm. -/
theorem le_approxNormDyadic (s : ℝ) (q : ℝ≥0∞) (f : X) : N f ≤ A.approxNormDyadic s q f :=
  le_self_add

/-- For `q ≠ 0`, the quasi-norm is at most Pietsch's approximation quasi-norm: it is the term
`n = 0`, since `E_0(f) = N f`. -/
theorem le_approxNorm (s : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) (f : X) : N f ≤ A.approxNorm s q f := by
  simpa [approxNorm_def] using eNorm_le_eLpNorm_count
    (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * A.approxError n f) 0 hq

/-- At `s = 0` and `q = ∞`, Pietsch's approximation quasi-norm is `sup_n E_n(f) = N f`. -/
@[simp]
theorem approxNorm_zero_top (f : X) : A.approxNorm 0 ∞ f = N f := by
  simp only [approxNorm_top, ENNReal.rpow_zero, one_mul]
  exact le_antisymm (iSup_le fun n ↦ A.approxError_le_self n f)
    (le_iSup_of_le 0 (A.approxError_zero_left f).ge)

/-- At `s = 0` and `q = ∞`, the dyadic approximation quasi-norm `N f + sup_k E_{2^k}(f)` is at
most `2 N f`. It is at least `N f` by `TauCeti.ApproximationScheme.le_approxNormDyadic`. -/
theorem approxNormDyadic_zero_top_le (f : X) : A.approxNormDyadic 0 ∞ f ≤ 2 * N f := by
  rw [approxNormDyadic_top, two_mul]
  simp only [zero_mul, ENNReal.rpow_zero, one_mul]
  gcongr
  exact iSup_le fun k ↦ A.approxError_le_self (2 ^ k) f

/-- **Pietsch's quasi-norm is bounded by the dyadic quasi-norm.** For every real `s` and every
exponent `q` there is a constant `C`, depending only on `s` and `q`, such that
`A.approxNorm s q f ≤ C * A.approxNormDyadic s q f` for every quasi-norm `N` on every space `X`,
every approximation scheme `A` for `N` and every `f`. -/
theorem exists_approxNorm_le_mul_approxNormDyadic (s : ℝ) (q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N : QuasiENorm 𝕜 X} (A : ApproximationScheme N) (f : X),
      A.approxNorm s q f ≤ C * A.approxNormDyadic s q f := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_add_one_rpow_mul_le_of_antitone s q
  refine ⟨C, fun A f ↦ ?_⟩
  rw [approxNorm_def, approxNormDyadic_def, ← A.approxError_zero_left f]
  exact hC _ (A.approxError_antitone f)

/-- **The dyadic quasi-norm is bounded by Pietsch's quasi-norm.** For every real `s` and every
exponent `q ≠ 0` there is a constant `C`, depending only on `s` and `q`, such that
`A.approxNormDyadic s q f ≤ C * A.approxNorm s q f` for every quasi-norm `N` on every space `X`,
every approximation scheme `A` for `N` and every `f`. -/
theorem exists_approxNormDyadic_le_mul_approxNorm (s : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ C : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N : QuasiENorm 𝕜 X} (A : ApproximationScheme N) (f : X),
      A.approxNormDyadic s q f ≤ C * A.approxNorm s q f := by
  obtain ⟨C, hC⟩ := exists_add_eLpNorm_two_rpow_mul_le_of_antitone s hq
  refine ⟨C, fun A f ↦ ?_⟩
  rw [approxNorm_def, approxNormDyadic_def, ← A.approxError_zero_left f]
  exact hC _ (A.approxError_antitone f)

/-- For `q ≠ 0`, Pietsch's quasi-norm and the dyadic quasi-norm are finite for the same `f`, so
they define the same approximation space. -/
theorem approxNorm_lt_top_iff_approxNormDyadic_lt_top (s : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0)
    (f : X) : A.approxNorm s q f < ∞ ↔ A.approxNormDyadic s q f < ∞ := by
  obtain ⟨C₁, hC₁⟩ := exists_approxNorm_le_mul_approxNormDyadic s q
  obtain ⟨C₂, hC₂⟩ := exists_approxNormDyadic_le_mul_approxNorm s hq
  exact ⟨fun h ↦ (hC₂ A f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h),
    fun h ↦ (hC₁ A f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h)⟩

end ApproximationScheme

end TauCeti
