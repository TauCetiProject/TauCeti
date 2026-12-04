/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RingTheory.Polynomial.GaussNorm
import TauCeti.Analysis.Polynomial.Ultra

/-!
# Ultrametric coefficient bounds for monic polynomial factors

Over an ultrametric normed ring `R` with multiplicative norm, Gauss's lemma
(`Polynomial.gaussNorm_mul`) shows that multiplying a polynomial `p` by a monic polynomial `q`
cannot decrease its coefficient sup norm, so any coefficient bound `≤ η` or `< η` on `p * q`
transfers back to `p` (`Polynomial.Monic.norm_coeff_le_of_mul`,
`Polynomial.Monic.norm_coeff_lt_of_mul`).

Over an ultrametric normed field `K`, combining this with the strict ultrametric evaluation bound
on the closed unit ball (`Polynomial.norm_eval_lt_of_forall_norm_coeff_lt`) yields an
integral-multiple criterion: if `q` is monic, `r` has coefficients of norm at most `1`, `p * q`
and `p' * q` are both congruent to `r` coefficientwise modulo `{a : K | ‖a‖ < 1}`, and
`1 ≤ ‖p'.eval x‖` at a point `x` with `‖x‖ ≤ 1`, then `p` divides a polynomial `e` with
coefficients of norm at most `1` and `e.eval x = 1` (`Polynomial.Monic.exists_dvd_eval_eq_one`).

## Main results

* `Polynomial.Monic.norm_coeff_le_of_mul` and `Polynomial.Monic.norm_coeff_lt_of_mul`: cancelling a
  monic factor in ultrametric coefficient bounds.
* `Polynomial.Monic.exists_dvd_eval_eq_one`: integral multiple of `p` taking value `1` at `x`
  from a coefficientwise congruence `p * q ≡ r ≡ p' * q`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean`
(`norm_coeff_le_of_mul_monic`) and `grh/src/New/Congruences/FirstOrder/HeckeStrings.lean`
(`norm_coeff_lt_one_of_mul_monic`, `exists_integral_multiple_eval_one`), generalized from
`PadicAlgCl ℓ` and `eval 1` to ultrametric normed rings with multiplicative norm (for monic factor
cancellation), arbitrary ultrametric normed fields `K`, arbitrary thresholds `η`, and arbitrary
points `‖x‖ ≤ 1`.
-/

public section

namespace Polynomial.Monic

open IsUltrametricDist

section NormedRing

variable {R : Type*} [NormedRing R] [NormMulClass R] [IsUltrametricDist R]

/-- Over an ultrametric normed ring with multiplicative norm, if `q` is monic and every
coefficient of `p * q` has norm at most `η`, then every coefficient of `p` has norm at most
`η`. -/
theorem norm_coeff_le_of_mul {p q : R[X]} {η : ℝ} (hq : q.Monic)
    (h : ∀ i, ‖(p * q).coeff i‖ ≤ η) (i : ℕ) : ‖p.coeff i‖ ≤ η := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simpa [Subsingleton.elim (p.coeff i) ((p * q).coeff 0)] using h 0
  · have h1 : ‖(1 : R)‖ = 1 :=
      mul_left_cancel₀ (norm_ne_zero_iff.2 one_ne_zero) (by rw [← norm_mul, mul_one, mul_one])
    let v : AbsoluteValue R ℝ := (NormMulClass.isAbsoluteValue_norm (α := R)).toAbsoluteValue
    have hv (a : R) : v a = ‖a‖ := rfl
    have hv_le (f : R[X]) (k : ℕ) : ‖f.coeff k‖ ≤ f.gaussNorm v 1 := by
      simpa [hv] using f.le_gaussNorm v zero_le_one k
    obtain ⟨j, hj⟩ := (p * q).exists_eq_gaussNorm v 1
    calc ‖p.coeff i‖ = ‖p.coeff i‖ * ‖q.coeff q.natDegree‖ := by
          rw [hq.coeff_natDegree, h1, mul_one]
      _ ≤ p.gaussNorm v 1 * q.gaussNorm v 1 :=
          mul_le_mul (hv_le p i) (hv_le q q.natDegree) (norm_nonneg _)
            (p.gaussNorm_nonneg v zero_le_one)
      _ = (p * q).gaussNorm v 1 :=
          (Polynomial.gaussNorm_mul (v := v) isNonarchimedean_norm one_pos p q).symm
      _ = ‖(p * q).coeff j‖ := by simpa [hv] using hj
      _ ≤ η := h j

/-- Over an ultrametric normed ring with multiplicative norm, if `q` is monic and every
coefficient of `p * q` has norm strictly less than `η`, then every coefficient of `p` has norm
strictly less than `η`. -/
theorem norm_coeff_lt_of_mul {p q : R[X]} {η : ℝ} (hq : q.Monic)
    (h : ∀ i, ‖(p * q).coeff i‖ < η) (i : ℕ) : ‖p.coeff i‖ < η := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simpa [Subsingleton.elim (p.coeff i) ((p * q).coeff 0)] using h 0
  · let v : AbsoluteValue R ℝ := (NormMulClass.isAbsoluteValue_norm (α := R)).toAbsoluteValue
    have hv (a : R) : v a = ‖a‖ := rfl
    obtain ⟨j, hj⟩ := (p * q).exists_eq_gaussNorm v 1
    have hle (k : ℕ) : ‖(p * q).coeff k‖ ≤ ‖(p * q).coeff j‖ := by
      simpa [hv, hj] using (p * q).le_gaussNorm v zero_le_one k
    exact (hq.norm_coeff_le_of_mul hle i).trans_lt (h j)

end NormedRing

/-- Over an ultrametric normed field, if `q` is monic, `r` has coefficients of norm at most `1`,
`p * q` and `p' * q` are both coefficientwise within `< 1` of `r`, and `1 ≤ ‖p'.eval x‖` at a point
`x` with `‖x‖ ≤ 1`, then `p` divides a polynomial `e` with coefficients of norm at most `1` and
`e.eval x = 1`. -/
theorem exists_dvd_eval_eq_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p p' q r : K[X]} (hq : q.Monic) (hr : ∀ i, ‖r.coeff i‖ ≤ 1)
    (hpq : ∀ i, ‖(p * q - r).coeff i‖ < 1) (hp'q : ∀ i, ‖(p' * q - r).coeff i‖ < 1)
    {x : K} (hx : ‖x‖ ≤ 1) (hp' : 1 ≤ ‖p'.eval x‖) :
    ∃ e : K[X], p ∣ e ∧ (∀ i, ‖e.coeff i‖ ≤ 1) ∧ e.eval x = 1 := by
  have hpq_le (i : ℕ) : ‖(p * q).coeff i‖ ≤ 1 := by
    simpa using (norm_add_le_max ((p * q - r).coeff i) (r.coeff i)).trans (max_le (hpq i).le (hr i))
  have hp_le (i : ℕ) : ‖p.coeff i‖ ≤ 1 := hq.norm_coeff_le_of_mul hpq_le i
  have hdiff_prod (i : ℕ) : ‖((p' - p) * q).coeff i‖ < 1 := by
    rw [show (p' - p) * q = (p' * q - r) - (p * q - r) by ring, coeff_sub, sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans_lt (by rw [norm_neg]; exact max_lt (hp'q i) (hpq i))
  have hdiff_x : ‖(p' - p).eval x‖ < 1 :=
    (p' - p).norm_eval_lt_of_forall_norm_coeff_lt hx (hq.norm_coeff_lt_of_mul hdiff_prod)
  have hp_x : 1 ≤ ‖p.eval x‖ := by
    by_contra! hlt
    refine hp'.not_gt ?_
    simpa using (norm_add_le_max ((p' - p).eval x) (p.eval x)).trans_lt (max_lt hdiff_x hlt)
  have hp_ne : p.eval x ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hp_x)
  refine ⟨p * C (p.eval x)⁻¹, dvd_mul_right _ _, fun i ↦ ?_, by simp [hp_ne]⟩
  rw [coeff_mul_C, norm_mul, norm_inv]
  simpa [mul_inv_le_iff₀ (norm_pos_iff.2 hp_ne)] using (hp_le i).trans hp_x

end Polynomial.Monic
