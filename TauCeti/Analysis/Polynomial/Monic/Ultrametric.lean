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
public import TauCeti.Algebra.Polynomial.RootChain
import Mathlib.Analysis.Polynomial.Norm
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import TauCeti.Analysis.Polynomial.SupNorm.Ultrametric
import TauCeti.Analysis.Polynomial.Ultra

/-!
# Ultrametric coefficient bounds for monic polynomial factors

Over an ultrametric normed ring `R` with multiplicative norm, monic-factor monotonicity of
`Polynomial.supNorm` (`Polynomial.supNorm_le_supNorm_mul_of_monic`) shows that multiplying a
polynomial `p` by a monic polynomial `q` cannot decrease its coefficient sup norm, so any
coefficient bound `≤ η` or `< η` on `p * q` transfers back to `p`
(`Polynomial.Monic.norm_coeff_le_of_mul`, `Polynomial.Monic.norm_coeff_lt_of_mul`).

Over an ultrametric normed field `K`, combining this with the strict ultrametric evaluation bound
on the closed unit ball (`Polynomial.norm_eval_lt_of_forall_norm_coeff_lt`) yields an
integral-multiple criterion: if `q` is monic, `r` has coefficients of norm at most `1`, `p * q`
and `p' * q` are both congruent to `r` coefficientwise modulo `{a : K | ‖a‖ < 1}`, and
`1 ≤ ‖p'.eval x‖` at a point `x` with `‖x‖ ≤ 1`, then `p` divides a polynomial `e` with
coefficients of norm at most `1` and `e.eval x = 1` (`Polynomial.Monic.exists_dvd_eval_eq_one`).

Suppose the monic geometric chain factor divides a scaled polynomial with coefficients of norm
at most `1`. If the polynomial is strictly congruent coefficientwise to that factor multiplied
by a cofactor of norm at least `1` at `1`, the criterion gives a root-chain bound with coefficients
of norm at most `1` and value `1` at `1`. Distinct roots of the scaled polynomial at the geometric
chain powers give the required divisibility.

## Main results

* `Polynomial.Monic.norm_coeff_le_of_mul` and `Polynomial.Monic.norm_coeff_lt_of_mul`: cancelling a
  monic factor in ultrametric coefficient bounds.
* `Polynomial.Monic.exists_dvd_eval_eq_one`: integral multiple of `p` taking value `1` at `x`
  from a coefficientwise congruence `p * q ≡ r ≡ p' * q`.
* `Polynomial.exists_hasRootChain_eval_one_eq_one_of_dvd_of_norm_coeff_sub_lt_one`: integral
  bounding polynomial when the geometric chain factor divides the integral scaled polynomial,
  which is strictly congruent to that factor times a cofactor of norm at least `1` at `1`.
* `Polynomial.exists_hasRootChain_eval_one_eq_one_of_norm_coeff_sub_lt_one`: the root-chain bound
  when the geometric powers are distinct roots of the integral scaled polynomial and the same
  coefficientwise congruence and cofactor bound hold.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean`
(`norm_coeff_le_of_mul_monic`) and `grh/src/New/Congruences/FirstOrder/HeckeStrings.lean`
(`norm_coeff_lt_one_of_mul_monic`, `exists_integral_multiple_eval_one`), generalized from
`PadicAlgCl ℓ` and `eval 1` to ultrametric normed rings with multiplicative norm (for monic factor
cancellation), arbitrary ultrametric normed fields `K`, arbitrary thresholds `η`, and arbitrary
points `‖x‖ ≤ 1`. The root-chain criterion is the polynomial step of
`New.Selmer.eventually_exists_hasRootChain` in
`grh/src/New/Congruences/FirstOrder/HeckeStrings.lean`.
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
    (h : ∀ i, ‖(p * q).coeff i‖ ≤ η) (i : ℕ) : ‖p.coeff i‖ ≤ η :=
  (p.le_supNorm i).trans ((supNorm_le_supNorm_mul_of_monic hq).trans (supNorm_le_iff.mpr h))

/-- Over an ultrametric normed ring with multiplicative norm, if `q` is monic and every
coefficient of `p * q` has norm strictly less than `η`, then every coefficient of `p` has norm
strictly less than `η`. -/
theorem norm_coeff_lt_of_mul {p q : R[X]} {η : ℝ} (hq : q.Monic)
    (h : ∀ i, ‖(p * q).coeff i‖ < η) (i : ℕ) : ‖p.coeff i‖ < η := by
  obtain ⟨j, hj⟩ := (p * q).exists_eq_supNorm
  exact (hq.norm_coeff_le_of_mul (fun k ↦ hj ▸ (p * q).le_supNorm k) i).trans_lt (h j)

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

namespace Polynomial

open Finset

/-- Let the monic geometric chain factor divide `P(dX)` over an ultrametric normed field, with
all coefficients of `P(dX)` of norm at most `1`. If `P(dX)` is strictly congruent coefficientwise
to the chain factor times a polynomial `T` whose value at `1` has norm at least `1`, then the
chain admits a bounding polynomial whose coefficients have norm at most `1` and whose value at
`1` is `1`. -/
theorem exists_hasRootChain_eval_one_eq_one_of_dvd_of_norm_coeff_sub_lt_one
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    {P T : K[X]} {q d : K} {t : ℕ} (hdiv : (∏ i ∈ range t, (X - C (q ^ i))) ∣ P.comp (C d * X))
    (hP : ∀ i, ‖(P.comp (C d * X)).coeff i‖ ≤ 1)
    (hcongr : ∀ i, ‖(T * (∏ j ∈ range t, (X - C (q ^ j))) - P.comp (C d * X)).coeff i‖ < 1)
    (hT : 1 ≤ ‖T.eval 1‖) :
    ∃ e : K[X], P.HasRootChain e q d t ∧ (∀ i, ‖e.coeff i‖ ≤ 1) ∧ e.eval 1 = 1 := by
  set B : K[X] := ∏ i ∈ range t, (X - C (q ^ i)) with hB_def
  have hB : B.Monic := by
    rw [hB_def]
    exact monic_prod_X_sub_C (fun i ↦ q ^ i) (range t)
  obtain ⟨A, hA⟩ := hdiv
  have hExact (i : ℕ) : ‖(A * B - P.comp (C d * X)).coeff i‖ < 1 := by
    rw [mul_comm A B, ← hA, sub_self, coeff_zero, norm_zero]
    exact zero_lt_one
  obtain ⟨e, hAe, he, heval⟩ :=
    hB.exists_dvd_eval_eq_one hP hExact hcongr (by simp) hT
  refine ⟨e, hasRootChain_iff.mpr ⟨A, ?_, hAe⟩, he, heval⟩
  simpa only [hB_def] using hA

/-- Over an ultrametric normed field, suppose the powers `q ^ i` for `i < t` are distinct, the
points `d * q ^ i` are roots of `P`, and `P(dX)` has coefficients of norm at most `1`. If `P(dX)`
is strictly congruent coefficientwise to the monic chain factor times a polynomial `T` whose value
at `1` has norm at least `1`, then the chain admits a bounding polynomial whose coefficients have
norm at most `1` and whose value at `1` is `1`. -/
theorem exists_hasRootChain_eval_one_eq_one_of_norm_coeff_sub_lt_one
    {K : Type*} [NormedField K] [IsUltrametricDist K]
    {P T : K[X]} {q d : K} {t : ℕ} (hpow : Set.InjOn (fun i : ℕ ↦ q ^ i) (range t))
    (hroot : ∀ i < t, P.IsRoot (d * q ^ i))
    (hP : ∀ i, ‖(P.comp (C d * X)).coeff i‖ ≤ 1)
    (hcongr : ∀ i, ‖(T * (∏ j ∈ range t, (X - C (q ^ j))) - P.comp (C d * X)).coeff i‖ < 1)
    (hT : 1 ≤ ‖T.eval 1‖) :
    ∃ e : K[X], P.HasRootChain e q d t ∧ (∀ i, ‖e.coeff i‖ ≤ 1) ∧ e.eval 1 = 1 := by
  classical
  refine exists_hasRootChain_eval_one_eq_one_of_dvd_of_norm_coeff_sub_lt_one ?_ hP hcongr hT
  rw [← Finset.prod_image (f := fun x ↦ X - C x) hpow]
  refine Finset.prod_X_sub_C_dvd_iff.mpr fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  rw [isRoot_comp, eval_mul, eval_C, eval_X]
  exact hroot i (mem_range.mp hi)

end Polynomial
