/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Approximation.Muntz.FullL2
import TauCeti.Analysis.Approximation.Muntz.Szasz
import TauCeti.Analysis.Normed.Group.SummableNormInvRpow
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.PolynomialDense

/-!
# The Müntz theorem in `Lᵖ[0, 1]`

Let `1 ≤ p < ∞` and let `λₖ` be distinct real exponents that are bounded below by some
`a > -1/p`. The powers `x ^ λₖ` span a dense subspace of `Lᵖ[0, 1]` exactly when
`∑ₖ 1 / (λₖ + 1/p) = ∞`. For exponents `λₖ ≥ 0` the condition is the classical `∑ₖ 1 / λₖ = ∞`,
where a zero exponent contributes `1 / 0 = 0`.

For `p = 0` the seminorm vanishes, so sufficiency is immediate. For `0 < p < ∞`, choose
`b < 0` with `-1/p < b < a`. Almost everywhere, a polynomial `P` equals `x ^ b` times the
continuous function `x ^ (-b) P(x)`. This function vanishes at `0` and so is a
uniform limit of combinations of the `x ^ (λₖ - b)` by the Müntz–Szász theorem in `C[0, 1]`;
multiplication by `x ^ b`, a function in `Lᵖ[0, 1]`, turns this into approximation of `P` in
`Lᵖ[0, 1]` by combinations of the `x ^ λₖ`, and polynomials are dense.

For the necessity, the powers `t ^ q`, `0 < q < 1`, are continuous, hence in `Lᵖ[0, 1]`, so they
are limits of finite combinations of the `t ^ λₖ`; by
`TauCeti.not_summable_one_div_of_forall_exists_eLpNorm_rpow_sub_lt`, a consequence of the full
Müntz theorem in `L²[0, 1]`, `∑ₖ 1 / λₖ` is not summable. This needs only `1 ≤ p` and `λₖ > -1`,
neither distinct exponents nor `p < ∞`. For distinct exponents the translation by `1/p` does not
affect summability.

## Main results

* `MeasureTheory.MemLp.exists_eLpNorm_sub_sum_rpow_lt`: the sufficiency, for every `p < ∞`.
* `TauCeti.not_summable_one_div_of_forall_exists_eLpNorm_sub_lt`: the necessity. For `1 ≤ p` and
  exponents `λₖ > -1`, if the powers `x ^ λₖ` span a dense subspace of `Lᵖ[0, 1]`, then
  `∑ₖ 1 / λₖ` is not summable.
* `TauCeti.forall_exists_eLpNorm_sub_lt_iff_not_summable_one_div_add`: the Müntz theorem in
  `Lᵖ[0, 1]` for exponents bounded below by some `a > -1/p`.
* `TauCeti.forall_exists_eLpNorm_sub_lt_iff_not_summable_one_div`: the Müntz theorem in
  `Lᵖ[0, 1]` for nonnegative exponents.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 11, Theorem 5.1, p. 345, with the remarks
  on p. 345 and p. 347.
* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, New York, 1995, §4.2, Theorem 4.2.4, p. 172.
-/

public section

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type*} {lam : ι → ℝ} {p : ℝ≥0∞} {a : ℝ}

/-- **Sufficiency in the Müntz theorem in `Lᵖ[0, 1]`.** Let `p < ∞` and let `λₖ ≥ a > -1/p` be
distinct exponents with `∑ₖ 1 / (λₖ + 1/p) = ∞`. Then every function in `Lᵖ[0, 1]` is within every
`ε > 0` of a finite combination of the powers `x ^ λₖ` in the `Lᵖ` seminorm. For `p = 0` the
seminorm vanishes and `1/p` is read as `0`. -/
theorem MeasureTheory.MemLp.exists_eLpNorm_sub_sum_rpow_lt {f : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Icc 0 1))) (hp : p ≠ ∞) (hinj : Function.Injective lam)
    (ha : -p.toReal⁻¹ < a) (hlam : ∀ k, a ≤ lam k)
    (hs : ¬Summable fun k ↦ 1 / (lam k + p.toReal⁻¹)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ s : Finset ι, ∃ c : ι → ℝ,
      eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) < ε := by
  rcases eq_or_ne p 0 with rfl | hp0
  · refine ⟨∅, 0, ?_⟩
    simpa [eLpNorm_exponent_zero hf.aestronglyMeasurable] using pos_iff_ne_zero.2 hε
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨b, hpb, hb⟩ := exists_between (lt_min ha (neg_lt_zero.2 (inv_pos.2 hp')))
  obtain ⟨hba, hb0⟩ := lt_min_iff.1 hb
  -- The weight `x ^ b` lies in `Lᵖ[0, 1]`.
  have hw : MemLp (fun x : ℝ ↦ x ^ b) p (volume.restrict (Icc 0 1)) :=
    (TauCeti.memLp_rpow_restrict_Icc_iff one_pos hp).2
      ((div_lt_iff₀ hp').1 (by rwa [neg_div, one_div]))
  obtain ⟨η, hη, hadd⟩ := exists_Lp_half ℝ (volume.restrict (Icc (0 : ℝ) 1)) p hε
  obtain ⟨P, hP⟩ := hf.exists_polynomial_eLpNorm_sub_lt hp hη.ne'
  obtain ⟨δ, hδ, hδη⟩ := ENNReal.exists_nnreal_pos_mul_lt hw.eLpNorm_ne_top hη.ne'
  have hs' : ¬Summable fun k ↦ 1 / (lam k - b) := by
    simpa only [sub_eq_add_neg, Real.summable_one_div_add_iff_of_le p.toReal⁻¹ (-b)
      (by linarith) (by linarith) hlam] using hs
  obtain ⟨s, c, hsc⟩ := TauCeti.exists_forall_abs_sub_sum_rpow_lt (lam := fun k ↦ lam k - b)
    (fun j k h ↦ hinj (sub_left_injective h)) (sub_pos.2 hba) (fun k ↦ sub_le_sub_right (hlam k) b)
    hs' (g := fun x ↦ x ^ (-b) * P.eval x)
    ((Real.continuous_rpow_const (neg_nonneg.2 hb0.le)).mul P.continuous).continuousOn
    (by simp [Real.zero_rpow (neg_ne_zero.2 hb0.ne)]) (NNReal.coe_pos.2 hδ)
  refine ⟨s, c, ?_⟩
  have hPs : eLpNorm (fun x ↦ P.eval x - ∑ k ∈ s, c k * x ^ lam k) p
      (volume.restrict (Icc 0 1)) ≤ η := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x : ℝ ↦ x ^ b) (c := δ)
      (by fun_prop) ?_ p).trans ?_
    · rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hfac : P.eval x - ∑ k ∈ s, c k * x ^ lam k =
          (x ^ (-b) * P.eval x - ∑ k ∈ s, c k * x ^ (lam k - b)) * x ^ b := by
        rw [sub_mul, Finset.sum_mul, mul_right_comm, ← Real.rpow_add hx.1, neg_add_cancel,
          Real.rpow_zero, one_mul]
        simp only [mul_assoc, ← Real.rpow_add hx.1, sub_add_cancel]
      rw [hfac, norm_mul]
      exact mul_le_mul_of_nonneg_right (hsc x (Ioo_subset_Icc_self hx)).le (norm_nonneg _)
    · rw [ENNReal.ofReal_coe_nnreal]
      exact hδη.le
  simpa [Pi.add_def] using hadd _ _ hP.le hPs

namespace TauCeti

/-- **Necessity in the `Lᵖ` Müntz theorem.** For `1 ≤ p` and exponents `λₖ > -1`, if every
function in `Lᵖ[0, 1]` is a limit of finite combinations of the powers `x ^ λₖ`, then
`∑ₖ 1 / λₖ` is not summable; a zero exponent contributes `1 / 0 = 0` to the series. The exponents
need not be distinct. For nonnegative exponents the conclusion says `∑ₖ 1 / λₖ = ∞`. -/
theorem not_summable_one_div_of_forall_exists_eLpNorm_sub_lt (hp : 1 ≤ p)
    (hlam : ∀ k, -1 < lam k)
    (h : ∀ f : ℝ → ℝ, MemLp f p (volume.restrict (Icc 0 1)) → ∀ ε > (0 : ℝ),
      ∃ s : Finset ι, ∃ c : ι → ℝ,
        eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
          ENNReal.ofReal ε) :
    ¬Summable fun k ↦ 1 / lam k :=
  not_summable_one_div_of_forall_exists_eLpNorm_rpow_sub_lt hp hlam fun _ hq ↦
    h _ ((Real.continuous_rpow_const hq.1.le).memLp_restrict_of_isBounded
      (Metric.isBounded_Icc 0 1) p)

/-- **The Müntz theorem in `Lᵖ[0, 1]`.** Let `1 ≤ p < ∞` and let `λₖ ≥ a > -1/p` be distinct
exponents. Every function in `Lᵖ[0, 1]` is a limit of finite combinations of the powers `x ^ λₖ` if
and only if `∑ₖ 1 / (λₖ + 1/p) = ∞`. -/
theorem forall_exists_eLpNorm_sub_lt_iff_not_summable_one_div_add (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hinj : Function.Injective lam) (ha : -p.toReal⁻¹ < a) (hlam : ∀ k, a ≤ lam k) :
    (∀ f : ℝ → ℝ, MemLp f p (volume.restrict (Icc 0 1)) → ∀ ε > (0 : ℝ),
        ∃ s : Finset ι, ∃ c : ι → ℝ,
          eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
            ENNReal.ofReal ε) ↔
      ¬Summable fun k ↦ 1 / (lam k + p.toReal⁻¹) := by
  refine ⟨fun h hsum ↦ ?_, fun hs f hf ε hε ↦
    hf.exists_eLpNorm_sub_sum_rpow_lt hp' hinj ha hlam hs (ENNReal.ofReal_pos.2 hε).ne'⟩
  have hpinv : p.toReal⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp' hp)
  refine not_summable_one_div_of_forall_exists_eLpNorm_sub_lt hp
    (fun k ↦ by linarith [hlam k]) h ?_
  -- For distinct exponents, the translation by `1/p` does not affect summability.
  refine (Real.summable_one_div_add_iff p.toReal⁻¹
    ((finite_singleton 0).preimage hinj.injOn) ?_).1 hsum
  exact finite_empty.subset fun k (hk : lam k + p.toReal⁻¹ = 0) ↦ by linarith [hlam k]

/-- **The Müntz theorem in `Lᵖ[0, 1]` for nonnegative exponents.** Let `1 ≤ p < ∞` and let
`λₖ ≥ 0` be distinct exponents. Every function in `Lᵖ[0, 1]` is a limit of finite combinations of
the powers `x ^ λₖ` if and only if `∑ₖ 1 / λₖ = ∞`, where a zero exponent contributes
`1 / 0 = 0`. -/
theorem forall_exists_eLpNorm_sub_lt_iff_not_summable_one_div (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hinj : Function.Injective lam) (hlam : ∀ k, 0 ≤ lam k) :
    (∀ f : ℝ → ℝ, MemLp f p (volume.restrict (Icc 0 1)) → ∀ ε > (0 : ℝ),
        ∃ s : Finset ι, ∃ c : ι → ℝ,
          eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) p (volume.restrict (Icc 0 1)) <
            ENNReal.ofReal ε) ↔
      ¬Summable fun k ↦ 1 / lam k := by
  have hp0 : 0 < p.toReal⁻¹ := inv_pos.2 (ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp')
  rw [forall_exists_eLpNorm_sub_lt_iff_not_summable_one_div_add hp hp' hinj (neg_lt_zero.2 hp0)
    hlam, Real.summable_one_div_add_iff p.toReal⁻¹ ((finite_singleton 0).preimage hinj.injOn)]
  exact finite_empty.subset fun k (hk : lam k + p.toReal⁻¹ = 0) ↦ by linarith [hlam k]

end TauCeti
