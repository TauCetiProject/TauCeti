/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.Gram.Projection
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.LinearAlgebra.Matrix.Determinant.Cauchy

/-!
# The `L²` distance from a power to a span of powers

For `q > -1/2` and distinct exponents `λ₀, …, λₙ₋₁ > -1/2`, the least value over the coefficients
`c` of `∫₀¹ (xᵠ - ∑ₖ cₖ x^λₖ)² dx` is `(2q + 1)⁻¹ ∏ₖ ((q - λₖ)/(q + λₖ + 1))²`; it is `0` exactly
when `q` is one of the `λₖ`.

In `L²(0, 1)` the inner product of `x^α` and `x^β` is `(α + β + 1)⁻¹`, so the Gram matrix of
powers is the Cauchy matrix of the numbers `λₖ + 1/2`. The squared distance from `xᵠ` to the span
of the `x^λₖ` is the ratio of two Gram determinants
(`Matrix.det_gram_sumElim_eq_mul_infDist_sq`), and Cauchy's determinant
(`Matrix.det_cauchy_succ`) evaluates the ratio.

## Main statements

* `TauCeti.iInf_integral_sq_rpow_sub_sum`: the exact `L²(0, 1)` distance from `xᵠ` to the span of
  `x^λ₀, …, x^λₙ₋₁`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, 1993, Chapter 11, Theorem 5.4, p. 346, proof p. 347.
* J. M. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, 1995, §4.2, E.2 c], p. 177.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TauCeti

/-- The power `x ^ α` as an element of `L²(0, 1)`, for `α > -1/2`. -/
private noncomputable def powL2 {α : ℝ} (hα : -1 / 2 < α) :
    Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ((memLp_rpow_restrict_Ioo_iff one_pos ENNReal.ofNat_ne_top).2 (by
    rw [ENNReal.toReal_ofNat]
    linarith)).toLp fun x : ℝ ↦ x ^ α

private theorem coeFn_powL2 {α : ℝ} (hα : -1 / 2 < α) :
    powL2 hα =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x : ℝ ↦ x ^ α :=
  MemLp.coeFn_toLp _

/-- The inner product of `x ^ α` and `x ^ β` in `L²(0, 1)` is `(α + β + 1)⁻¹`, written as an
entry `((α + 1/2) + (β + 1/2))⁻¹` of a Cauchy matrix. -/
private theorem inner_powL2 {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) :
    ⟪powL2 hα, powL2 hβ⟫_ℝ = ((α + 1 / 2) + (β + 1 / 2))⁻¹ := by
  rw [L2.inner_def]
  calc ∫ x, ⟪powL2 hα x, powL2 hβ x⟫_ℝ ∂volume.restrict (Ioo 0 1)
      = ∫ x in Ioo (0 : ℝ) 1, x ^ (α + β) := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_powL2 hα, coeFn_powL2 hβ, ae_restrict_mem measurableSet_Ioo]
          with x hxα hxβ hx
        rw [hxα, hxβ, Real.inner_apply, Real.rpow_add hx.1]
    _ = ((α + 1 / 2) + (β + 1 / 2))⁻¹ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), Real.one_rpow]
        ring

/-- The squared `L²(0, 1)` norm of `xᵠ - ∑ₖ cₖ x^λₖ` is `∫₀¹ (xᵠ - ∑ₖ cₖ x^λₖ)² dx`. -/
private theorem norm_powL2_sub_sum_sq {n : ℕ} {q : ℝ} (hq : -1 / 2 < q) {lam : Fin n → ℝ}
    (hlam : ∀ k, -1 / 2 < lam k) (c : Fin n → ℝ) :
    ‖powL2 hq - ∑ k, c k • powL2 (hlam k)‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, (x ^ q - ∑ k, c k * x ^ lam k) ^ 2 := by
  set f := powL2 hq - ∑ k, c k • powL2 (hlam k)
  have hk : ∀ k, (⇑(c k • powL2 (hlam k)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ c k * x ^ lam k := fun k ↦ by
    filter_upwards [Lp.coeFn_smul (c k) (powL2 (hlam k)), coeFn_powL2 (hlam k)] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have hf : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ x ^ q - ∑ k, c k * x ^ lam k := by
    filter_upwards [Lp.coeFn_sub (powL2 hq) (∑ k, c k • powL2 (hlam k)),
      Lp.coeFn_finsetSum Finset.univ fun k ↦ c k • powL2 (hlam k), coeFn_powL2 hq,
      ae_all_iff.2 hk] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Finset.sum_apply, h3]
    simp only [h4]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [hx, Real.inner_apply, sq]

/-- **The `L²` distance from a power to a span of powers** (DeVore–Lorentz, Chapter 11,
Theorem 5.4; Borwein–Erdélyi, §4.2, E.2 c]): for `q > -1/2` and distinct exponents `λₖ > -1/2`,
`inf_c ∫₀¹ (xᵠ - ∑ₖ cₖ x^λₖ)² dx = (2q + 1)⁻¹ ∏ₖ ((q - λₖ)/(q + λₖ + 1))²`. -/
theorem iInf_integral_sq_rpow_sub_sum {n : ℕ} {q : ℝ} (hq : -1 / 2 < q) {lam : Fin n → ℝ}
    (hlam : ∀ k, -1 / 2 < lam k) (hinj : Function.Injective lam) :
    ⨅ c : Fin n → ℝ, ∫ x in (0 : ℝ)..1, (x ^ q - ∑ k, c k * x ^ lam k) ^ 2 =
      (2 * q + 1)⁻¹ * ∏ k, ((q - lam k) / (q + lam k + 1)) ^ 2 := by
  set v : Fin n → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := fun k ↦ powL2 (hlam k)
  simp_rw [← norm_powL2_sub_sum_sq hq hlam]
  rw [Matrix.iInf_norm_sub_sum_smul_sq v (powL2 hq)]
  -- The Gram matrix of `(v, xᵠ)`, indexed by `Fin (n + 1)` with `xᵠ` first, is the Cauchy
  -- matrix of `a = (q + 1/2, λ₀ + 1/2, …)`.
  set b : Fin (n + 1) → ℝ := Fin.cons q lam
  have hb : ∀ i, -1 / 2 < b i := Fin.cases (by simpa [b] using hq) fun k ↦ by
    simpa [b] using hlam k
  set a : Fin (n + 1) → ℝ := fun i ↦ b i + 1 / 2
  have ha : ∀ i, 0 < a i := fun i ↦ by
    simp only [a]
    linarith [hb i]
  set e : Fin (n + 1) ≃ Fin n ⊕ Unit := (finSuccEquiv n).trans (Equiv.optionEquivSumPUnit _)
  have hpow : ∀ i, (Sum.elim v fun _ : Unit ↦ powL2 hq) (e i) = powL2 (hb i) :=
    Fin.cases (by simp [e, b]) fun k ↦ by simp [e, b, v]
  have hgram : (Matrix.gram ℝ (Sum.elim v fun _ : Unit ↦ powL2 hq)).submatrix e e =
      Matrix.of fun i j ↦ (a i + a j)⁻¹ := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.gram_apply, hpow, hpow, inner_powL2, Matrix.of_apply]
  have hgv : Matrix.gram ℝ v = Matrix.of fun k l ↦ (a k.succ + a l.succ)⁻¹ := by
    ext k l
    rw [Matrix.gram_apply, inner_powL2, Matrix.of_apply]
    simp [a, b]
  have hdet := Matrix.det_gram_sumElim_eq_mul_infDist_sq (𝕜 := ℝ) v (powL2 hq)
  rw [← Matrix.det_submatrix_equiv_self e, hgram,
    Matrix.det_cauchy_succ a a fun i j ↦ (add_pos (ha i) (ha j)).ne', hgv,
    RCLike.ofReal_real_eq_id, id] at hdet
  have hne : (Matrix.of fun k l : Fin n ↦ (a k.succ + a l.succ)⁻¹).det ≠ 0 :=
    (Matrix.det_cauchy_ne_zero_iff fun k l ↦ (add_pos (ha _) (ha _)).ne').2
      ⟨fun k l h ↦ hinj (by simpa [a, b] using h), fun k l h ↦ hinj (by simpa [a, b] using h)⟩
  have key : Metric.infDist (powL2 hq) (Submodule.span ℝ (range v) : Set _) ^ 2 =
      (a 0 + a 0)⁻¹ * (∏ k : Fin n, (a k.succ - a 0) / (a k.succ + a 0)) *
        ∏ k : Fin n, (a k.succ - a 0) / (a 0 + a k.succ) :=
    mul_right_cancel₀ hne ((mul_comm _ _).trans hdet.symm)
  rw [key, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [a, b, Fin.cons_zero, Fin.cons_succ]
  congr 1
  · ring
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [show lam k + 1 / 2 - (q + 1 / 2) = -(q - lam k) by ring,
    show lam k + 1 / 2 + (q + 1 / 2) = q + lam k + 1 by ring,
    show q + 1 / 2 + (lam k + 1 / 2) = q + lam k + 1 by ring]
  ring

end TauCeti
