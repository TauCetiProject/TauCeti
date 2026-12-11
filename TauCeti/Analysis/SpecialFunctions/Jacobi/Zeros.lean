/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Basic
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
import TauCeti.Analysis.OrthogonalPolynomials.Zeros
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Zeros of Jacobi polynomials

For parameters greater than `-1`, the Jacobi measure has finite moments and infinite support.
Its monic orthogonal polynomials are the Jacobi polynomials divided by their leading coefficients.
The general zeros theorem then places all `n` roots of `jacobi α β n` strictly inside `(-1, 1)`
and shows that they are simple.

See the *NIST Digital Library of Mathematical Functions*, §18.2(vi) and §18.16(ii).
-/

public section

open MeasureTheory Set TauCeti.OrthogonalPolynomials

namespace Polynomial

variable {α β : ℝ}

/-- The Jacobi measure is an orthogonality measure when both parameters are greater than `-1`. -/
theorem isOrthogonalityMeasure_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) :
    IsOrthogonalityMeasure (jacobiMeasure α β) where
  integrable_pow n := by
    simpa only [eval_pow, eval_X] using integrable_eval_jacobiMeasure hα hβ ((X : ℝ[X]) ^ n)
  support_infinite := by
    rw [jacobiMeasure_def,
      Measure.support_withDensity_eq (aemeasurable_jacobiWeight α β).ennreal_ofReal
        ((ae_pos_jacobiWeight α β).mono fun _ hx => (ENNReal.ofReal_pos.2 hx).ne'),
      Measure.support_restrict_of_isOpen _ isOpen_Ioo, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact Icc_infinite (by norm_num)

/-- The monic orthogonal polynomial for the Jacobi measure is the Jacobi polynomial normalized
by its leading coefficient. -/
theorem monic_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    monic (jacobiMeasure α β) n = C (jacobi α β n).leadingCoeff⁻¹ * jacobi α β n := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure hα hβ
  have hdeg := degree_jacobi_real (by linarith : -2 < α + β) n
  have hne : jacobi α β n ≠ 0 := degree_ne_bot.1 (hdeg.trans_ne (by simp))
  have hlc := leadingCoeff_ne_zero.2 hne
  symm
  refine eq_monic hμ.integrable_pow (hμ.natCast_le_encard_support n)
    (monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)) ?_ ?_
  · rw [natDegree_C_mul (inv_ne_zero hlc), natDegree_eq_of_degree_eq_some hdeg]
  · intro q hq
    rw [pairing_C_mul_left, pairing_comm, pairing_def,
      integral_eval_mul_jacobi_jacobiMeasure_of_degree_lt hα hβ
        (degree_le_natDegree.trans_lt (by exact_mod_cast hq)), mul_zero]

/-- For parameters greater than `-1`, the `n` roots of the Jacobi polynomial of index `n` are
simple and lie in `(-1, 1)`. -/
theorem roots_jacobi (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobi α β n).roots.card = n ∧ (jacobi α β n).roots.Nodup ∧
      ∀ x ∈ (jacobi α β n).roots, x ∈ Ioo (-1 : ℝ) 1 := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure hα hβ
  have hmonic := monic_jacobiMeasure hα hβ n
  have hne : jacobi α β n ≠ 0 := fun h => monic_ne_zero _ _ (hmonic.trans (by simp [h]))
  have hroots : (monic (jacobiMeasure α β) n).roots = (jacobi α β n).roots := by
    rw [hmonic, roots_C_mul _ (inv_ne_zero (leadingCoeff_ne_zero.2 hne))]
  rw [← hroots]
  refine ⟨hμ.card_roots_monic n, hμ.nodup_roots_monic n, fun x hx => ?_⟩
  obtain ⟨⟨a, ha, hax⟩, ⟨b, hb, hxb⟩⟩ :=
    hμ.exists_lt_and_exists_gt_of_mem_roots_monic (ae_mem_Ioo_jacobiMeasure α β) hx
  exact ⟨ha.1.trans hax, hxb.trans hb.2⟩

end Polynomial
