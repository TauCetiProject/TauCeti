/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.FinitePi
public import TauCeti.Analysis.Normed.Module.TypeCotype.Moment
import TauCeti.Analysis.Normed.Module.RademacherSum.FiniteTest
import TauCeti.Analysis.Normed.Module.TypeCotype.NearExtremizer
import TauCeti.Analysis.Normed.Module.TypeCotype.SecondMoment
import TauCeti.Data.ENNReal.Mul

/-!
# Finite representability in spaces without finite cotype

Every real normed space is finitely representable in a real normed space without
finite cotype. This transfers local estimates such as bounds on triangular truncations
to all finite-dimensional spaces. The real finite test forces near extremizers of
the cotype-two inequality at every length, providing the finite supremum spaces
required by `TauCeti.finitelyRepresentable_of_forall_fin_pi`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 96–100 and 103–108.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal NNReal Real

namespace TauCeti.TypeCotype

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Finite test for the optimal cotype constants.** If at one positive length `n` the optimal
cotype-two constant for real signs is strictly below `√n`, the space has finite Rademacher
cotype. -/
private theorem exists_cot_rademacherMeasure_lt_top_of_cotypeAt_lt_sqrt {n : ℕ} (hn : 0 < n)
    (h : cotypeAt E rademacherMeasure 2 2 n < ENNReal.ofReal √n) :
    ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E rademacherMeasure q q < ∞ := by
  lift cotypeAt E rademacherMeasure 2 2 n to ℝ≥0 using h.ne_top with A hA
  have htest (x : Fin n → E) : ‖WithLp.toLp 2 x‖ ≤ A * rademacherSecondMoment x := by
    have hx := ((isUnitLaw_rademacherMeasure.memLp_id 2).cotypeAt_le_iff
      ENNReal.coe_ne_top).mp hA.ge x
    rwa [lawNorm_rademacherMeasure_two,
      ENNReal.ofReal_le_coe_mul_ofReal_iff (rademacherSecondMoment_nonneg x)] at hx
  obtain ⟨q, hq, C, hC⟩ := exists_hasCotype_iff_exists_lt_sqrt_forall_norm_toLp_two_le.mpr
    ⟨n, hn, A, (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp h, htest⟩
  refine ⟨.ofReal q, by simpa using ENNReal.ofReal_le_ofReal hq, ENNReal.ofReal_lt_top,
    (cot_rademacherMeasure_lt_top_iff (by linarith : 0 < q) zero_lt_two).mpr ?_⟩
  rw [ENNReal.ofReal_ofNat]
  exact (cot_rademacherMeasure_two_le_iff_hasCotype.mpr hC).trans_lt ENNReal.coe_lt_top

/-- Every real normed space is finitely representable in a space without finite
Rademacher cotype. Neither space needs to be complete. -/
theorem finitelyRepresentable_of_not_exists_cot_rademacherMeasure_lt_top
    (h : ¬ ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ cot E rademacherMeasure q q < ∞) :
    FinitelyRepresentable ℝ F E := by
  apply finitelyRepresentable_of_forall_fin_pi
  intro n D hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 1, one_pos, fun a ↦ ?_⟩
    simp only [Subsingleton.elim a 0, norm_zero, map_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  let ε := min (D - 1) 1
  have hε : 0 < ε := lt_min (sub_pos.mpr hD) one_pos
  let δ := (ε / (20 * n)) ^ (2 * (n + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : ENNReal.ofReal √(n / (1 + δ)) < cotypeAt E rademacherMeasure 2 2 n := by
    by_contra! hle
    have hlt : √(n / (1 + δ)) < √n :=
      Real.sqrt_lt_sqrt (by positivity) (div_lt_self (by positivity) (by linarith))
    exact h (exists_cot_rademacherMeasure_lt_top_of_cotypeAt_lt_sqrt hn
      (hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt)))
  obtain ⟨T, b, hb, hT⟩ := exists_continuousLinearMap_pi_of_lt_cotypeAt
    isUnitLaw_rademacherMeasure hε (min_le_right _ _) hδ.le le_rfl hd
  refine ⟨T, b, hb, fun x ↦ ⟨(hT x).1, (hT x).2.trans ?_⟩⟩
  have : 1 + ε ≤ D := by rw [add_comm]; exact le_sub_iff_add_le.mp (min_le_left _ _)
  gcongr

end TauCeti.TypeCotype
