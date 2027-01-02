/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic
public import TauCeti.MeasureTheory.Function.Lorentz.ContinuousMap
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.MixedDomination
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.OptimalDomination
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.PisierDomination

/-!
# Optimal Lorentz domination of summing operators on C(K)

For a bounded operator `T` on scalar continuous functions and `1 ≤ q < ∞`, consider estimates
`‖T f‖ ≤ C ‖f‖_{q,1} / q` with respect to a probability measure on `K`. The least admissible
`C` over all such measures lies between the `(q, 1)`-summing norm of `T` and `q ^ (1 / q)`
times that norm. When the summing norm is finite and `K` is nonempty compact Hausdorff,
a regular Borel probability measure attains the minimum
(`ContinuousLinearMap.exists_isLeast_lorentz_bound`).

For a Banach target, the same measure gives a factorization `T = S ∘ J`, where `J` sends
continuous functions to their classes in `L^{q, 1}`. The minimum is exactly `q * ‖S‖` since
the norm on `TauCeti.Lorentz` is the unnormalized gauge
(`ContinuousLinearMap.exists_comp_toLorentz_eq_of_qpSummingENorm_lt_top`).

The attainment argument uses `ContinuousLinearMap.exists_isLeast_mixed_bound` to minimize a
family of inequalities closed under weak convergence of probability measures.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.2, pp. 74–79.
* G. Pisier, *Factorization of operators through L_{p∞} or L_{p1} and non-commutative
  generalizations*, Math. Ann. 276 (1986), 105–136.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal

namespace ContinuousLinearMap

variable {K 𝕜 : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

section Domination

variable {E : Type*} [SeminormedAddCommGroup E]

omit [CompactSpace K] in
/-- Testing on the constant function `1`, whose normalized Lorentz gauge is one, shows that every
Lorentz domination constant is nonnegative. -/
private theorem nonneg_of_lorentz_bound [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (T : C(K, 𝕜) →L[𝕜] E) {μ : Measure K} [IsProbabilityMeasure μ] (hq : q ≠ ∞) {C : ℝ}
    (hT : ∀ f, ‖T f‖ ≤ C * ((eLorentzNorm f q 1 μ).toReal / q.toReal)) : 0 ≤ C := by
  have hq₀ := (ENNReal.toReal_pos_iff_ne_top q).mpr hq
  have h := eLorentzNorm_indicator_const (μ := μ) nullMeasurableSet_univ (1 : 𝕜)
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq one_ne_zero
  have h₁ : (eLorentzNorm (1 : K → 𝕜) q 1 μ).toReal = q.toReal := by
    simpa [Pi.one_def] using congrArg ENNReal.toReal h
  simpa [h₁, hq₀.ne'] using (norm_nonneg _).trans (hT 1)

/-- Domination by the normalized Lorentz gauge of a probability measure bounds the
`(q, 1)`-summing norm with the same constant. The measure need not be regular. -/
theorem qpSummingENorm_le_of_lorentz_bound [OpensMeasurableSpace K]
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] (T : C(K, 𝕜) →L[𝕜] E)
    {μ : Measure K} [IsProbabilityMeasure μ] (hq : q ≠ ∞) {C : ℝ}
    (hT : ∀ f, ‖T f‖ ≤ C * ((eLorentzNorm f q 1 μ).toReal / q.toReal)) :
    T.qpSummingENorm q 1 ≤ ENNReal.ofReal C := by
  have hC := T.nonneg_of_lorentz_bound hq hT
  rw [qpSummingENorm_le_ofReal_iff hC]
  refine fun _ ↦ T.norm_toLp_le_mul_weakLpNorm_one_of_mixed_bound μ hq hC fun f ↦ (hT f).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (f.toReal_eLorentzNorm_div_le_integral_rpow_mul_norm_rpow hq) hC

/-- **Optimal Lorentz domination.** A regular probability measure attains the least normalized
Lorentz domination constant among all Borel probability measures. The constant lies between
the `(q, 1)`-summing norm and `q ^ (1 / q)` times that norm. -/
theorem exists_isLeast_lorentz_bound [T2Space K] [BorelSpace K] [Nonempty K]
    [RCLike 𝕜] [NormedSpace 𝕜 E] (T : C(K, 𝕜) →L[𝕜] E) (hq : q ≠ ∞)
    (hT : T.qpSummingENorm q 1 < ∞) :
    ∃ C : ℝ, IsLeast {B : ℝ | ∃ μ : Measure K, IsProbabilityMeasure μ ∧
        ∀ f, ‖T f‖ ≤ B * ((eLorentzNorm f q 1 μ).toReal / q.toReal)} C ∧
      T.qpSummingENorm q 1 ≤ ENNReal.ofReal C ∧
      ENNReal.ofReal C ≤ ENNReal.ofReal (q.toReal ^ (1 / q.toReal)) * T.qpSummingENorm q 1 ∧
      ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧
        ∀ f, ‖T f‖ ≤ C * ((eLorentzNorm f q 1 μ).toReal / q.toReal) := by
  obtain ⟨ν, hν, -, hνT⟩ := T.exists_isProbabilityMeasure_mixed_bound_of_summing hq
    (π := (T.qpSummingENorm q 1).toReal) fun _ ↦ norm_toLp_le_toReal_qpSummingENorm_mul hT.ne
  obtain ⟨C, hmin, μ, hμ, hreg, hm⟩ := T.exists_isLeast_mixed_bound q hνT
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hm 1)
  have hbound := (T.forall_norm_apply_le_mul_eLorentzNorm_div_iff μ hq hC).mpr hm
  refine ⟨C, ⟨⟨μ, hμ, hbound⟩, ?_⟩, T.qpSummingENorm_le_of_lorentz_bound hq hbound,
    ?_, μ, hμ, hreg, hbound⟩
  · rintro B ⟨ρ, hρ, hρT⟩
    exact hmin.2 ⟨ρ, hρ, (T.forall_norm_apply_le_mul_eLorentzNorm_div_iff ρ hq
      (T.nonneg_of_lorentz_bound hq hρT)).mp hρT⟩
  · have h := ENNReal.ofReal_le_ofReal (hmin.2 ⟨ν, hν, hνT⟩)
    rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hT.ne] at h

end Domination

section Factorization

variable [T2Space K] [BorelSpace K] [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Optimal Pisier factorization.** For a Banach target there is a regular probability
measure and a factor through its Lorentz space for which `q * ‖S‖` is the least possible
normalized domination constant, even allowing other Borel probability measures. -/
theorem exists_comp_toLorentz_eq_of_qpSummingENorm_lt_top [Nonempty K] [CompleteSpace E]
    (T : C(K, 𝕜) →L[𝕜] E) (hq : q ≠ ∞) (hT : T.qpSummingENorm q 1 < ∞) :
    ∃ (μ : Measure K) (_ : IsProbabilityMeasure μ), μ.Regular ∧
      ∃ S : Lorentz 𝕜 q 1 μ →L[𝕜] E, S.comp (ContinuousMap.toLorentz q μ 𝕜 hq) = T ∧
        T.qpSummingENorm q 1 ≤ q * ‖S‖ₑ ∧
        q * ‖S‖ₑ ≤ ENNReal.ofReal (q.toReal ^ (1 / q.toReal)) * T.qpSummingENorm q 1 ∧
        ∀ (ρ : Measure K) [IsProbabilityMeasure ρ] (B : ℝ),
          (∀ f, ‖T f‖ ≤ B * ((eLorentzNorm f q 1 ρ).toReal / q.toReal)) → q.toReal * ‖S‖ ≤ B := by
  obtain ⟨C, hmin, hlo, hhi, μ, hμ, hreg, hC⟩ := T.exists_isLeast_lorentz_bound hq hT
  obtain ⟨S, hST, hS⟩ := T.exists_comp_toLorentz_eq hq hC
  have hq₀ := (ENNReal.toReal_pos_iff_ne_top q).mpr hq
  have heq : q.toReal * ‖S‖ = C := by
    refine le_antisymm ?_ (hmin.2 ⟨μ, hμ, fun f ↦ ?_⟩)
    · rw [mul_comm, ← le_div_iff₀ hq₀]
      exact S.opNorm_le_bound (div_nonneg (T.nonneg_of_lorentz_bound hq hC) hq₀.le) fun v ↦
        (hS v).trans_eq (by ring)
    · rw [← hST, comp_apply]
      refine (S.le_opNorm _).trans_eq ?_
      rw [ContinuousMap.norm_toLorentz]
      field_simp
  have he : q * ‖S‖ₑ = ENNReal.ofReal C := by
    rw [← heq, ENNReal.ofReal_mul hq₀.le, ENNReal.ofReal_toReal hq, ofReal_norm]
  exact ⟨μ, hμ, hreg, S, hST, hlo.trans_eq he.symm, he.trans_le hhi,
    fun ρ hρ B hρT ↦ heq.trans_le (hmin.2 ⟨ρ, hρ, hρT⟩)⟩

end Factorization

end ContinuousLinearMap
