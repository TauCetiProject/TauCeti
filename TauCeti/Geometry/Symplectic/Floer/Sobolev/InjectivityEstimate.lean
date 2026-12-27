/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The estimate of an injective linearized Floer operator

Let `D_u` be the linearized Floer operator along a map `u` from the cylinder to a symplectic vector
space, with essentially bounded coefficients. If its realization
`W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` is injective with closed range, then it is bounded below by the
open mapping theorem. On `C²` sections `ξ` of period one in `t` that vanish outside a strip this is
the estimate `‖ξ‖²_{W^{1,2}} ≤ C ‖D_u ξ‖²_{L²}`
(`TauCeti.SymplecticForm.`
`exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_of_injective`), in the form in
which the gluing estimates of `TauCeti.Geometry.Symplectic.Floer.Splicing` and the local uniqueness
of `TauCeti.Geometry.Symplectic.Floer.LocalUniqueness` assume it.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Appendix A, on Fredholm operators.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open CylinderSobolev StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The injectivity estimate.** Suppose the coefficients of the linearized Floer operator `D_u`
are essentially bounded and its realization `W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` is injective with
closed range. Then there is a constant `C` with `‖ξ‖²_{W^{1,2}} ≤ C ‖D_u ξ‖²_{L²}` for all `C²` maps
`ξ` of period one in `t` that vanish outside a strip. -/
theorem exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_of_injective
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure)
    (hinj : Injective (ω.floerSobolevOperator 2 J Ks Kt u))
    (hclosed : IsClosed (range (ω.floerSobolevOperator 2 J Ks Kt u))) :
    ∃ C, ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
          C * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2 := by
  obtain ⟨K, hK⟩ := ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range _ hinj hclosed
  refine ⟨3 * K ^ 2, fun ξ hξ hper a b _ hvan ↦ ?_⟩
  have hξT : ξ ∈ testSection V := mem_testSection_iff.2 ⟨hξ, hper, max |a| |b| + 1, fun s t hs ↦
    hvan s t fun h ↦ by linarith [abs_le_max_abs_abs h.1.le h.2.le]⟩
  -- The `L²` norm of the jet controls the `W^{1,2}` energy.
  have hjet : Continuous (jet ξ) := continuous_jet (hξ.of_le one_le_two)
  have h₁ : ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
      ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
        3 * ‖jetLp 2 (testSection V) ⟨ξ, hξT⟩‖ ^ 2 := by
    rw [sq_norm_jetLp, integral_strip_eq_setIntegral_Icc_of_jet_eq_zero hvan
      (fun z hz ↦ by simp [hz]), ← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ (measurableSet_Icc.prod measurableSet_Icc) fun z _ ↦ ?_
    · exact (continuous_norm_partialDeriv_sq_add_norm_sq
        (hξ.of_le one_le_two)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    · exact ((hjet.norm.pow 2).const_mul 3).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    · rw [stdComplexLineReal_eq, stdComplexLineImag_eq]
      linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_one_zero_le_norm_jet ξ z) 2,
        pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_zero_one_le_norm_jet ξ z) 2,
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_jet ξ z) 2]
  -- The operator on the jet of `ξ` is `D_u ξ`.
  have h₂ : ‖ω.floerSobolevOperator 2 J Ks Kt u
      ⟨jetLp 2 (testSection V) ⟨ξ, hξT⟩, jetLp_mem_jetClosure _⟩‖ ^ 2 =
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_strip_eq_setIntegral_Icc_of_jet_eq_zero hvan
      fun z hz ↦ by simp [← floerJetCoeff_jet, hz]]
    exact integral_congr_ae ((ω.floerSobolevOperator_jetLp_ae_eq (p := 2) hM ⟨ξ, hξT⟩).mono
      fun z hz ↦ by simp only [hz])
  have h₃ : ‖jetLp 2 (testSection V) ⟨ξ, hξT⟩‖ ≤ K * ‖ω.floerSobolevOperator 2 J Ks Kt u
      ⟨jetLp 2 (testSection V) ⟨ξ, hξT⟩, jetLp_mem_jetClosure _⟩‖ := by
    simpa using hK.le_mul_norm_sub (x := ⟨jetLp 2 (testSection V) ⟨ξ, hξT⟩, jetLp_mem_jetClosure _⟩)
      (y := 0)
  refine h₁.trans ?_
  rw [← h₂, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₃ 2) (by norm_num)

end TauCeti.SymplecticForm
