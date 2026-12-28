/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.WeakDeriv

/-!
# Decay of the elements of `W^{1,p}` of a conformal metric

Let `ρ` be a conformal weight of bounded geometry on an open set `U ⊆ ℝ × ℝ` and `2 < p < ∞`. An
element of `W^{1,p}_0(U, V)` is a limit of jets of test sections, which vanish off compact subsets
of `U`, and the Sobolev embedding is continuous into the bounded continuous functions. So both the
continuous representative and the `Lᵖ` jet of an element are small off a compact subset of `U`.
Near the ends of a surface with cylindrical ends this is the statement that the sections in
`W^{1,p}` tend to zero along the ends.

## Main results

* `TauCeti.ConformalSobolev.exists_isCompact_norm_continuousValue_lt_and_eLpNorm_lt`: off a compact
  subset of `U` the continuous representative is less than `ε` and the jet has `Lᵖ` norm less than
  `ε`.
* `TauCeti.ConformalSobolev.ae_eq_orthonormalJet_continuousValue`: an element whose continuous
  representative is `C¹` on `U` is the class of the orthonormal jet of its representative.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The elements of `W^{1,p}` decay.** For a weight of bounded geometry on `U` and
`2 < p < ∞`, every element `x` of `W^{1,p}_0(U, V)` is small off a compact subset `L` of `U`: its
continuous representative has norm less than `ε` at every point off `L`, and its jet has `Lᵖ` norm
less than `ε` over the complement of `L`. -/
theorem exists_isCompact_norm_continuousValue_lt_and_eLpNorm_lt (hρ : HasBoundedGeometry U ρ)
    (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p V U ρ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, IsCompact L ∧ L ⊆ U ∧ (∀ z ∉ L, ‖continuousValue p hρ x z‖ < ε) ∧
      eLpNorm (x : Lp (V × V × V) p (areaMeasure U ρ)) p ((areaMeasure U ρ).restrict Lᶜ) <
        ENNReal.ofReal ε := by
  -- Approximate `x` by the jet of a test section `ξ`, and take the support of `ξ` for `L`.
  have hcont : Continuous fun y : W1p V U ρ p ↦ ‖continuousValue p hρ (y - x)‖ + ‖y - x‖ := by
    fun_prop
  obtain ⟨ξ, hξ⟩ := (denseRange_toW1p (V := V) p hρ.isWeight).exists_mem_open
    (isOpen_lt hcont continuous_const) ⟨x, show _ < ε by simpa using hε⟩
  replace hξ : ‖continuousValue p hρ (toW1p p hρ.isWeight ξ - x)‖ +
    ‖toW1p p hρ.isWeight ξ - x‖ < ε := hξ
  obtain ⟨-, hc, hU⟩ := mem_testSection_iff.1 ξ.property
  refine ⟨tsupport (ξ : ℝ × ℝ → V), hc, hU, fun z hz ↦ ?_, ?_⟩
  · have h := (continuousValue p hρ (toW1p p hρ.isWeight ξ - x)).norm_coe_le_norm z
    rw [map_sub, sub_apply, coe_continuousValue_toW1p hρ hp hpt,
      image_eq_zero_of_notMem_tsupport hz, zero_sub, norm_neg] at h
    linarith [norm_nonneg (toW1p p hρ.isWeight ξ - x), map_sub (continuousValue p hρ)
      (toW1p p hρ.isWeight ξ) x ▸ h]
  · have hae : (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[(areaMeasure U ρ).restrict
        (tsupport (ξ : ℝ × ℝ → V))ᶜ] -((toW1p p hρ.isWeight ξ - x : W1p V U ρ p) :
          Lp (V × V × V) p (areaMeasure U ρ)) := by
      filter_upwards [ae_restrict_mem (isClosed_tsupport _).isOpen_compl.measurableSet,
        ae_restrict_of_ae (coeFn_jetLp p hρ.isWeight ξ),
        ae_restrict_of_ae (Lp.coeFn_sub (jetLp p hρ.isWeight ξ) (x : Lp _ p _))] with z hz h₁ h₂
      rw [Pi.neg_apply, Submodule.coe_sub, coe_toW1p, h₂, Pi.sub_apply, h₁,
        orthonormalJet_eq_zero_of_notMem_tsupport hz, zero_sub, neg_neg]
    rw [eLpNorm_congr_ae hae, eLpNorm_neg]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt ?_
    rw [← Lp.eNorm_def, ← ofReal_norm, Submodule.norm_coe]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2
      (by linarith [norm_nonneg (continuousValue p hρ (toW1p p hρ.isWeight ξ - x))])

/-- **An element with a `C¹` representative is its jet.** For a weight of bounded geometry on `U`
and `2 < p < ∞`, if the continuous representative of `x ∈ W^{1,p}_0(U, V)` is of class `C¹` on `U`,
then `x` is the class of the orthonormal jet of the representative. -/
theorem ae_eq_orthonormalJet_continuousValue (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) (x : W1p V U ρ p) (hx : ContDiffOn ℝ 1 (continuousValue p hρ x) U) :
    (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
      orthonormalJet ρ (continuousValue p hρ x) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hD := (ContDiffOn.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⟨U, hρ.isWeight.isOpen⟩)
    hx).ae_eq (hasWeakFDerivOn_continuousValue hρ hp hpt x)
  filter_upwards [fst_ae_eq_continuousValue hρ hp hpt x,
    (areaMeasure_absolutelyContinuous (U := U) (ρ := ρ)).ae_le hD,
    ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet] with z h₁ h₂ hz
  have hs : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (hρ.isWeight.pos z hz)).ne'
  rw [orthonormalJet_apply, h₂, ← h₁]
  simp [smul_smul, inv_mul_cancel₀ hs]

end TauCeti.ConformalSobolev
