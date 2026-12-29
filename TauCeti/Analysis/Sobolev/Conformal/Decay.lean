/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Analysis.Sobolev.Conformal.WeakDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

/-!
# Continuous representatives of `W^{1,p}` sections off compact sets, and their jets

Let `ρ (ds² + dt²)` be a conformal metric of bounded geometry on an open set `U ⊆ ℝ × ℝ`, and let
`2 < p < ∞`. The elements of `W^{1,p}_0(U, V)` have bounded continuous representatives
(`TauCeti.ConformalSobolev.continuousValue`). This file shows two properties of them.

* The representative and the `Lᵖ` jet are small off a compact subset of `U`
  (`TauCeti.ConformalSobolev.exists_isCompact_norm_continuousValue_lt_and_eLpNorm_lt`, and
  `TauCeti.ConformalSobolev.exists_isCompact_forall_norm_continuousValue_lt` for the representative
  alone), since this is so for the compactly supported sections, which are dense, and the embedding
  into the bounded continuous functions is bounded. On a surface with cylindrical ends this says
  that the elements of `W^{1,p}_0` tend to zero along the ends.
* If the representative is `C¹` on `U`, then the element is the class of its orthonormal jet
  (`TauCeti.ConformalSobolev.ae_eq_orthonormalJet_continuousValue`), since classical derivatives are
  weak derivatives. Applied to differences, this shows that elements whose representatives agree on
  `U` are equal (`TauCeti.ConformalSobolev.eq_of_eqOn_continuousValue`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Appendix B.1, on the Sobolev embedding for `p > 2`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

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

/-- **Elements of `W^{1,p}_0(U)` are small off compact subsets of `U`.** For `2 < p < ∞`, a weight
of bounded geometry on `U` and `ε > 0`, the continuous representative of an element of
`W^{1,p}_0(U, V)` has norm less than `ε` off a compact subset of `U`. -/
theorem exists_isCompact_forall_norm_continuousValue_lt (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) (x : W1p V U ρ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ U, IsCompact K ∧ ∀ z ∉ K, ‖continuousValue p hρ x z‖ < ε := by
  obtain ⟨L, hL, hLU, h, -⟩ :=
    exists_isCompact_norm_continuousValue_lt_and_eLpNorm_lt hρ hp hpt x hε
  exact ⟨L, hLU, hL, h⟩

/-- **An element of `W^{1,p}_0(U)` with a `C¹` representative is the class of its orthonormal jet.**
For `2 < p < ∞` and a weight of bounded geometry on `U`, let the continuous representative `ξ` of
`x ∈ W^{1,p}_0(U, V)` be `C¹` on `U`. Then `x = (ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` almost
everywhere. -/
theorem ae_eq_orthonormalJet_continuousValue (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) {x : W1p V U ρ p} (hx : ContDiffOn ℝ 1 (continuousValue p hρ x) U) :
    (x : Lp (V × V × V) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
      orthonormalJet ρ (continuousValue p hρ x) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  -- The classical derivative on `U` is the weak derivative.
  have hD := (hx.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⟨U, hρ.isWeight.isOpen⟩)).ae_eq
    (hasWeakFDerivOn_continuousValue hρ hp hpt x)
  filter_upwards [fst_ae_eq_continuousValue hρ hp hpt x,
    areaMeasure_absolutelyContinuous.ae_le hD,
    ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet] with z h₁ h₂ hz
  have hs : √(ρ z) ≠ 0 := (Real.sqrt_pos.2 (hρ.isWeight.pos z hz)).ne'
  rw [orthonormalJet_apply, h₂]
  refine Prod.ext h₁ (Prod.ext ?_ ?_) <;> simp [smul_smul, inv_mul_cancel₀ hs]

/-- For `2 < p < ∞` and a weight of bounded geometry on `U`, two elements of `W^{1,p}_0(U, V)` whose
continuous representatives agree on `U` are equal. -/
theorem eq_of_eqOn_continuousValue (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {x y : W1p V U ρ p} (h : EqOn (continuousValue p hρ x) (continuousValue p hρ y) U) :
    x = y := by
  -- The representative of `x - y` vanishes on `U`, so it is `C¹` there, with vanishing jet.
  have h0 : EqOn (continuousValue p hρ (x - y)) 0 U := fun z hz ↦ by
    rw [map_sub, sub_apply, h hz, sub_self, Pi.zero_apply]
  refine sub_eq_zero.1 (Subtype.ext (Lp.ext ?_))
  filter_upwards [ae_eq_orthonormalJet_continuousValue hρ hp hpt (contDiffOn_const.congr h0),
    ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet,
    Lp.coeFn_zero (V × V × V) p (areaMeasure U ρ)] with z h₁ hz h₂
  rw [h₁, orthonormalJet_apply, h0 hz,
    (h0.eventuallyEq_of_mem (hρ.isWeight.isOpen.mem_nhds hz)).fderiv_eq, Submodule.coe_zero,
    h₂]
  simp

end TauCeti.ConformalSobolev
