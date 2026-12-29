/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
import TauCeti.Analysis.Sobolev.Strip.LocalSobolev
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.MeasureTheory.Function.Lp.Complete

/-!
# The Sobolev embedding `W^{1,p} ⊂ L^q` of the cylinder

Let `V` be a finite-dimensional real normed space. This file proves the Sobolev embedding of the
cylinder `ℝ × S¹` for finite exponents: if `1 ≤ p ≤ q < ∞` and `1 / p ≤ 1 / q + 1 / 2`, then
`W^{1,p}(ℝ × S¹, V)` is contained in `L^q(ℝ × S¹, V)`, with a bounded inclusion.

* `TauCeti.CylinderSobolev.exists_eLpNorm_le_mul_eLpNorm_jet`: the inequality
  `‖ξ‖_{L^q} ≤ C ‖jet ξ‖_{Lᵖ}` for `C¹` sections `ξ` of period one in `t`;
* `TauCeti.CylinderSobolev.exists_eLpNorm_valueL_le`: the inequality `‖x‖_{L^q} ≤ C ‖x‖_{W^{1,p}}`
  for `x ∈ W^{1,p}(ℝ × S¹, V)`.

The second condition on the exponents holds for all `p ≥ 2`, so `W^{1,2}` lies in every `L^q` with
`2 ≤ q < ∞`. The condition `p ≤ q` cannot be dropped, as the cylinder has infinite measure. For
`p > 2` elements of `W^{1,p}` are bounded, which is Morrey's inequality
(`TauCeti.Analysis.Sobolev.Cylinder.Morrey`).

The Sobolev inequality on balls of the plane,
`TauCeti.StripSobolev.exists_eLpNorm_restrict_ball_le`, a consequence of the
Gagliardo–Nirenberg–Sobolev inequality of Mathlib, bounds the `L^q` norm of `ξ` on a window
`(c - 1, c + 1) × [0, 1]` by the `Lᵖ` norm of its jet on a larger window, with a constant that does
not depend on `c`. Integrating the `q`-th powers over `c` gives the inequality on the cylinder,
since `q / p ≥ 1`.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev spaces*, 2nd ed., Academic Press (2003), Chapter 4.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

open StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Sobolev inequality on windows of the cylinder.** For `1 ≤ p` and
`1 / p ≤ 1 / q + 1 / 2`, the integral of `‖ξ‖^q` over the window `(c - 1, c + 1) × [0, 1]` is at
most a constant times the power `q / p` of the integral of `‖jet ξ‖ᵖ` over
`(c - 2, c + 2) × [0, 1]`, for `C¹` maps `ξ` of period one in `t`. -/
private theorem exists_setLIntegral_window_le {p q : ℝ≥0} (hp : 1 ≤ p) (hq : q ≠ 0)
    (hpq : p⁻¹ ≤ q⁻¹ + 2⁻¹) :
    ∃ C : ℝ≥0, ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) → ∀ c : ℝ,
      ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (q : ℝ) ≤
        C * (∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ)) ^ ((q : ℝ) / p) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_restrict_ball_le (V := V) hp hpq
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine ⟨C ^ (q : ℝ) * 5 ^ ((q : ℝ) / p), fun ξ hξ hper c ↦ ?_⟩
  have hsub : Ioo (c - 1) (c + 1) ×ˢ Icc 0 1 ⊆ ball (c, (1 / 2 : ℝ)) 1 := fun z hz ↦ by
    simp only [mem_prod, mem_Ioo, mem_Icc] at hz
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hsub' : ball (c, (1 / 2 : ℝ)) 2 ⊆ Ioo (c - 2) (c + 2) ×ˢ Ioo (-2) 3 := fun z hz ↦ by
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hz
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hjp : Function.Periodic (fun z ↦ ‖jet ξ z‖ₑ ^ (p : ℝ)) ((0 : ℝ), (1 : ℝ)) := fun ⟨s, t⟩ ↦ by
    simp [jet_add_one_of_periodic hper]
  have hIoo : Ioo (-2 : ℝ) 3 ⊆ Ico ((-2 : ℤ) : ℝ) ((-2 : ℤ) + (5 : ℕ)) := fun t ht ↦ by
    push_cast
    exact ⟨ht.1.le, by linarith [ht.2]⟩
  calc ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (q : ℝ)
      ≤ ∫⁻ z in ball (c, (1 / 2 : ℝ)) 1, ‖ξ z‖ₑ ^ (q : ℝ) := lintegral_mono_set hsub
    _ = eLpNorm ξ q (volume.restrict (ball (c, (1 / 2 : ℝ)) 1)) ^ (q : ℝ) :=
        (eLpNorm_nnreal_pow_eq_lintegral hq hξ.continuous.aestronglyMeasurable).symm
    _ ≤ (C * eLpNorm (jet ξ) p (volume.restrict (ball (c, (1 / 2 : ℝ)) 2))) ^ (q : ℝ) := by
        gcongr
        exact hC ξ hξ _
    _ = C ^ (q : ℝ) *
          (∫⁻ z in ball (c, (1 / 2 : ℝ)) 2, ‖jet ξ z‖ₑ ^ (p : ℝ)) ^ ((q : ℝ) / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ q.coe_nonneg, eLpNorm_nnreal_eq_lintegral hp₀
          (continuous_jet hξ).aestronglyMeasurable, ← ENNReal.rpow_mul]
        congr 2
        ring
    _ ≤ C ^ (q : ℝ) * (5 * ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ)) ^
          ((q : ℝ) / p) := by
        gcongr
        exact (lintegral_mono_set hsub').trans
          (hjp.setLIntegral_prod_le_natCast_mul_of_subset_Ico measurableSet_Ioo hIoo)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc]
        push_cast
        rw [ENNReal.coe_rpow_of_nonneg _ q.coe_nonneg, ENNReal.coe_rpow_of_nonneg _ (by positivity)]
        norm_num

/-- **The Sobolev inequality on the cylinder.** For `1 ≤ p ≤ q < ∞` with
`1 / p ≤ 1 / q + 1 / 2` there is a constant `C` such that every `C¹` section `ξ` of period one in
`t` satisfies `‖ξ‖_{L^q} ≤ C ‖jet ξ‖_{Lᵖ}` on the strip `ℝ × [0, 1]`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_jet {p q : ℝ≥0} (hp : 1 ≤ p) (hle : p ≤ q)
    (hpq : p⁻¹ ≤ q⁻¹ + 2⁻¹) :
    ∃ C : ℝ≥0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ 1 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      eLpNorm ξ q stripMeasure ≤ C * eLpNorm (jet ξ) p stripMeasure := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq₀ : 0 < q := hp₀.trans_le hle
  obtain ⟨C, hC⟩ := exists_setLIntegral_window_le (V := V) hp hq₀.ne' hpq
  have hθ : 0 ≤ (q : ℝ) / p - 1 := by
    rw [sub_nonneg, one_le_div (by exact_mod_cast hp₀)]; exact_mod_cast hle
  refine ⟨(C * 4) ^ (1 / (q : ℝ)), fun {ξ} hξ hper ↦ ?_⟩
  set I := ∫⁻ z, ‖ξ z‖ₑ ^ (q : ℝ) ∂stripMeasure
  set J := ∫⁻ z, ‖jet ξ z‖ₑ ^ (p : ℝ) ∂stripMeasure
  set X : ℝ → ℝ≥0∞ := fun c ↦ ∫⁻ z in Ioo (c - 2) (c + 2) ×ˢ Icc 0 1, ‖jet ξ z‖ₑ ^ (p : ℝ)
  have hξm : Measurable fun z ↦ ‖ξ z‖ₑ ^ (q : ℝ) := hξ.continuous.eNorm.measurable.pow_const _
  have hjm : Measurable fun z ↦ ‖jet ξ z‖ₑ ^ (p : ℝ) :=
    (continuous_jet hξ).eNorm.measurable.pow_const _
  -- One factor `X c` of the window inequality is integrated over `c`, the others are at most `J`.
  have hX (c : ℝ) : X c ^ ((q : ℝ) / p) ≤ J ^ ((q : ℝ) / p - 1) * X c := by
    have hXJ : X c ≤ J := lintegral_mono_set (prod_mono (subset_univ _) le_rfl)
    calc X c ^ ((q : ℝ) / p) = X c ^ ((q : ℝ) / p - 1) * X c ^ (1 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hθ zero_le_one, sub_add_cancel]
      _ ≤ _ := by rw [ENNReal.rpow_one]; gcongr
  have hI : 2 * I ≤ C * (J ^ ((q : ℝ) / p - 1) * (4 * J)) := by
    calc 2 * I = ∫⁻ c, ∫⁻ z in Ioo (c - 1) (c + 1) ×ˢ Icc 0 1, ‖ξ z‖ₑ ^ (q : ℝ) := by
          rw [lintegral_setLIntegral_Ioo_sub_add_prod hξm 1 (Icc 0 1), mul_one,
            ENNReal.ofReal_ofNat]
      _ ≤ ∫⁻ c, C * (J ^ ((q : ℝ) / p - 1) * X c) :=
          lintegral_mono fun c ↦ (hC ξ hξ hper c).trans (by gcongr; exact hX c)
      _ = _ := by
          have hXm : Measurable X := measurable_setLIntegral_Ioo_sub_add_prod hjm 2 (Icc 0 1)
          rw [lintegral_const_mul _ (hXm.const_mul _), lintegral_const_mul _ hXm,
            lintegral_setLIntegral_Ioo_sub_add_prod hjm 2 (Icc 0 1),
            show (2 : ℝ) * 2 = 4 by norm_num, ENNReal.ofReal_ofNat]
  have hIJ : I ≤ C * 4 * J ^ ((q : ℝ) / p) :=
    calc I ≤ 2 * I := by rw [two_mul]; exact le_self_add
      _ ≤ C * (J ^ ((q : ℝ) / p - 1) * (4 * J)) := hI
      _ = C * 4 * (J ^ ((q : ℝ) / p - 1) * J ^ (1 : ℝ)) := by rw [ENNReal.rpow_one]; ring
      _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ hθ zero_le_one, sub_add_cancel]
  rw [eLpNorm_nnreal_eq_lintegral hq₀.ne' hξ.continuous.aestronglyMeasurable,
    eLpNorm_nnreal_eq_lintegral hp₀.ne' (continuous_jet hξ).aestronglyMeasurable]
  calc I ^ (1 / (q : ℝ)) ≤ (C * 4 * J ^ ((q : ℝ) / p)) ^ (1 / (q : ℝ)) := by gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ENNReal.coe_rpow_of_nonneg _ (by positivity)]
        push_cast
        congr 2
        field_simp

/-- **The Sobolev embedding `W^{1,p} ⊂ L^q` of the cylinder.** For `1 ≤ p ≤ q < ∞` with
`1 / p ≤ 1 / q + 1 / 2`, in particular for all `2 ≤ p ≤ q < ∞`, there is a constant `C` such that
the value of every `x ∈ W^{1,p}(ℝ × S¹, V)` satisfies `‖x‖_{L^q} ≤ C ‖x‖_{W^{1,p}}`. -/
theorem exists_eLpNorm_valueL_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hle : p ≤ q) (hq : q ≠ ∞)
    (hpq : p⁻¹ ≤ q⁻¹ + 2⁻¹) :
    ∃ C : ℝ≥0, ∀ x : W1p V p, eLpNorm (valueL p x) q stripMeasure ≤ C * ‖x‖ₑ := by
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hle
  have hp₁ : 1 ≤ p := Fact.out
  lift p to ℝ≥0 using hp
  lift q to ℝ≥0 using hq
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hp₁)).ne'
  have hq₀ : q ≠ 0 := ((pos_iff_ne_zero.2 hp₀).trans_le (by exact_mod_cast hle)).ne'
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_mul_eLpNorm_jet (V := V) (p := p) (q := q)
    (by exact_mod_cast hp₁) (by exact_mod_cast hle) (by
      rwa [← ENNReal.coe_le_coe, ENNReal.coe_add, ENNReal.coe_inv hp₀, ENNReal.coe_inv hq₀,
        ENNReal.coe_inv two_ne_zero])
  refine ⟨C, fun x ↦ ?_⟩
  -- Approximate `x` by test sections, and pass to an almost everywhere convergent subsequence.
  obtain ⟨ξ, hξ⟩ := exists_seq_tendsto_toJetClosure x
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((valueL (p : ℝ≥0∞)).continuous.tendsto x).comp hξ)).exists_seq_tendsto_ae
  refine eLpNorm_le_of_ae_tendsto_of_eLpNorm_le_add (ε := fun n ↦
    C * ‖toJetClosure p (testSection V) (ξ (φ n)) - x‖ₑ) hae ?_ (.of_forall fun n ↦ ?_)
  · have h := (tendsto_iff_eNorm_sub_tendsto_zero.1 (hξ.comp hφ.tendsto_atTop))
    simpa using ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)
  · have h₁ : valueL (p : ℝ≥0∞) (toJetClosure p (testSection V) (ξ (φ n))) =ᵐ[stripMeasure]
        (ξ (φ n) : ℝ × ℝ → V) := by
      filter_upwards [coeFn_valueL (toJetClosure p (testSection V) (ξ (φ n))),
        coeFn_jetLp (p : ℝ≥0∞) (ξ (φ n))] with z h₁ h₂
      rw [h₁, coe_toJetClosure, h₂, jet_apply]
    obtain ⟨h2, hper, -⟩ := mem_testSection_iff.1 (ξ (φ n)).property
    simp only [Function.comp_apply]
    rw [eLpNorm_congr_ae h₁, ← mul_add]
    refine (hC (h2.of_le one_le_two) hper).trans ?_
    gcongr
    rw [← eLpNorm_congr_ae (coeFn_jetLp (p : ℝ≥0∞) (ξ (φ n))), ← Lp.eNorm_def,
      ← coe_toJetClosure]
    refine Eq.trans_le ?_ (eNorm_add_le x _)
    rw [add_sub_cancel, ← ofReal_norm, ← ofReal_norm, Submodule.norm_coe]

end TauCeti.CylinderSobolev
