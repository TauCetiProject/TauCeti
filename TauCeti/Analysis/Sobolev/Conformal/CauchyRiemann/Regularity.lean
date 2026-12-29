/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.LocalEstimate
import TauCeti.Analysis.Sobolev.Conformal.Averaging
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Regularity for Cauchy–Riemann operators on a planar domain of bounded geometry

Let `M` be a Cauchy–Riemann field (`TauCeti.ConformalSobolev.IsCauchyRiemannField`) over a conformal
weight `ρ` of bounded geometry on an open set `U` of the plane, and let `μ = ρ ds dt`. Taking the
`p`th power of the interior estimate on the balls `B(z)` of radius `c / √(ρ z)` and integrating over
the centre `z` gives, for `1 < p < ∞`,

`‖f‖_p^p ≤ K (‖M f‖_p^p + ∫ ‖ξ‖_{L²(B(z))}^p dμ(z))`

for weak jets `f = (ξ, ξ_s, ξ_t)`. For `p ≥ 2` and `ξ` in `L²(U)`, the last integral is at most
`‖ξ‖₂^(p-2)` times the integral of `‖ξ‖²_{L²(B(z))}`, hence at most a constant times `‖ξ‖₂^p`. So a
weak jet in `L²` whose image under the operator lies in `Lᵖ` lies in `Lᵖ`.

## Main results

* `TauCeti.ConformalSobolev.IsCauchyRiemannField.exists_eLpNorm_rpow_le`: the interior estimates,
  summed over `U`.
* `TauCeti.ConformalSobolev.IsCauchyRiemannField.memLp_of_memLp_two`: for `2 ≤ p < ∞`, a weak jet
  `f` in `L²` with `M f` in `Lᵖ` lies in `Lᵖ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.4
  and Section 3.1.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {c C : ℝ} {p : ℝ≥0∞}
variable {J : ℝ × ℝ → V →L[ℝ] V} {M : ℝ × ℝ → V × V × V →L[ℝ] V}

/-- **The averaged interior estimate.** For a Cauchy–Riemann field `M` over a weight of bounded
geometry and `1 < p < ∞`, the integral of `‖f‖ᵖ` for a weak jet `f = (ξ, ξ_s, ξ_t)` is at most a
constant times the sum of the integral of `‖M f‖ᵖ` and of the integral over `z` of the `p`th powers
of the `L²` norms of `ξ` on the balls of radius `c / √(ρ z)` about `z`. -/
theorem IsCauchyRiemannField.exists_eLpNorm_rpow_le (hM : IsCauchyRiemannField U ρ J M)
    (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    (hp : 1 < p) (hpt : p ≠ ∞) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (q : ℝ≥0∞) (f : ℝ × ℝ → V × V × V), 2 ≤ q → IsWeakJet hρ.isOpen ρ f →
      MemLp f q (areaMeasure U ρ) → MemLp (fun z ↦ M z (f z)) p (areaMeasure U ρ) →
        eLpNorm f p (areaMeasure U ρ) ^ p.toReal ≤
          K * (eLpNorm (fun z ↦ M z (f z)) p (areaMeasure U ρ) ^ p.toReal +
            ∫⁻ z, eLpNorm (fun z ↦ (f z).1) 2
              ((areaMeasure U ρ).restrict (ball z (c / √(ρ z)))) ^ p.toReal ∂areaMeasure U ρ) := by
  set μ := areaMeasure U ρ
  have hp0 : p ≠ 0 := (one_pos.trans hp).ne'
  have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp.le
  obtain ⟨K, hK, hKb⟩ := hM.exists_eLpNorm_restrict_ball_le hρ hc hC hp hpt
  obtain ⟨A₁, hA₁, hA₁b⟩ := exists_lintegral_le_mul_lintegral_lintegral_ball hρ hc hC
  obtain ⟨A₂, hA₂, hA₂b⟩ := exists_lintegral_lintegral_ball_le hρ hc hC
  set K' : ℝ≥0∞ := K ^ p.toReal * 2 ^ (p.toReal - 1) with hK'
  have hK't : K' ≠ ∞ := ENNReal.mul_ne_top (by finiteness)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by finiteness))
  refine ⟨A₁ * (K' * (A₂ + 1)), by finiteness, fun q f hq hf hfq hg ↦ ?_⟩
  have hfm : AEStronglyMeasurable f μ := hfq.aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun z ↦ M z (f z)) μ := hg.aestronglyMeasurable
  set b : ℝ × ℝ → ℝ≥0∞ := fun z ↦ eLpNorm (fun z ↦ (f z).1) 2 (μ.restrict (ball z (c / √(ρ z))))
  -- the estimate on each ball, raised to the `p`th power
  have hball : ∀ z ∈ U, ∫⁻ x in ball z (c / 2 / √(ρ z)), ‖f x‖ₑ ^ p.toReal ∂μ ≤
      K' * (∫⁻ x in ball z (c / √(ρ z)), ‖M x (f x)‖ₑ ^ p.toReal ∂μ + b z ^ p.toReal) :=
    fun z hz ↦ by
      rw [lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hpt hfm.restrict,
        lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hpt hgm.restrict]
      refine (ENNReal.rpow_le_rpow (hKb q f hq hf hfq hg z hz) (by positivity)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hK', mul_assoc]
      gcongr
      exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hP
  calc eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ :=
        (lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hpt hfm).symm
    _ ≤ A₁ * ∫⁻ z, ∫⁻ x in ball z (c / 2 / √(ρ z)), ‖f x‖ₑ ^ p.toReal ∂μ ∂μ :=
        hA₁b _ (hfm.eNorm.pow_const _)
    _ ≤ A₁ * ∫⁻ z, K' * (∫⁻ x in ball z (c / √(ρ z)), ‖M x (f x)‖ₑ ^ p.toReal ∂μ +
          b z ^ p.toReal) ∂μ := by
        gcongr A₁ * ?_
        exact lintegral_mono_ae ((ae_areaMeasure_mem hρ.isOpen.measurableSet).mono hball)
    _ = A₁ * (K' * (∫⁻ z, ∫⁻ x in ball z (c / √(ρ z)), ‖M x (f x)‖ₑ ^ p.toReal ∂μ ∂μ +
          ∫⁻ z, b z ^ p.toReal ∂μ)) := by
        rw [lintegral_const_mul' _ _ hK't, lintegral_add_left'
          (hρ.aemeasurable_lintegral_ball c (hgm.eNorm.pow_const _))]
    _ ≤ A₁ * (K' * (A₂ * eLpNorm (fun z ↦ M z (f z)) p μ ^ p.toReal +
          ∫⁻ z, b z ^ p.toReal ∂μ)) := by
        rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hpt hgm]
        gcongr
        exact hA₂b _ (hgm.eNorm.pow_const _)
    _ ≤ A₁ * (K' * ((A₂ + 1) * eLpNorm (fun z ↦ M z (f z)) p μ ^ p.toReal +
          (A₂ + 1) * ∫⁻ z, b z ^ p.toReal ∂μ)) := by
        gcongr
        · exact le_self_add
        · exact le_mul_of_one_le_left zero_le le_add_self
    _ = _ := by ring

/-- **Integrability of weak jets, from `L²` to `Lᵖ`.** For a Cauchy–Riemann field `M` over a weight
of bounded geometry and `2 ≤ p < ∞`, a weak jet `f` in `L²` with `M f` in `Lᵖ` lies in `Lᵖ`. -/
theorem IsCauchyRiemannField.memLp_of_memLp_two (hM : IsCauchyRiemannField U ρ J M)
    (hρ : HasBoundedGeometry U ρ) (hp : 2 ≤ p) (hpt : p ≠ ∞) {f : ℝ × ℝ → V × V × V}
    (hf : IsWeakJet hρ.isWeight.isOpen ρ f) (hf2 : MemLp f 2 (areaMeasure U ρ))
    (hg : MemLp (fun z ↦ M z (f z)) p (areaMeasure U ρ)) : MemLp f p (areaMeasure U ρ) := by
  obtain ⟨c, hc, C, hC⟩ := hρ.exists_ball
  have hw := hρ.isWeight
  obtain ⟨K, hK, hKb⟩ := hM.exists_eLpNorm_rpow_le hw hc hC (ENNReal.one_lt_two.trans_le hp) hpt
  obtain ⟨A, hA, hAb⟩ := exists_lintegral_lintegral_ball_le hw hc hC
  set μ := areaMeasure U ρ
  have hp0 : p ≠ 0 := (two_pos.trans_le hp).ne'
  have hP : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hf₁ : MemLp (fun z ↦ (f z).1) 2 μ := (ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp' hf2
  have h₂ (ν : Measure (ℝ × ℝ)) (hν : AEStronglyMeasurable (fun z ↦ (f z).1) ν) :
      ∫⁻ x, ‖(f x).1‖ₑ ^ (2 : ℝ) ∂ν = eLpNorm (fun z ↦ (f z).1) 2 ν ^ (2 : ℝ) := by
    simpa using lintegral_rpow_enorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top hν
  have hb : ∫⁻ z, eLpNorm (fun z ↦ (f z).1) 2 (μ.restrict (ball z (c / √(ρ z)))) ^ p.toReal ∂μ ≤
      eLpNorm (fun z ↦ (f z).1) 2 μ ^ (p.toReal - 2) *
        (A * eLpNorm (fun z ↦ (f z).1) 2 μ ^ (2 : ℝ)) := by
    calc _ ≤ ∫⁻ z, eLpNorm (fun z ↦ (f z).1) 2 μ ^ (p.toReal - 2) *
          ∫⁻ x in ball z (c / √(ρ z)), ‖(f x).1‖ₑ ^ (2 : ℝ) ∂μ ∂μ := lintegral_mono fun z ↦ by
            rw [h₂ _ hf₁.aestronglyMeasurable.restrict]
            calc _ = eLpNorm (fun z ↦ (f z).1) 2 (μ.restrict (ball z (c / √(ρ z)))) ^
                    (p.toReal - 2) * eLpNorm (fun z ↦ (f z).1) 2
                      (μ.restrict (ball z (c / √(ρ z)))) ^ (2 : ℝ) := by
                    rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) two_pos.le]
                    simp
              _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow
                    (eLpNorm_mono_measure _ Measure.restrict_le_self) (by linarith)) le_rfl
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith)
            hf₁.eLpNorm_ne_top), ← h₂ _ hf₁.aestronglyMeasurable]
          gcongr
          exact hAb _ (hf₁.aestronglyMeasurable.eNorm.pow_const _)
  have h := hKb 2 f le_rfl hf hf2 hg
  refine (memLp_iff_eLpNorm_of_ne_zero hp0).2 ((ENNReal.rpow_lt_top_iff_of_pos
    (ENNReal.toReal_pos hp0 hpt)).1 (h.trans_lt (ENNReal.mul_lt_top hK.lt_top
      (ENNReal.add_lt_top.2 ⟨?_, hb.trans_lt ?_⟩))))
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hg.eLpNorm_ne_top
  · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) hf₁.eLpNorm_ne_top)
      (ENNReal.mul_lt_top hA.lt_top (ENNReal.rpow_lt_top_of_nonneg two_pos.le hf₁.eLpNorm_ne_top))

end TauCeti.ConformalSobolev
