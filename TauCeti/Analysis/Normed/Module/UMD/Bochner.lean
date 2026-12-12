/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.PaleyWalsh.Bochner
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.FiniteFamily
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Optimal UMD cube constants of Bochner spaces

At a matching finite exponent, every admissible cube bound in a fibre is admissible in its
Bochner Lᵖ space. If the measure has a measurable set of positive finite mass, the admissible
bounds, and hence the optimal constants, coincide. Without such a set the Bochner space is
zero and its optimal constant is zero. The measure need not be σ-finite, and the fibre need
not be complete. The results include the endpoint exponent one.

The upper estimate uses finite weighted Fubini. Constant indicators recover the fibre
estimate, since their common norm factor cancels.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 291–294.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E α : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace α] {ν : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}

/-- An admissible cube bound lifts to the Bochner space at the matching finite exponent,
without any restriction on the measure. -/
theorem CubeBound.bochner (h : CubeBound 𝕜 E p C) (hp : p ≠ ∞) :
    CubeBound 𝕜 (Lp E p ν) p C := by
  rw [cubeBound_iff]
  intro n v c hc
  apply eLpNorm_le_mul_of_ae_section_le _ _ hp
  have hcoe := ae_all_iff.2 fun e ↦ coeFn_paleyWalshCube (0 : Lp E p ν) v n e
  have hcoe' := ae_all_iff.2 fun e ↦
    coeFn_paleyWalshCube (0 : Lp E p ν) (fun k a ↦ c k • v k a) n e
  have hsmul : ∀ᵐ t ∂ν, ∀ k a, (c k • v k a : Lp E p ν) t = c k • v k a t :=
    ae_all_iff.2 fun k ↦ ae_all_iff.2 fun a ↦ Lp.coeFn_smul (c k) (v k a)
  filter_upwards [hcoe, hcoe', hsmul, Lp.coeFn_zero E p ν] with t ht ht' hs hzero
  simpa only [ht, ht', hs, hzero, Pi.zero_apply, Pi.smul_apply] using
    (cubeBound_iff.mp h) n (fun k a ↦ v k a t) c hc

/-- The optimal cube constant cannot increase on passing to a Bochner space at the matching
finite exponent, even if the measure has no set of positive finite mass. -/
theorem beta_bochner_le (hp : p ≠ ∞) : beta 𝕜 (Lp E p ν) p ≤ beta 𝕜 E p :=
  le_beta_iff.mpr fun _ h ↦ (h.bochner hp).beta_le

/-- When the measure has a measurable set of positive finite mass, the fibre and its
matching-exponent Bochner space have exactly the same admissible cube bounds. -/
theorem cubeBound_bochner_iff (hp : p ≠ ∞) {s : Set α} (hs : MeasurableSet s)
    (hs0 : ν s ≠ 0) (hs_top : ν s ≠ ∞) :
    CubeBound 𝕜 (Lp E p ν) p C ↔ CubeBound 𝕜 E p C := by
  refine ⟨?_, fun h ↦ h.bochner hp⟩
  intro h
  rw [cubeBound_iff]
  intro n v c hc
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let J : E →ₗ[𝕜] Lp E p ν := indicatorConstLpₗ 𝕜 p hs hs_top
  have hnorm (f : (Fin n → Bool) → E) :
      eLpNorm (fun e ↦ J (f e)) p (uniformOn Set.univ) =
        ν s ^ (1 / p.toReal) * eLpNorm f p (uniformOn Set.univ) := by
    rw [← eLpNorm_eNorm _ AEStronglyMeasurable.of_discrete]
    simp only [J, indicatorConstLpₗ_apply, eNorm_indicatorConstLp hp0 hp hs hs_top,
      mul_comm _ (ν s ^ (1 / p.toReal))]
    rw [eLpNorm_const_mul_ennreal AEStronglyMeasurable.of_discrete,
      eLpNorm_eNorm _ AEStronglyMeasurable.of_discrete]
  have hmap (w : (k : ℕ) → (Fin k → Bool) → E) :
      paleyWalshCube 0 (fun k a ↦ J (w k a)) n =
        fun e ↦ J (paleyWalshCube 0 w n e) := by
    funext e
    simp only [map_paleyWalshCube, map_zero]
  have htest := (cubeBound_iff.mp h) n (fun k a ↦ J (v k a)) c hc
  simp_rw [← J.map_smul] at htest
  rw [hmap, hnorm, hmap, hnorm] at htest
  rw [mul_left_comm (C : ℝ≥0∞)] at htest
  have hmass0 : ν s ^ (1 / p.toReal) ≠ 0 := by
    exact fun hz ↦ hs0 ((ENNReal.rpow_eq_zero_iff_of_pos
      (one_div_pos.2 (ENNReal.toReal_pos hp0 hp))).1 hz)
  exact (ENNReal.mul_le_mul_iff_right hmass0
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hs_top)).1 htest

/-- A Bochner space at a matching finite exponent has the same optimal cube constant as its
fibre whenever the measure has a measurable set of positive finite mass. -/
@[simp]
theorem beta_bochner (hp : p ≠ ∞)
    (hν : ∃ s : Set α, MeasurableSet s ∧ ν s ≠ 0 ∧ ν s ≠ ∞) :
    beta 𝕜 (Lp E p ν) p = beta 𝕜 E p := by
  obtain ⟨s, hs, hs0, hs_top⟩ := hν
  apply le_antisymm (beta_bochner_le hp)
  exact le_beta_iff.mpr fun C h ↦ ((cubeBound_bochner_iff hp hs hs0 hs_top).mp h).beta_le

/-- If every measurable set of finite mass is null, a finite-exponent Bochner space is zero,
so its optimal cube constant is zero. -/
@[simp]
theorem beta_bochner_eq_zero (hp : p ≠ ∞)
    (hν : ∀ s : Set α, MeasurableSet s → ν s ≠ ∞ → ν s = 0) :
    beta 𝕜 (Lp E p ν) p = 0 := by
  have : Subsingleton (Lp E p ν) := (subsingleton_Lp_iff hp).mpr (Or.inr hν)
  exact beta_of_indiscreteTopology

end TauCeti.UMD
