/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.PaleyWalsh.Bochner
import TauCeti.MeasureTheory.Function.Lp.Basic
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
  let r : ℕ → (Fin n → Bool) → Bool := fun k e ↦ if h : k < n then e ⟨k, h⟩ else false
  have hprefix : bitPrefix r n = id := by
    funext e i
    simp [bitPrefix_apply, r, i.isLt]
  have hsection : ∀ᵐ t ∂ν,
      eLpNorm (paleyWalshProcess r ((1 : 𝕜) • (0 : Lp E p ν) t)
        (fun k a ↦ c k • v k a t) n) p (uniformOn Set.univ) ≤
      C * eLpNorm (paleyWalshProcess r ((0 : Lp E p ν) t)
        (fun k a ↦ v k a t) n) p (uniformOn Set.univ) := by
    filter_upwards [Lp.coeFn_zero E p ν] with t ht
    simpa only [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast, hprefix,
      Function.comp_id, ht, Pi.zero_apply, smul_zero] using
        (cubeBound_iff.mp h) n (fun k a ↦ v k a t) c hc
  simpa only [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast, hprefix,
    Function.comp_id, smul_zero] using
      paleyWalshProcess_transform_bound_Lp_of_ae (uniformOn Set.univ) r hp
        (n : ℤ) (1 : 𝕜) c (0 : Lp E p ν) v hsection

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
  let J : E →ₗ[𝕜] Lp E p ν := indicatorConstLpₗ 𝕜 p hs hs_top
  have hmap (w : (k : ℕ) → (Fin k → Bool) → E) :
      paleyWalshCube 0 (fun k a ↦ J (w k a)) n =
        fun e ↦ J (paleyWalshCube 0 w n e) := by
    funext e
    simp only [map_paleyWalshCube, map_zero]
  have htest := (cubeBound_iff.mp h) n (fun k a ↦ J (v k a)) c hc
  simp_rw [← J.map_smul] at htest
  rw [hmap, hmap] at htest
  exact (eLpNorm_indicatorConstLp_comp_le_mul_iff hp hs hs0
    hs_top _ _ C).mp htest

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
