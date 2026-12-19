/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Maximal.Extrapolation
import TauCeti.Probability.Martingale.Transform.Normalization

/-!
# Maximal extrapolation from a weak Hardy bound

A weak Hardy bound for a predictable operator-valued martingale transform controls its maximal
truncations at every finite exponent at least one, including the strong Hardy endpoint. The
coefficients need only have strongly measurable evaluations; no separate uniform bound on their
operator norms is required. Inactive coefficients can be discarded without changing any finite
test, and the weak bound itself controls the remaining coefficients.

The theorem applies to martingales on a cover that are almost everywhere constant outside a
finite time window and whose terminal value lies in the output exponent's Bochner space. The
weak bound is tested on all finite windows, with constants independent of the window.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Theorem 3.5.4 and §§3.5.b–3.5.c.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y}

/-- A weak `H^q → L^{q,∞}` bound on all finite tests gives the strong maximal
`Hᵖ → Lᵖ` bound `113 p (1 + p / q) K`, for every `1 ≤ p < ∞`. This includes the
strong `H¹ → L¹` endpoint. Only predictability of the evaluations of the original coefficients
is assumed: the weak bound supplies the effective coefficient bounds by normalization. -/
theorem MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_weak_hardy
    {q p : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ∞) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {K : ℝ≥0}
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLorentzNorm (martingaleTransform z v a g b) q ∞ μ ≤
        K * eLpNorm (runningMax g b) q μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b : ℤ} (hab : a ≤ b)
    (ha : ∀ j ≤ a, f j =ᵐ[μ] f a) (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b)
    (hfp : MemLp (f b) p μ) :
    eLpNorm (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a f n ω‖ₑ) p μ ≤
      ENNReal.ofReal (113 * p.toReal * (1 + p.toReal / q.toReal)) * K *
        eLpNorm (fun ω ↦ ⨆ j ∈ Icc a b, ‖f j ω‖ₑ) p μ := by
  obtain ⟨z', v', hz', hv', -, -, -, -, heq, -, hweak⟩ :=
    exists_normalized_transform_coefficients (μ := μ) hz hv
  have hbounds := hweak q K hq hq_top hK
  let L : ℝ≥0 := 2 ^ q.toReal⁻¹ * K
  have hL : (L : ℝ) = 2 ^ q.toReal⁻¹ * K := by simp [L, NNReal.coe_rpow]
  have hKL : (K : ℝ) ≤ L := by
    have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity : 0 ≤ q.toReal⁻¹)
    rw [hL]
    nlinarith [K.coe_nonneg]
  have hzL (x : E) : ∀ᵐ ω ∂μ, ‖z' ω x‖ ≤ L * ‖x‖ := by
    filter_upwards [(hbounds x).1] with ω hω
    have h := ENNReal.toReal_mono (by finiteness) hω
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hKL (norm_nonneg _))
  have hvL (j : ℤ) (x : E) : ∀ᵐ ω ∂μ, ‖v' j ω x‖ ≤ L * ‖x‖ := by
    filter_upwards [(hbounds x).2 j] with ω hω
    have h := ENNReal.toReal_mono (by finiteness) hω
    rw [hL]
    simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv] using h
  have hK' : ∀ ⦃c d : ℤ⦄, c ≤ d → ∀ ⦃u : ℤ → Ω → E⦄, MartingaleOnCover u ℱ μ →
      (∀ j ≤ c, u j = 0) → (∀ j, d ≤ j → u j = u d) → MemLp (u d) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc c d, v' j ω (u j ω - u (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax u d) q μ := by
    intro c d hcd u hu hu₀ hu₁ huq
    have hu₂ (j : ℤ) (hj : j ≤ c) : u j = u c := by rw [hu₀ j hj, hu₀ c le_rfl]
    have h := hK hcd hu hu₂ hu₁ huq
    rw [← eLorentzNorm_congr_ae (heq u hu q d hq hq_top huq c
      (fun j hj ↦ .of_eq (hu₂ j hj)) d)] at h
    rw [funext (martingaleTransform_apply z' v' c u d)] at h
    simpa only [hu₀ c le_rfl, Pi.zero_apply, map_zero, zero_add] using h
  have hmax := hf.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le hq hq_top hp hp_top hK'
    (L := L) hL.le (fun x ↦ ((hz' x).mono ((iInf_le _ a).trans (ℱ.le a))).aestronglyMeasurable)
    hzL (fun j _ x ↦ (hv' j x).mono (ℱ.mono (by omega))) (fun j _ x ↦ hvL j x) hab ha hb
  have hmaxeq : (fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z' v' a f n ω‖ₑ) =ᵐ[μ]
      fun ω ↦ ⨆ n ∈ Icc a b, ‖martingaleTransform z v a f n ω‖ₑ := by
    filter_upwards [ae_all_iff.2 (fun n ↦ heq f hf p b hp hp_top hfp a ha n)] with ω hω
    simp only [hω]
  rwa [eLpNorm_congr_ae hmaxeq] at hmax

end TauCeti
