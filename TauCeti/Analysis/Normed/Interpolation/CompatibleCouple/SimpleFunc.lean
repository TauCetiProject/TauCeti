/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.MeasureTheory.Function.SimpleFunc.Compatible

/-!
# Simple approximation in the intersection of a compatible couple

Compatible endpoint functions admit common simple approximations taking values in the fibre
intersection. If the first function belongs to a finite-exponent Lebesgue space and the second
belongs to any Lebesgue space, the first endpoint error tends to zero and the second stays
bounded. Consequently the geometric mean of the endpoint errors tends to zero, including when
the second exponent is infinity. These are the simple approximants needed for density in
interpolation spaces of Bochner functions.

The construction uses `MeasureTheory.MemLp.exists_compatible_simpleFunc_tendsto_eLpNorm_sub`
and packages its compatible pairs as intersection-valued simple functions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2 (interpolation of Bochner spaces).
-/

public section

open MeasureTheory Filter Function Set
open scoped ENNReal Topology

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V α : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [MeasurableSpace α] {μ : Measure α} {p₀ p₁ : ℝ≥0∞}

/-- Compatible endpoint functions have simple approximants with finite-measure support in the fibre
intersection. The first endpoint error tends to zero, the second is bounded by the norm of the
second function plus `1/n`, and every nontrivial geometric mean of the errors tends to zero.
The measure is arbitrary, and the second endpoint exponent may be infinite. -/
theorem exists_simpleFunc_inter_tendsto_eLpNorm_sub
    (C : CompatibleCouple 𝕜 X₀ X₁ V) {f₀ : α → X₀} {f₁ : α → X₁}
    (hf₀ : MemLp f₀ p₀ μ) (hf₁ : MemLp f₁ p₁ μ)
    (hp₀ : 1 ≤ p₀) (hp₀' : p₀ ≠ ∞) (hp₁ : 1 ≤ p₁)
    (hc : ∀ᵐ a ∂μ, C.embed₀ (f₀ a) = C.embed₁ (f₁ a)) :
    ∃ u : ℕ → SimpleFunc α C.inter,
      (∀ n, μ (support (u n)) < ∞) ∧
      Tendsto (fun n ↦ eLpNorm (fun a ↦ C.interFst (u n a) - f₀ a) p₀ μ) atTop (𝓝 0) ∧
      (∀ n, eLpNorm (fun a ↦ C.interSnd (u n a) - f₁ a) p₁ μ ≤
        eLpNorm f₁ p₁ μ + (n : ℝ≥0∞)⁻¹) ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, Tendsto (fun n ↦
        eLpNorm (fun a ↦ C.interFst (u n a) - f₀ a) p₀ μ ^ (1 - θ) *
        eLpNorm (fun a ↦ C.interSnd (u n a) - f₁ a) p₁ μ ^ θ) atTop (𝓝 0) := by
  classical
  obtain ⟨v, w, hvw, hs, hv, hw⟩ :=
    hf₀.exists_compatible_simpleFunc_tendsto_eLpNorm_sub hp₀ hp₀' hp₁
      hf₁.aestronglyMeasurable hc
  simp only [Pi.sub_def] at hv hw
  let lift : X₀ × X₁ → C.inter := fun z ↦ if h : z ∈ C.inter then ⟨z, h⟩ else 0
  let u (n : ℕ) : SimpleFunc α C.inter := (v n |>.pair (w n)).map lift
  have hu (n : ℕ) (a : α) : (u n a : X₀ × X₁) = (v n a, w n a) := by
    simp [u, lift, C.mem_inter_iff, hvw]
  have hfst (n : ℕ) (a : α) : C.interFst (u n a) = v n a := by
    rw [interFst_apply, hu]
  have hsnd (n : ℕ) (a : α) : C.interSnd (u n a) = w n a := by
    rw [interSnd_apply, hu]
  refine ⟨u, fun n ↦ ?_, ?_, ?_, fun θ hθ ↦ ?_⟩
  · have heq : support (u n) = support (v n) := by
      ext a
      simp only [mem_support, ← hfst]
      rw [← map_zero C.interFst]
      exact not_congr C.interFst_injective.eq_iff.symm
    rw [heq]
    exact (hs n).1
  · simpa only [hfst] using hv
  · simpa only [hsnd] using hw
  · simp only [hfst, hsnd]
    have hlim := ((ENNReal.continuous_rpow_const (y := 1 - θ)).tendsto 0).comp hv
    rw [ENNReal.zero_rpow_of_pos (sub_pos.2 hθ.2)] at hlim
    have hbound : Tendsto (fun n : ℕ ↦
        (eLpNorm f₁ p₁ μ + (n : ℝ≥0∞)⁻¹) ^ θ) atTop
        (𝓝 (eLpNorm f₁ p₁ μ ^ θ)) := by
      apply (ENNReal.continuous_rpow_const.tendsto _).comp
      simpa using tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero
    have hprod := ENNReal.Tendsto.mul hlim
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hθ.1.le hf₁.eLpNorm_ne_top)) hbound
      (Or.inr ENNReal.zero_ne_top)
    simp only [zero_mul] at hprod
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
      (fun _ ↦ zero_le) fun n ↦ mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hw n) hθ.1.le)

end TauCeti.CompatibleCouple
