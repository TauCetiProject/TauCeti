/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Path
public import TauCeti.Probability.Martingale.Transform.OperatorField.RestrictScalars
import TauCeti.Probability.Martingale.Transform.Boundedness.Path
import TauCeti.Probability.Martingale.Transform.OperatorField.OrderedLimits
import TauCeti.MeasureTheory.Function.Lp.Complete

/-!
# Realizing the Lᵖ extension by transformed paths

For predictable operator fields a strong finite-test estimate gives two limits.
The Lᵖ extension in `exists_Lp_extension_martingaleTransform_restrictScalars` is
linear and preserves the bound. The almost everywhere limit in
`exists_isTransformPath_of_finiteTest_weak_hardy` gives the entire transformed path.
They have the same terminal value, even if the filtration does not generate
the ambient σ-algebra. This characterizes the operator on every Lᵖ input.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.5.a.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedAddCommGroup Y] {p : ℝ≥0∞}

section Limit

variable [NormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 Y]
  {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y}

/-- If the two-ended truncations converge in Lᵖ, their limit agrees almost everywhere
with the terminal value of any transformed path for the same input. -/
theorem IsTransformPath.ae_eq_of_tendsto_eLpNorm_sub
    {f : ℤ → Ω → E} {g : ℤ → Ω → Y} {t w : Ω → Y}
    (ht : IsTransformPath μ z v f g t) (hp : p ≠ 0)
    (hw : ∀ c : Ω → E, (∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) →
      Tendsto (fun s : ℤ × ℤ ↦ eLpNorm (fun ω ↦ z ω (c ω) +
        ∑ j ∈ Ioc s.1 s.2, v j ω (f j ω - f (j - 1) ω) - w ω) p μ)
        (atBot ×ˢ atTop) (𝓝 0)) :
    t =ᵐ[μ] w := by
  obtain ⟨c, hc⟩ := Filter.skolem.mp (ht.ae_tendsto.mono fun ω ⟨x, hx, _⟩ ↦
    (⟨x, hx⟩ : ∃ x, Tendsto (f · ω) atBot (𝓝 x)))
  have hzero : (fun ω ↦ t ω - w ω) =ᵐ[μ] 0 :=
    ae_eq_zero_of_tendsto_of_eLpNorm_le hp
      (g := fun s : ℤ × ℤ ↦ fun ω ↦ z ω (c ω) +
        ∑ j ∈ Ioc s.1 s.2, v j ω (f j ω - f (j - 1) ω) - w ω)
      ((ht.tendsto_sum_Ioc hc).mono fun ω hω ↦ hω.sub_const (w ω))
      (Frequently.of_forall fun _ ↦ le_rfl) (hw c hc)
  exact hzero.mono fun _ h ↦ sub_eq_zero.mp h

end Limit

variable [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
  [NormedSpace ℝ Y] [NormedSpace 𝕜 Y] [IsScalarTower ℝ 𝕜 Y]
  {ℱ : Filtration ℤ m} {z : Ω → E →L[𝕜] Y} {v : ℤ → Ω → E →L[𝕜] Y}
  [CompleteSpace E] [CompleteSpace Y] [SigmaFiniteFiltration μ ℱ] [Fact (1 ≤ p)]

/-- A predictable transform bounded by `C` on finite tests extends to a bounded
linear operator of norm at most `C`. On every input, the terminal value of the
transformed path is the value of the operator. The truncations with the tail
coefficient on the backward limit converge to it in Lᵖ. -/
theorem exists_Lp_extension_isTransformPath (hp : 1 < p) (hptop : p ≠ ∞)
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {C : ℝ≥0} (hC : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      eLpNorm (martingaleTransform z v a g b) p μ ≤ C * eLpNorm (g b) p μ) :
    ∃ T : Lp E p μ →L[𝕜] Lp Y p μ, ‖T‖ ≤ C ∧
      ∀ (u : Lp E p μ) (f : ℤ → Ω → E), (∀ j, IsRelativeCondExp (ℱ.le j) μ u (f j)) →
        (∃ g, IsTransformPath μ z v f g (T u)) ∧
        ∀ c : Ω → E, (∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) →
          Tendsto (fun s : ℤ × ℤ ↦ eLpNorm (fun ω ↦ z ω (c ω) +
            ∑ j ∈ Ioc s.1 s.2, v j ω (f j ω - f (j - 1) ω) - T u ω) p μ)
            (atBot ×ˢ atTop) (𝓝 0) := by
  obtain ⟨T, -, -, -, hnorm, hlim⟩ :=
    exists_Lp_extension_martingaleTransform_restrictScalars hp hptop hC
  refine ⟨T, hnorm, fun u f hf ↦ ⟨?_, hlim u f hf⟩⟩
  obtain ⟨g, t, ht⟩ := exists_isTransformPath_of_finiteTest_weak_hardy
    (z := fun ω ↦ (z ω).restrictScalars ℝ) (v := fun j ω ↦ (v j ω).restrictScalars ℝ)
    (by simpa only [ContinuousLinearMap.coe_restrictScalars'] using hz)
    (by simpa only [ContinuousLinearMap.coe_restrictScalars'] using hv)
    hp.le hptop (K := C) (by
      intro a b hab w hw ha hb hwb
      rw [martingaleTransform_restrictScalars]
      exact eLorentzNorm_top_le_eLpNorm.trans ((hC hab hw ha hb hwb).trans
        (mul_le_mul_right (eLpNorm_le_eLpNorm_runningMax le_rfl hwb.aestronglyMeasurable) _)))
    hp.le hptop (Lp.memLp u) hf
  have ht' : IsTransformPath μ z v f g t :=
    ⟨ht.aestronglyMeasurable_path, ht.aestronglyMeasurable_terminal, by
      simpa only [ContinuousLinearMap.coe_restrictScalars'] using ht.ae_tendsto⟩
  exact ⟨g, ht'.congr (fun _ ↦ .rfl) (fun _ ↦ .rfl)
    (ht'.ae_eq_of_tendsto_eLpNorm_sub (zero_lt_one.trans hp).ne' (hlim u f hf))⟩

end TauCeti
