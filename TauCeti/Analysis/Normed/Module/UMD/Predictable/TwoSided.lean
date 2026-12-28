/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Predictable.Martingale
public import TauCeti.Probability.Martingale.Transform.OperatorField.Lp.Extension
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Topology.Instances.RealVectorSpace

/-!
# Two-sided predictable scalar transforms on UMD spaces

A UMD cube bound controls predictable scalar contractions on every finite integer-time
window, including a separately specified initial coefficient. For a generating filtration
and `1 < p < ∞`, the transforms extend uniquely to bounded operators on Bochner Lᵖ with
the same bound. The two cutoffs tend independently to minus and plus infinity. The
initial coefficient acts on the backward limit, so the tail contribution is retained.

The finite-window argument uses the time shift of
`CubeBound.eLpNorm_add_sum_Ioc_smul_le`. The extension uses
`TauCeti.exists_Lp_extension_martingaleTransform_of_iSup_eq` with scalar multiplication viewed
as a continuous real-linear operator.

Coefficients may be real or complex, and the measure may be infinite. The finite-window
estimate needs sigma-finiteness only at its initial conditioning level; the extension
uses sigma-finiteness at every level. No separability or reflexivity is assumed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§3.5 and 4.2, especially pp. 300–301.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℤ m}
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- A UMD cube bound controls every predictable scalar contraction on a finite
integer-time window, including a separate initial coefficient measurable at the starting
level. Only coefficients within the window are constrained. No terminal Lᵖ membership
is needed, and only the initial conditioning measure must be sigma-finite. -/
theorem CubeBound.eLpNorm_add_sum_Ioc_smul_predictable_le {a b : ℤ}
    [SigmaFinite (μ.trim (F.le a))] (hC : CubeBound 𝕜 E p C)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f F μ) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (hab : a ≤ b) (z : Ω → 𝕜) (v : ℤ → Ω → 𝕜)
    (hz : AEStronglyMeasurable[F a] z μ) (hzB : eLpNorm z ∞ μ ≤ 1)
    (hv : ∀ j ∈ Ioc a b, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j ∈ Ioc a b, eLpNorm (v j) ∞ μ ≤ 1) :
    eLpNorm (fun ω ↦ z ω • f a ω + ∑ j ∈ Ioc a b, v j ω • (f j ω - f (j - 1) ω)) p μ ≤
      C * eLpNorm (f b) p μ := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  let G := F.comp (Nat.mono_cast.const_add a)
  have hG (j : ℕ) : G j = F (a + j) := Filtration.comp_apply _ _ _
  let : SigmaFiniteFiltration μ G :=
    Filtration.sigmaFiniteFiltration_comp_of_le _
      (fun j ↦ le_add_of_nonneg_right (Int.natCast_nonneg j))
  let w (j : ℕ) := if j = 0 then z else v (a + j)
  have hw (j : ℕ) (hj : j ≤ N) : AEStronglyMeasurable[G (j - 1)] (w j) μ := by
    rw [hG]
    cases j with
    | zero =>
      rw [Nat.zero_sub, Nat.cast_zero, add_zero]
      simpa only [w, ite_true] using hz
    | succ j =>
      rw [Nat.add_sub_cancel]
      have hm := hv (a + (j + 1 : ℕ)) (by simp; omega)
      have hi : a + (j + 1 : ℕ) - 1 = a + j := by omega
      rw [hi] at hm
      simpa only [w, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] using hm
  have hwB (j : ℕ) (hj : j ≤ N) : eLpNorm (w j) ∞ μ ≤ 1 := by
    by_cases hj0 : j = 0
    · simpa [w, hj0] using hzB
    · simpa [w, hj0] using hB (a + j) (by simp; omega)
  have ht := hC.eLpNorm_scalarTransform_predictable_le_of_martingaleOnCover
    (hf.comp (Nat.mono_cast.const_add a)) hp hptop w hw hwB
  have heq : scalarTransform w (fun j : ℕ ↦ f (a + j)) N =
      (fun ω ↦ z ω • f a ω + ∑ j ∈ Ioc a (a + N), v j ω • (f j ω - f (j - 1) ω)) := by
    ext ω
    rw [scalarTransform_apply, sum_Ioc_add_eq_sum_range]
    simp only [w, ite_true, Nat.cast_zero, add_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ite_false]
    congr 1
    apply sum_congr rfl
    intro j _
    simp [Nat.cast_add, ← add_assoc]
  rwa [heq] at ht

/-- Predictable scalar contractions on a generating integer-time filtration have a unique
bounded real-linear extension to Bochner Lᵖ, with norm at most any admissible UMD cube
bound. Its truncations converge in Lᵖ as the two cutoffs tend independently to infinity.
The initial coefficient is tail-measurable and acts on the backward limit. Agreement
with finite tests characterizes the extension, including on infinite measure spaces.
Complex coefficients are allowed on a complex Banach space. -/
theorem CubeBound.exists_Lp_extension_predictable_scalarTransform
    [SigmaFiniteFiltration μ F] [Fact (1 ≤ p)]
    (hC : CubeBound 𝕜 E p C) (hgen : ⨆ j, F j = m) (hp : 1 < p) (hptop : p ≠ ∞)
    (z : Ω → 𝕜) (v : ℤ → Ω → 𝕜)
    (hz : AEStronglyMeasurable[⨅ j, F j] z μ) (hzB : eLpNorm z ∞ μ ≤ 1)
    (hv : ∀ j, AEStronglyMeasurable[F (j - 1)] (v j) μ)
    (hB : ∀ j, eLpNorm (v j) ∞ μ ≤ 1) :
    ∃ T : Lp E p μ →L[ℝ] Lp E p μ,
      (∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g F μ →
        (∀ j ≤ a, g j =ᵐ[μ] g a) → (∀ j, b ≤ j → g j =ᵐ[μ] g b) → ∀ u : Lp E p μ,
        u =ᵐ[μ] g b → T u =ᵐ[μ] fun ω ↦
          z ω • g a ω + ∑ j ∈ Ioc a b, v j ω • (g j ω - g (j - 1) ω)) ∧
      (∀ S : Lp E p μ →L[ℝ] Lp E p μ,
        (∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g F μ →
          (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → ∀ u : Lp E p μ,
          u =ᵐ[μ] g b → S u =ᵐ[μ] fun ω ↦
            z ω • g a ω + ∑ j ∈ Ioc a b, v j ω • (g j ω - g (j - 1) ω)) → S = T) ∧
      ‖T‖ ≤ C ∧
      ∀ (u : Lp E p μ) (f : ℤ → Ω → E), (∀ j, IsRelativeCondExp (F.le j) μ u (f j)) →
        ∀ c : Ω → E, (∀ᵐ ω ∂μ, Tendsto (f · ω) atBot (𝓝 (c ω))) →
        Tendsto (fun t : ℤ × ℤ ↦ eLpNorm (fun ω ↦ z ω • c ω +
          ∑ j ∈ Ioc t.1 t.2, v j ω • (f j ω - f (j - 1) ω) - T u ω) p μ)
          (atBot ×ˢ atTop) (𝓝 0) := by
  have heq (a b : ℤ) (g : ℤ → Ω → E) :
      martingaleTransform (fun ω ↦ ContinuousLinearMap.lsmulReal 𝕜 E (z ω))
        (fun j ω ↦ ContinuousLinearMap.lsmulReal 𝕜 E (v j ω)) a g b =
        fun ω ↦ z ω • g a ω + ∑ j ∈ Ioc a b, v j ω • (g j ω - g (j - 1) ω) := by
    ext ω
    simp only [martingaleTransform_apply, ContinuousLinearMap.lsmulReal_apply]
  have ht := exists_Lp_extension_martingaleTransform_of_iSup_eq (E := E) (Y := E) (μ := μ)
    (K := C)
    (z := fun ω ↦ ContinuousLinearMap.lsmulReal 𝕜 E (z ω))
    (v := fun j ω ↦ ContinuousLinearMap.lsmulReal 𝕜 E (v j ω)) hgen hp hptop
    (fun a b hab g hg _ _ _ ↦ by
      simpa only [heq] using
        hC.eLpNorm_add_sum_Ioc_smul_predictable_le hg hp.le hptop hab z v
          (hz.mono (iInf_le _ a)) hzB (fun j _ ↦ hv j) (fun j _ ↦ hB j))
  simpa only [heq, ContinuousLinearMap.lsmulReal_apply] using ht

end TauCeti.UMD
