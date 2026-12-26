/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Orthogonality in `L²` from a measure-preserving symmetry

If a map `T` preserves the measure `μ`, a function of `L²(μ)` that is invariant under `T` is
orthogonal to every function of `L²(μ)` that changes sign under `T`
(`MeasureTheory.L2.inner_eq_zero_of_measurePreserving`). For the reflection `T x = -x` of a
symmetric measure this is the orthogonality of even and odd functions. The inner product of the
indicator of `A` with the composition of the indicator of `B` with `T` is the correlation
`μ(A ∩ T⁻¹ B)` (`MeasureTheory.L2.inner_indicatorConstLp_compMeasurePreserving`).

This generalizes the orthogonality argument adapted from B. Braams, `lean-CKSD`,
`CKSD/Asymptotics/Semiparametric.lean` (`efficientScore_locationScore_eq`).
-/

public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory.L2

variable {X E 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- If `T` preserves `μ`, then `f ∈ L²(μ)` with `f ∘ T = f` is orthogonal to `g ∈ L²(μ)` with
`g ∘ T = -g`. -/
theorem inner_eq_zero_of_measurePreserving {T : X → X} (hT : MeasurePreserving T μ μ)
    {f g : Lp E 2 μ} (hf : f ∘ T =ᵐ[μ] f) (hg : g ∘ T =ᵐ[μ] -g) : ⟪f, g⟫_𝕜 = 0 := by
  have hm : AEStronglyMeasurable (fun x ↦ ⟪f x, g x⟫_𝕜) (μ.map T) := by
    rw [hT.map_eq]
    exact (Lp.aestronglyMeasurable f).inner (Lp.aestronglyMeasurable g)
  have h : ∫ x, ⟪f x, g x⟫_𝕜 ∂μ = -∫ x, ⟪f x, g x⟫_𝕜 ∂μ := by
    refine ((congrArg (fun ν ↦ ∫ x, ⟪f x, g x⟫_𝕜 ∂ν) hT.map_eq).symm.trans
      (integral_map hT.aemeasurable hm)).trans ?_
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hf, hg] with x hfx hgx
    rw [← inner_neg_right, ← Pi.neg_apply, ← hgx, ← hfx, Function.comp_apply, Function.comp_apply]
  rw [inner_def]
  exact self_eq_neg.1 h

/-- The inner product of the indicator of `A` with the composition of the indicator of `B` with a
measure-preserving map `T` is the measure of `A ∩ T⁻¹ B`. -/
theorem inner_indicatorConstLp_compMeasurePreserving {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {T : X → Y} (hT : MeasurePreserving T μ ν) {A : Set X} {B : Set Y}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hμA : μ A ≠ ∞) (hνB : ν B ≠ ∞) :
    ⟪indicatorConstLp 2 hA.nullMeasurableSet hμA (1 : 𝕜),
        Lp.compMeasurePreserving T hT (indicatorConstLp 2 hB.nullMeasurableSet hνB 1)⟫_𝕜 =
      (μ.real (A ∩ T ⁻¹' B) : 𝕜) := by
  rw [Lp.indicatorConstLp_compMeasurePreserving, L2.inner_indicatorConstLp_indicatorConstLp
    (hμt := by rwa [hT.measure_preimage hB.nullMeasurableSet])]
  simp [measureReal_def, RCLike.real_smul_eq_coe_mul]

end MeasureTheory.L2
