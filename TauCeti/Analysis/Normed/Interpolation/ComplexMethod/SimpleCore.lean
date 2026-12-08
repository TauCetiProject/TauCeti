/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Density
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.SimpleFunc

/-!
# A simple core for complex interpolation of Bochner spaces

Finite-measure simple functions with values in the fibre intersection are dense in the complex
interpolation space of a couple of Bochner spaces with a finite first exponent, for `0 ≤ θ < 1`.
The second exponent may be infinite. The result also allows a complete subspace of that endpoint,
provided it contains the classes of the `X₁`-valued second projections of finite-measure simple
functions in the fibre intersection, so the support-restricted infinity endpoint is included.

The theorem is independent of the ambient realization of the Bochner couple: its embeddings
need only identify functions exactly when their fibre embeddings agree almost everywhere.
It uses `TauCeti.CompatibleCouple.exists_simpleFunc_inter_tendsto_norm_interFst_sub`, followed by
the geometric-mean bound `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_ofInter_le_rpow_mul_rpow`
and density of the endpoint intersection,
`TauCeti.CompatibleCouple.ComplexMethodSpace.denseRange_ofInter`. Thus convergence in the first
endpoint and boundedness in the second suffice, without asserting density of simple functions in
the second endpoint.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, §2.2.
-/

public noncomputable section

open MeasureTheory Filter Function Set Topology
open scoped ENNReal

namespace TauCeti.CompatibleCouple.ComplexMethodSpace

variable {S X₀ X₁ V W : Type*} [MeasurableSpace S]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  {μ : Measure S} {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [CompleteSpace (Lp X₀ p₀ μ)]
  (C : CompatibleCouple ℂ X₀ X₁ V) (P : Submodule ℂ (Lp X₁ p₁ μ)) [CompleteSpace P]
  (D : CompatibleCouple ℂ (Lp X₀ p₀ μ) P W) {θ : ℝ}

/-- Finite-measure simple functions in the fibre intersection form a dense core for complex
interpolation of Bochner spaces with finite first exponent. The upper endpoint can be any
complete subspace `P` of `Lp X₁ p₁ μ` containing the classes of the `X₁`-valued second
projections of these simple functions, including the support-restricted `L∞` space. The
hypothesis on the embeddings says that they identify a pair exactly when its fibre embeddings
agree almost everywhere; it does not depend on the chosen common ambient space. -/
theorem dense_simpleFunc_inter (hθ : θ ∈ Ico 0 1) (hp₀ : p₀ ≠ ∞)
    (hP : ∀ w : SimpleFunc S C.inter, μ (support w) < ∞ →
      ∃ g : P, (g.val : S → X₁) =ᵐ[μ] w.map C.interSnd)
    (hD : ∀ (f : Lp X₀ p₀ μ) (g : P), D.embed₀ f = D.embed₁ g ↔
      ∀ᵐ s ∂μ, C.embed₀ (f s) = C.embed₁ (g.val s)) :
    Dense {z : D.ComplexMethodSpace θ | ∃ (u : D.inter) (w : SimpleFunc S C.inter),
      μ (support w) < ∞ ∧
      (D.interFst u : S → X₀) =ᵐ[μ] (fun s ↦ C.interFst (w s)) ∧
      ((D.interSnd u).val : S → X₁) =ᵐ[μ] (fun s ↦ C.interSnd (w s)) ∧
      ofInter θ u = z} := by
  apply Dense.of_closure
  refine (denseRange_ofInter (C := D) θ).mono ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨w, v, hw, h₀, h₁, hlim, hb⟩ :=
    C.exists_simpleFunc_inter_tendsto_norm_interFst_sub P D hp₀ hP hD u
  have hpow : Tendsto (fun n ↦ ‖D.interFst (v n - u)‖ ^ (1 - θ) *
      (‖D.interSnd u‖ + 1) ^ θ) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hlim.rpow_const_nhds_zero (sub_pos.2 hθ.2)).mul_const _
  have hconv : Tendsto (fun n ↦ ofInter θ (v n)) atTop (𝓝 (ofInter θ u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow
    filter_upwards [hb] with n hn
    rw [← map_sub]
    exact (norm_ofInter_le_rpow_mul_rpow ⟨hθ.1, hθ.2.le⟩ _).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hn hθ.1)
        (by positivity))
  exact mem_closure_of_tendsto hconv (Eventually.of_forall fun n ↦
    ⟨v n, w n, hw n, h₀ n, h₁ n, rfl⟩)

end TauCeti.CompatibleCouple.ComplexMethodSpace
