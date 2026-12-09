/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt

/-!
# Convolution with an even kernel is self-adjoint on `L²`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and let `k` be
a real kernel that is even, `k(-x) = k(x)`. By `TauCeti.adjoint_convolutionLp`, convolution with
`k` on `L²` is self-adjoint: `⟪k ⋆ f, g⟫ = ⟪f, k ⋆ g⟫` (`TauCeti.inner_convolutionLp_left`). For
`L²` fields of operators between real inner product spaces, with finite-dimensional source, it is
also self-adjoint for the integrated Hilbert–Schmidt pairing
(`TauCeti.integral_hilbertSchmidtInner_convolutionLp`), since that pairing is the sum of the `L²`
pairings of the columns.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {k : E → ℝ}

/-- **Convolution with an even kernel is self-adjoint on `L²`**:
`⟪k ⋆ f, g⟫ = ⟪f, k ⋆ g⟫` when `k(-x) = k(x)`. -/
theorem inner_convolutionLp_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hke : ∀ x, k (-x) = k x) (f g : Lp H 2 μ) :
    ⟪convolutionLp ENNReal.ofNat_ne_top k μ f, g⟫_ℝ =
      ⟪f, convolutionLp ENNReal.ofNat_ne_top k μ g⟫_ℝ := by
  have hk : (fun y ↦ k (-y)) = k := funext hke
  have h := adjoint_convolutionLp (H := H) (μ := μ) k
  rw [hk] at h
  calc _ = ⟪f, adjoint (convolutionLp (F := H) (p := 2) ENNReal.ofNat_ne_top k μ) g⟫_ℝ :=
        (adjoint_inner_right _ f g).symm
    _ = _ := by rw [h]

/-- **Convolution with an even kernel is self-adjoint for the Hilbert–Schmidt pairing** of `L²`
operator fields: `∫ ⟪k ⋆ G₁, G₂⟫_HS = ∫ ⟪G₁, k ⋆ G₂⟫_HS`. -/
theorem integral_hilbertSchmidtInner_convolutionLp {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] (hke : ∀ x, k (-x) = k x)
    (G₁ G₂ : Lp (V →L[ℝ] W) 2 μ) :
    ∫ x, (convolutionLp ENNReal.ofNat_ne_top k μ G₁ x).hilbertSchmidtInner (G₂ x) ∂μ =
      ∫ x, (G₁ x).hilbertSchmidtInner (convolutionLp ENNReal.ofNat_ne_top k μ G₂ x) ∂μ := by
  set b := stdOrthonormalBasis ℝ V
  rw [Lp.integral_hilbertSchmidtInner_eq_sum_inner _ _ b,
    Lp.integral_hilbertSchmidtInner_eq_sum_inner _ _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [compLpL_convolutionLp, compLpL_convolutionLp]
  exact inner_convolutionLp_left hke _ _

end TauCeti
