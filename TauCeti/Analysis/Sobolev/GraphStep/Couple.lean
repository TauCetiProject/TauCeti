/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.KFunctional
public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction

/-!
# The couple of `Lᵖ` and the Sobolev graph

`TauCeti.CompatibleCouple.lpSobolevGraph` realizes `(Lᵖ, W^{r,p})` on any open set `Ω` by
embedding the iterated weak-derivative graph into `Lᵖ` by its value. This works for Banach-valued
functions, in particular complex-valued functions regarded as taking values in a real Banach
space. The graph norm includes the norm of the value, so the sum space has the original `Lᵖ`
norm and the `K`-functional is an infimum over Sobolev approximants alone.

This is the arbitrary-order counterpart of the first-order construction
`TauCeti.CompatibleCouple.lpWeakDerivStep` in
`TauCeti.Analysis.Sobolev.GraphStep.RealInterpolation`.
-/

public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ}

variable (F μ Ω p r) in
/-- The compatible couple `(Lᵖ(Ω; F), W^{r,p}(Ω; F))` with ambient space `Lᵖ(Ω; F)`. -/
def lpSobolevGraph : CompatibleCouple ℝ (Lp F p (μ.restrict Ω)) (sobolevGraph μ Ω p F r).Carrier
    (Lp F p (μ.restrict Ω)) where
  embed₀ := ContinuousLinearMap.id ℝ _
  embed₁ := (sobolevGraph μ Ω p F r).value
  embed₀_injective := Function.injective_id
  embed₁_injective := sobolevGraph_value_injective r

@[simp]
theorem lpSobolevGraph_embed₀ (r : ℕ) (f : Lp F p (μ.restrict Ω)) :
    (lpSobolevGraph F μ Ω p r).embed₀ f = f :=
  (rfl)

/-- The second embedding is the value map of the Sobolev graph. -/
theorem lpSobolevGraph_embed₁ (u : (sobolevGraph μ Ω p F r).Carrier) :
    (lpSobolevGraph F μ Ω p r).embed₁ u = (sobolevGraph μ Ω p F r).value u :=
  (rfl)

/-- The Sobolev graph embeds contractively into `Lᵖ`. -/
theorem norm_lpSobolevGraph_embed₁_le (u : (sobolevGraph μ Ω p F r).Carrier) :
    ‖(lpSobolevGraph F μ Ω p r).embed₁ u‖ ≤ ‖u‖ := by
  rw [lpSobolevGraph_embed₁, ← sobolevGraphIteratedLineDerivL_zero (Nat.zero_le r) (fun _ ↦ 0) u]
  simpa using norm_sobolevGraphIteratedLineDerivL_apply_le (Nat.zero_le r) (fun _ ↦ 0) u

/-- A Sobolev element and its `Lᵖ` value have the same image in the sum space. -/
theorem fstToSum_embed₁_lpSobolevGraph (u : (sobolevGraph μ Ω p F r).Carrier) :
    (lpSobolevGraph F μ Ω p r).fstToSum ((lpSobolevGraph F μ Ω p r).embed₁ u) =
      (lpSobolevGraph F μ Ω p r).sndToSum u :=
  fstToSum_eq_sndToSum (ι := (lpSobolevGraph F μ Ω p r).embed₁)
    (fun _ ↦ lpSobolevGraph_embed₀ r _) u

/-- Every element of `Lᵖ + W^{r,p}` comes from its image in `Lᵖ`. -/
theorem fstToSum_sumSpaceEmbed_lpSobolevGraph (v : (lpSobolevGraph F μ Ω p r).SumSpace) :
    (lpSobolevGraph F μ Ω p r).fstToSum ((lpSobolevGraph F μ Ω p r).sumSpaceEmbed v) = v :=
  (lpSobolevGraph F μ Ω p r).sumSpace_ext (sumSpaceEmbed_fstToSum _ _)

/-- The norm on `Lᵖ + W^{r,p}` agrees with the `Lᵖ` norm. -/
@[simp]
theorem norm_lpSobolevGraph_fstToSum (r : ℕ) (f : Lp F p (μ.restrict Ω)) :
    ‖(lpSobolevGraph F μ Ω p r).fstToSum f‖ = ‖f‖ :=
  norm_fstToSum_of_norm_le (ι := (lpSobolevGraph F μ Ω p r).embed₁)
    (fun _ ↦ lpSobolevGraph_embed₀ r _) norm_lpSobolevGraph_embed₁_le f

/-- The `K`-functional of `(Lᵖ, W^{r,p})` is the infimum of the approximation error plus the
weighted graph norm of the approximant. -/
theorem kFunctional_lpSobolevGraph_fstToSum (r : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (f : Lp F p (μ.restrict Ω)) :
    (lpSobolevGraph F μ Ω p r).kFunctional s ((lpSobolevGraph F μ Ω p r).fstToSum f) =
      ⨅ u : (sobolevGraph μ Ω p F r).Carrier, ‖f - (lpSobolevGraph F μ Ω p r).embed₁ u‖ + s * ‖u‖ :=
  kFunctional_fstToSum_eq_iInf (ι := (lpSobolevGraph F μ Ω p r).embed₁)
    (fun _ ↦ lpSobolevGraph_embed₀ r _) hs f

end TauCeti.CompatibleCouple
