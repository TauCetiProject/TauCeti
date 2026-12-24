/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.KFunctional
public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction

/-!
# The couple of `Lᵖ` and the Sobolev graph

`TauCeti.CompatibleCouple.lpSobolevGraph` realizes `(Lᵖ, W^{r,p})` on the whole space by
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
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ}

variable (F μ p r) in
/-- The compatible couple `(Lᵖ(μ; F), W^{r,p}(μ; F))` with ambient space `Lᵖ(μ; F)`. -/
def lpSobolevGraph : CompatibleCouple ℝ (Lp F p μ) (sobolevGraph μ ⊤ p F r).Carrier
    (Lp F p μ) where
  embed₀ := ContinuousLinearMap.id ℝ _
  embed₁ := (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).toLinearIsometry
    |>.toContinuousLinearMap.comp (sobolevGraph μ ⊤ p F r).value
  embed₀_injective := Function.injective_id
  embed₁_injective := (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).injective.comp
    (sobolevGraph_value_injective r)

@[simp]
theorem lpSobolevGraph_embed₀ (r : ℕ) (f : Lp F p μ) :
    (lpSobolevGraph F μ p r).embed₀ f = f :=
  (rfl)

/-- The second embedding transports the value along `μ.restrict ⊤ = μ`. -/
theorem lpSobolevGraph_embed₁ (u : (sobolevGraph μ ⊤ p F r).Carrier) :
    (lpSobolevGraph F μ p r).embed₁ u =
      castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ) ((sobolevGraph μ ⊤ p F r).value u) :=
  (rfl)

@[simp]
theorem coeFn_lpSobolevGraph_embed₁ (u : (sobolevGraph μ ⊤ p F r).Carrier) :
    ⇑((lpSobolevGraph F μ p r).embed₁ u) = (sobolevGraph μ ⊤ p F r).value u := by
  funext x
  rw [lpSobolevGraph_embed₁, coeFn_castLpₗᵢ]

/-- The Sobolev graph embeds contractively into `Lᵖ`. -/
theorem norm_lpSobolevGraph_embed₁_le (u : (sobolevGraph μ ⊤ p F r).Carrier) :
    ‖(lpSobolevGraph F μ p r).embed₁ u‖ ≤ ‖u‖ := by
  rw [lpSobolevGraph_embed₁, LinearIsometryEquiv.norm_map,
    ← sobolevGraphIteratedLineDerivL_zero (Nat.zero_le r) (fun _ ↦ 0) u]
  simpa using norm_sobolevGraphIteratedLineDerivL_apply_le (Nat.zero_le r) (fun _ ↦ 0) u

/-- The norm on `Lᵖ + W^{r,p}` agrees with the `Lᵖ` norm. -/
@[simp]
theorem norm_lpSobolevGraph_fstToSum (r : ℕ) (f : Lp F p μ) :
    ‖(lpSobolevGraph F μ p r).fstToSum f‖ = ‖f‖ :=
  norm_fstToSum_of_norm_le (ι := (lpSobolevGraph F μ p r).embed₁)
    (fun _ ↦ lpSobolevGraph_embed₀ r _) norm_lpSobolevGraph_embed₁_le f

/-- The `K`-functional of `(Lᵖ, W^{r,p})` is the infimum of the approximation error plus the
weighted graph norm of the approximant. -/
theorem kFunctional_lpSobolevGraph_fstToSum (r : ℕ) {s : ℝ} (hs : 0 ≤ s) (f : Lp F p μ) :
    (lpSobolevGraph F μ p r).kFunctional s ((lpSobolevGraph F μ p r).fstToSum f) =
      ⨅ u : (sobolevGraph μ ⊤ p F r).Carrier, ‖f - (lpSobolevGraph F μ p r).embed₁ u‖ + s * ‖u‖ :=
  kFunctional_fstToSum_eq_iInf (ι := (lpSobolevGraph F μ p r).embed₁)
    (fun _ ↦ lpSobolevGraph_embed₀ r _) hs f

end TauCeti.CompatibleCouple
