/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Hölder pairings with a family of measure-preserving pullbacks

Let `T : Z → X → Y` be a jointly continuous family of measure-preserving maps from `μ` to `ν`,
parametrized by a topological space `Z`. For conjugate exponents `p` and `q`, with `q` finite, the
pullbacks `g ∘ T z` of a fixed `g ∈ L^q(ν)` depend continuously on `z` in `L^q(μ)`. By Hölder's
inequality, the integral of their pairing with a fixed `f ∈ Lᵖ(μ)` is then continuous in `z`.
Translations and reflections of a topological group give the continuity of convolutions, see
`MeasureTheory.MemLp.continuous_convolution`.

## Main declarations

* `MeasureTheory.MemLp.continuous_integral_comp_of_ne_top`: continuity of
  `z ↦ ∫ x, L (f x) (g (T z x)) ∂μ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {𝕜 X Y Z E E' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [R1Space Y] [TopologicalSpace Z]
  {μ : Measure X} {ν : Measure Y} [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]
  {p q : ℝ≥0∞} [p.HolderConjugate q] {f : X → E} {g : Y → E'}

/-- Hölder's inequality pairs a fixed `f ∈ Lᵖ(μ)` continuously with the functions `g ∘ T z`, for
`g ∈ L^q(ν)` with `q` finite and a continuous family `T` of measure-preserving maps. -/
theorem MemLp.continuous_integral_comp_of_ne_top (L : E →L[𝕜] E' →L[𝕜] F) (hq : q ≠ ∞)
    (hf : MemLp f p μ) (hg : MemLp g q ν) {T : Z → X → Y}
    (hT : Continuous fun z : Z × X ↦ T z.1 z.2) (hTμ : ∀ z, MeasurePreserving (T z) μ ν) :
    Continuous fun z ↦ ∫ x, L (f x) (g (T z x)) ∂μ := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let T' : Z → C(X, Y) := fun z ↦ ⟨T z, hT.comp (.prodMk_right z)⟩
  have hT' : Continuous T' := ContinuousMap.continuous_of_continuous_uncurry T' hT
  have hcomp : Continuous fun z ↦ Lp.compMeasurePreserving (T z) (hTμ z) (hg.toLp g) :=
    continuous_const.compMeasurePreservingLp hT' hTμ hq
  refine (continuous_integral.comp
    ((L.holderL μ p q 1 (hf.toLp f)).continuous.comp hcomp)).congr fun z ↦ integral_congr_ae ?_
  filter_upwards [L.coeFn_holder (r := 1) (hf.toLp f)
    (Lp.compMeasurePreserving (T z) (hTμ z) (hg.toLp g)),
    hf.coeFn_toLp, Lp.coeFn_compMeasurePreserving (hg.toLp g) (hTμ z),
    (hTμ z).quasiMeasurePreserving.ae hg.coeFn_toLp]
    with x hx hfx hTx hgx
  simp only [Function.comp_apply, ContinuousLinearMap.holderL_apply_apply]
  rw [hx, hfx, hTx, Function.comp_apply, hgx]

end MeasureTheory
