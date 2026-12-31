/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Sums of families converging to zero in `Lᵖ`

* `MeasureTheory.tendsto_eLpNorm_add_zero`: if `f i → 0` and `g i → 0` in `Lᵖ(μ)`, then
  `f i + g i → 0` in `Lᵖ(μ)`, for every exponent `p`, also below `1`.
* `MeasureTheory.tendsto_eLpNorm_smul_add_smulRight_zero`: if `a i → 0` and `b i → 0` in `Lᵖ(s)` for
  a compact set `s`, then `r • a i + r' ⊗ b i → 0` in `Lᵖ(s)`, for `r` and `r'` continuous on `s`.
  With `r' = Dr` this is the limit of the product rule for `r • w i`.

No measurability is assumed: the seminorm of a function that is not a.e. strongly measurable is `∞`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- In `Lᵖ`, sums of families converging to zero converge to zero, for every exponent `p`. -/
theorem tendsto_eLpNorm_add_zero {α G ι : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {μ : Measure α} {p : ℝ≥0∞} {l : Filter ι} {f g : ι → α → G}
    (hf : Tendsto (fun i ↦ eLpNorm (f i) p μ) l (𝓝 0))
    (hg : Tendsto (fun i ↦ eLpNorm (g i) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (f i + g i) p μ) l (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.LpAddConst p) (hf.add hg)
    (.inr (ENNReal.LpAddConst_lt_top p).ne)
  rw [add_zero, mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun i ↦ eLpNorm_add_le' p

variable {X E F ι : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : Measure X} {p : ℝ≥0∞} {s : Set X} {l : Filter ι}

/-- **The product rule in the limit.** If `a i → 0` and `b i → 0` in `Lᵖ(s)` for a compact set `s`,
and `r`, `r'` are continuous on `s`, then `r • a i + r' ⊗ b i → 0` in `Lᵖ(s)`. -/
theorem tendsto_eLpNorm_smul_add_smulRight_zero [SecondCountableTopologyEither X (E →L[ℝ] ℝ)]
    (hs : IsCompact s) {r : X → ℝ} {r' : X → E →L[ℝ] ℝ} (hr : ContinuousOn r s)
    (hr' : ContinuousOn r' s) {a : ι → X → E →L[ℝ] F} {b : ι → X → F}
    (ha : Tendsto (fun i ↦ eLpNorm (a i) p (μ.restrict s)) l (𝓝 0))
    (hb : Tendsto (fun i ↦ eLpNorm (b i) p (μ.restrict s)) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ r x • a i x + (r' x).smulRight (b i x)) p (μ.restrict s))
      l (𝓝 0) := by
  have hsm : MeasurableSet s := hs.isClosed.measurableSet
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hr
  obtain ⟨C', hC'⟩ := hs.exists_bound_of_continuousOn hr'
  have hra := ENNReal.Tendsto.const_mul ha (.inr (ENNReal.ofReal_ne_top (r := C)))
  have hrb := ENNReal.Tendsto.const_mul hb (.inr (ENNReal.ofReal_ne_top (r := C')))
  rw [mul_zero] at hra hrb
  refine tendsto_eLpNorm_add_zero (f := fun i x ↦ r x • a i x)
    (g := fun i x ↦ (r' x).smulRight (b i x))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hra (fun _ ↦ zero_le) fun i ↦
      hr.eLpNorm_smul_restrict_le_of_norm_le hsm hC (a i) p μ)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrb
      (.of_forall fun _ ↦ zero_le) ?_)
  filter_upwards [hb.eventually_ne ENNReal.zero_ne_top] with i hi
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((StrongDual.smulRightL ℝ E F).aestronglyMeasurable_comp₂ (hr'.aestronglyMeasurable hsm)
      (aestronglyMeasurable_of_eLpNorm_ne_top hi)) ?_ p
  filter_upwards [ae_restrict_mem hsm] with x hx
  refine (ContinuousLinearMap.norm_smulRight_apply _ _).trans_le ?_
  gcongr
  exact hC' x hx

end MeasureTheory
