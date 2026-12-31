/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Multiplying an `Lᵖ` function by an essentially bounded factor

Let `β` be an a.e.-strongly measurable scalar function with `‖β‖ ≤ B` almost everywhere and let
`h ∈ Lᵖ(μ)`. Then `x ↦ β x • h x` is the representative of an element of `Lᵖ(μ)` whose norm is at
most `B` times the `Lᵖ` seminorm of `h`
(`MeasureTheory.MemLp.exists_Lp_ae_eq_smul_and_norm_le`). The factor is a function, not a class
in `L∞`, so this is the form used to bound products of `Lᵖ` functions with bounded coefficients
known pointwise.

The same pointwise bound localizes: if a family of continuous linear maps `T x` is bounded by `C`
on a set `s`, and `f` and `g` agree off `s`, then the `Lᵖ(μ)` seminorm of
`x ↦ T x (f x) - T x (g x)` is at most `C` times the `Lᵖ(μ|_s)` seminorm of `f - g`
(`MeasureTheory.eLpNorm_apply_sub_apply_le_mul_eLpNorm_restrict`). Taking `s` compact and `T`
continuous, this controls multiplication by a continuous, possibly unbounded, operator family on
functions that differ only on `s`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.MemLp

variable {α 𝕜 E : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- A function essentially bounded by `B`, times a function `h ∈ Lᵖ`, is the representative of an
element of `Lᵖ` of norm at most `B` times the `Lᵖ` seminorm of `h`. -/
theorem exists_Lp_ae_eq_smul_and_norm_le {β : α → 𝕜} {h : α → E} {B : ℝ}
    (hβ : AEStronglyMeasurable β μ) (hB : ∀ᵐ x ∂μ, ‖β x‖ ≤ B) (hh : MemLp h p μ) :
    ∃ P : Lp E p μ, ⇑P =ᵐ[μ] (fun x => β x • h x) ∧ ‖P‖ ≤ B * (eLpNorm h p μ).toReal := by
  have hle : ∀ᵐ x ∂μ, ‖β x • h x‖ ≤ B * ‖h x‖ := by
    filter_upwards [hB] with x hx
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hm : MemLp (fun x => β x • h x) p μ := hh.of_le_mul (hβ.smul hh.aestronglyMeasurable) hle
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  rw [← Lp.norm_toLp h hh]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hm.coeFn_toLp, hh.coeFn_toLp, hle] with x h₁ h₂ h₃
  rwa [h₁, h₂]

end MeasureTheory.MemLp

namespace MeasureTheory

variable {α 𝕜 E F : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

/-- A family of continuous linear maps `T x` bounded by `C` on `s` acts boundedly on functions that
agree off `s`: the `Lᵖ(μ)` seminorm of `x ↦ T x (f x) - T x (g x)` is at most `C` times the
`Lᵖ(μ|_s)` seminorm of `f - g`. -/
theorem eLpNorm_apply_sub_apply_le_mul_eLpNorm_restrict {T : α → E →L[𝕜] F} {f g : α → E}
    {s : Set α} {C : ℝ} (hT : AEStronglyMeasurable T μ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfg : ∀ x ∉ s, f x = g x) (hC : ∀ x ∈ s, ‖T x‖ ≤ C) :
    eLpNorm (fun x ↦ T x (f x) - T x (g x)) p μ ≤
      ENNReal.ofReal C * eLpNorm (f - g) p (μ.restrict s) := by
  have hm : AEStronglyMeasurable (fun x ↦ T x (f x) - T x (g x)) μ := by
    simpa using (ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)).aestronglyMeasurable_comp₂ hT (hf.sub hg)
  rw [← eLpNorm_restrict_eq_of_support_subset hm fun x hx ↦ by_contra fun h ↦ hx (by
    simp [hfg x h])]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.restrict (ae_of_all _ fun x ↦ ?_) p
  rw [← map_sub, Pi.sub_apply]
  by_cases hx : x ∈ s
  · exact ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
  · simp [hfg x hx]

end MeasureTheory
