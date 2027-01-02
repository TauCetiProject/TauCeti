/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# A derivative component of jets shifted by a bounded function

Let `X` be a space of `Lᵖ(μ)` jets `(ξ, ξ_s, ξ_t)` with values in `V × V × V`, such as a Sobolev
space. For a function `b` bounded by `B` and a measurable set `K` of finite measure, the function
`z ↦ 1_K(z) b(z) + ξ_t(z)` lies in `Lᵖ(μ, V)` and depends on `ξ` by a continuous affine map,
which is smooth (`TauCeti.exists_contDiff_ae_eq_indicator_add_snd_snd`). With `b = ∂t w` this is
the derivative `∂t (w + ξ)` of a map at finite Sobolev distance from `w`, cut off to `K`: it is what
the coefficient of a quasilinear first-order operator multiplies, and it enters the part of the
operator that depends on a parameter when the coefficients depend on it only over `K`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α V : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A derivative component of jets shifted by a bounded function.** Let `X` be a space of
`Lᵖ(μ)` jets `(ξ, ξ_s, ξ_t)`, let `K` be a measurable set of finite measure and `b` a bounded
almost everywhere strongly measurable function. Then `ξ ↦ 1_K b + ξ_t` is a smooth map from `X` to
`Lᵖ(μ, V)`. -/
theorem exists_contDiff_ae_eq_indicator_add_snd_snd (X : Submodule ℝ (Lp (V × V × V) p μ))
    {K : Set α} (hK : MeasurableSet K) (hKμ : μ K ≠ ∞) {b : α → V}
    (hb : AEStronglyMeasurable b μ) {B : ℝ} (hbB : ∀ z, ‖b z‖ ≤ B) :
    ∃ β : X → Lp V p μ, ContDiff ℝ (⊤ : ℕ∞) β ∧
      ∀ x, β x =ᵐ[μ] fun z ↦ K.indicator b z + ((x : Lp (V × V × V) p μ) z).2.2 := by
  have hbK := memLp_indicator_of_forall_norm_le hb hK hKμ (fun z _ ↦ hbB z) p
  let L := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let S : X →L[ℝ] Lp V p μ := (L.compLpL p μ).comp X.subtypeL
  refine ⟨fun x ↦ hbK.toLp _ + S x, contDiff_const.add S.contDiff, fun x ↦ ?_⟩
  filter_upwards [Lp.coeFn_add (hbK.toLp _) (S x), hbK.coeFn_toLp,
    L.coeFn_compLpL (p := p) (μ := μ) (x : Lp (V × V × V) p μ)] with z h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, h₃,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_snd']

end TauCeti
