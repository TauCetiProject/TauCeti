/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Function.DecreasingRearrangement.DisjointTransport

/-!
# Common majorants for transported disjoint functions

When decreasing rearrangement domination transfers the norm bound between two function norms,
a disjoint family dominated before transport admits a nonnegative common majorant after transport.
The new majorant has norm bounded by the original one. This is the second condition in
Lotz's theorem as used in the proof for Marcinkiewicz spaces.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Lemma 3.23 and Theorem 5.5.
* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.cond2` (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Space/Theorem55.lean#L201-L283>
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti.FunctionNorm

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
  {μ : Measure α} {ν : Measure β}

/-- Suppose decreasing rearrangement domination transfers a norm bound from `ρ` to `σ`.
For a countable a.e. disjoint family `f i` dominated in modulus by `g ∈ ρ.space` and
measure-preserving maps `T i`, there is a nonnegative `v ∈ σ.space` which dominates each
`‖f i ∘ T i‖` almost everywhere and satisfies `σ.eNormOf v ≤ ρ.eNormOf g`. -/
theorem exists_transported_majorant
    (ρ : FunctionNorm μ) (σ : FunctionNorm ν)
    (hσρ : ∀ (f : β →ₘ[ν] ℝ≥0∞) (g : α →ₘ[μ] ℝ≥0∞),
      (∀ t, ν.decreasingRearrangement f t ≤ μ.decreasingRearrangement g t) → σ f ≤ ρ g)
    (g : ρ.space) (f : ι → α →ₘ[μ] ℝ) {T : ι → β → α}
    (hT : ∀ i, MeasurePreserving (T i) ν μ)
    (hdis : Pairwise fun i j ↦ ∀ᵐ x ∂μ, f i x = 0 ∨ f j x = 0)
    (hfg : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ₑ ≤ ‖g.val x‖ₑ) :
    ∃ v : σ.space, (∀ᵐ x ∂ν, 0 ≤ v.val x) ∧ σ.eNormOf v.val ≤ ρ.eNormOf g.val ∧
      ∀ i, ∀ᵐ x ∂ν, ‖f i (T i x)‖ ≤ v.val x := by
  let V (x : β) := ⨆ i, ‖f i (T i x)‖ₑ
  have hf (i : ι) : AEMeasurable (fun x ↦ ‖f i x‖ₑ) μ :=
    (f i).aestronglyMeasurable.eNorm
  have hV : AEMeasurable V ν :=
    AEMeasurable.iSup fun i ↦ (hf i).comp_quasiMeasurePreserving (hT i).quasiMeasurePreserving
  have hd : Pairwise fun i j ↦ ∀ᵐ x ∂μ, ‖f i x‖ₑ = 0 ∨ ‖f j x‖ₑ = 0 := by
    intro i j hij
    filter_upwards [hdis hij] with x hx
    simpa only [eNorm_eq_zero] using hx
  let F : β →ₘ[ν] ℝ≥0∞ := AEEqFun.mk V hV.aestronglyMeasurable
  let G := g.val.comp (‖·‖ₑ) continuous_eNorm
  have hF : ⇑F =ᵐ[ν] V := AEEqFun.coeFn_mk _ _
  have hG : ⇑G =ᵐ[μ] fun x ↦ ‖g.val x‖ₑ := AEEqFun.coeFn_comp _ continuous_eNorm _
  have hbound : σ F ≤ ρ G := hσρ F G fun t ↦ by
    rw [ν.decreasingRearrangement_congr_ae hF, μ.decreasingRearrangement_congr_ae hG]
    exact Measure.decreasingRearrangement_iSup_comp_le_of_ae_disjoint hT hf hd hfg t
  have he : ρ G = ρ.eNormOf g.val := (eNormOf_def _).symm
  have hFfin : σ F < ∞ := hbound.trans_lt (by rw [he]; exact mem_space_iff.1 g.property)
  obtain ⟨v, hv, hmod, hnorm⟩ := exists_mem_space_of_map_lt_top hFfin
  have hnorm' : σ.eNormOf v.val ≤ ρ.eNormOf g.val := by
    rw [hnorm, ← he]
    exact hbound
  refine ⟨v, hv, hnorm', fun i ↦ ?_⟩
  filter_upwards [hmod.trans hF, hv] with x hx hx₀
  apply (ENNReal.ofReal_le_ofReal_iff hx₀).1
  rw [ofReal_norm, ← Real.eNorm_of_nonneg hx₀, hx]
  exact le_iSup (fun i ↦ ‖f i (T i x)‖ₑ) i

end TauCeti.FunctionNorm
