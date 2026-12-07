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

For function norms given by the same weighted integrated rearrangement formula, a disjoint
family dominated before transport admits a nonnegative common majorant after transport.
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

/-- The transported majorant stays in any function space carrying the same weighted
rearrangement formula. -/
theorem exists_transported_majorant
    (ρ : FunctionNorm μ) (σ : FunctionNorm ν) (w : ℝ → ℝ≥0∞)
    (hw : ∃ t > 0, w t ≠ 0)
    (hρ : ∀ f : α →ₘ[μ] ℝ, ρ.eNormOf f = ⨆ t > 0, w t *
      ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s)
    (hσ : ∀ f : β →ₘ[ν] ℝ, σ.eNormOf f = ⨆ t > 0, w t *
      ∫⁻ s in Ioc 0 t, ν.decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s)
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
  have hr t := Measure.decreasingRearrangement_iSup_comp_le_of_ae_disjoint hT hf hd hfg t
  have hprefix (t : ℝ) : (∫⁻ s in Ioc 0 t, ν.decreasingRearrangement V s) ≤
      ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ ‖g.val x‖ₑ) s := lintegral_mono hr
  obtain ⟨t, ht, hwt⟩ := hw
  have hgfin := mem_space_iff.1 g.property
  have hterm : w t * (∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ ‖g.val x‖ₑ) s) <
      ∞ := by
    exact (le_iSup₂_of_le t ht le_rfl).trans_lt ((hρ g.val) ▸ hgfin)
  have hfinite : ∀ᵐ x ∂ν, V x < ∞ := by
    apply ν.ae_lt_top_of_lintegral_decreasingRearrangement_lt_top ht
    refine (hprefix t).trans_lt (lt_top_iff_ne_top.2 fun he ↦ hterm.ne ?_)
    exact ENNReal.mul_eq_top.2 (Or.inl ⟨hwt, he⟩)
  let v : β →ₘ[ν] ℝ := AEEqFun.mk (fun x ↦ (V x).toReal)
    hV.ennreal_toReal.aestronglyMeasurable
  have hv : ⇑v =ᵐ[ν] fun x ↦ (V x).toReal := AEEqFun.coeFn_mk _ _
  have hmod : (fun x ↦ ‖v x‖ₑ) =ᵐ[ν] V := by
    filter_upwards [hv, hfinite] with x hx hfin
    simp only [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin.ne]
  have hnorm : σ.eNormOf v ≤ ρ.eNormOf g.val := by
    rw [hσ, hρ]
    simp_rw [ν.decreasingRearrangement_congr_ae hmod]
    exact iSup₂_mono fun t _ ↦ mul_le_mul_right (hprefix t) _
  refine ⟨⟨v, mem_space_iff.2 (hnorm.trans_lt hgfin)⟩, ?_, hnorm, fun i ↦ ?_⟩
  · exact hv.mono fun _ hx ↦ hx ▸ ENNReal.toReal_nonneg
  · filter_upwards [hv, hfinite] with x hx hfin
    rw [hx, ← ENNReal.ofReal_le_iff_le_toReal hfin.ne, ofReal_norm]
    exact le_iSup (fun i ↦ ‖f i (T i x)‖ₑ) i

end TauCeti.FunctionNorm
