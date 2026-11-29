/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Counterexamples for Bochner strong measurability

The map `x ↦ lp.single 2 x 1` into the non-separable Hilbert space `lp (fun _ : ℝ => ℝ) 2`
composes with every continuous linear functional to an almost-everywhere zero function
(`ContinuousLinearMap.comp_lpSingle_ae_eq_zero`), yet fails Bochner strong measurability on every
subset of `ℝ` of positive Lebesgue measure (`TauCeti.not_aestronglyMeasurable_restrict_lpSingle`).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- Composing `x ↦ lp.single 2 x 1` with any continuous linear functional on
`lp (fun _ : ℝ => ℝ) 2` vanishes outside a countable set, hence equals `0` almost everywhere on
`ℝ`. -/
theorem _root_.ContinuousLinearMap.comp_lpSingle_ae_eq_zero
    (ℓ : lp (fun _ : ℝ => ℝ) 2 →L[ℝ] ℝ) :
    (ℓ ∘ fun x : ℝ => lp.single (E := fun _ : ℝ => ℝ) 2 x (1 : ℝ)) =ᵐ[volume] 0 := by
  set y : lp (fun _ : ℝ => ℝ) 2 :=
    (InnerProductSpace.toDual ℝ (lp (fun _ : ℝ => ℝ) 2)).symm ℓ
  have happly :
      ∀ x : ℝ, ℓ (lp.single (E := fun _ : ℝ => ℝ) 2 x (1 : ℝ)) = y x := fun x => by
    have h := InnerProductSpace.toDual_symm_apply
      (x := lp.single (E := fun _ : ℝ => ℝ) 2 x (1 : ℝ)) (y := ℓ)
    simpa [lp.inner_single_right, RCLike.inner_apply, -InnerProductSpace.toDual_symm_apply]
      using h.symm
  have hcount : ({x : ℝ | y x ≠ 0}).Countable :=
    lp.countable_dsupport (by norm_num : (2 : ℝ≥0∞) ≠ ∞) y
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hcount.measure_zero volume)] with x hx
  have hyx : y x = 0 := not_not.1 hx
  simp [Function.comp_apply, happly, hyx]

/-- On any subset of `ℝ` of positive measure, `x ↦ lp.single 2 x 1` in the
non-separable Hilbert space `lp (fun _ : ℝ => ℝ) 2` fails Bochner strong measurability. -/
theorem not_aestronglyMeasurable_restrict_lpSingle {K : Set ℝ} (hKpos : 0 < volume K) :
    ¬ AEStronglyMeasurable
      (fun x : ℝ => lp.single (E := fun _ : ℝ => ℝ) 2 x (1 : ℝ)) (volume.restrict K) := by
  set u : ℝ → lp (fun _ : ℝ => ℝ) 2 := fun x => lp.single 2 x (1 : ℝ)
  refine not_aestronglyMeasurable_restrict_of_pairwise_le_dist hKpos.ne' one_pos
    fun x _ y _ hxy => ?_
  dsimp only
  rw [dist_eq_norm]
  have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u x - u y) x
  have hval : (u x - u y) x = 1 := by
    rw [lp.coeFn_sub, Pi.sub_apply]
    simp [u, Pi.single_eq_same, Pi.single_eq_of_ne hxy]
  rwa [hval, norm_one] at hle

end TauCeti
