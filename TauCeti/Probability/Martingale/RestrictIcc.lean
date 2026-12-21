/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Process.Filtration.RestrictIcc
import TauCeti.MeasureTheory.Function.UniformIntegrable

/-!
# Martingales and processes of class DL on an interval `[⊥, b]`

This file relates martingales and processes of class DL on a time set `ι` with a least element to
processes on `Set.Icc ⊥ b`, for the restricted filtration `ℱ.restrictIcc b`. The restriction of a
martingale is a martingale by `MeasureTheory.Martingale.comp`.

* A martingale on `[⊥, b]`, extended by its value at `b` after `b`, is a martingale
  (`MeasureTheory.Martingale.IccExtend`).
* The restriction to `[⊥, b]` of a process of class DL is of class D
  (`TauCeti.IsClassDL.isClassD_restrictIcc`). This is how statements about processes of class D on
  a time set with a last time are applied to processes of class DL.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/StochasticIntegral/DoobMeyerClassDL.lean` by Rémy Degenne, declarations
`Martingale.comp_minIcc` and `ClassDL.classD_restrictIcc`.
-/

public section

open MeasureTheory Set

/-- A martingale on `[⊥, b]` for the restricted filtration, extended by its value at `b` after `b`,
is a martingale. -/
theorem MeasureTheory.Martingale.IccExtend {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [LinearOrder ι] [OrderBot ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ] {b : ι} {M : Icc ⊥ b → Ω → E}
    (hM : Martingale M (ℱ.restrictIcc b) μ) : Martingale (Set.IccExtend bot_le M) ℱ μ := by
  have hadp (t : ι) : StronglyMeasurable[ℱ t] (Set.IccExtend bot_le M t) :=
    ((Filtration.stronglyMeasurable_comp_iff ..).1 (hM.stronglyAdapted (projIcc ⊥ b bot_le t))).mono
      (ℱ.mono (by simp [coe_projIcc]))
  refine ⟨hadp, fun {s t} hst ↦ ?_⟩
  obtain hsb | hbs := le_total s b
  · have h := hM.condExp_ae_eq (monotone_projIcc (bot_le : ⊥ ≤ b) hst)
    have hs : (projIcc ⊥ b bot_le s : ι) = s := by simp [coe_projIcc, hsb]
    rwa [Filtration.comp_apply, hs] at h
  · have he : Set.IccExtend bot_le M t = Set.IccExtend bot_le M s := by
      rw [IccExtend_of_right_le _ _ hbs, IccExtend_of_right_le _ _ (hbs.trans hst)]
    -- if `M s` were not integrable, its conditional expectation would vanish, forcing `M s = 0`
    have hint : Integrable (M (projIcc ⊥ b bot_le s)) μ := by
      by_contra h
      have h0 := hM.condExp_ae_eq (le_refl (projIcc ⊥ b bot_le s))
      rw [condExp_of_not_integrable h] at h0
      exact h ((integrable_zero _ _ _).congr h0)
    rw [he, condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) hint]

/-- The restriction to `[⊥, b]` of a process of class DL is of class D for the restricted
filtration. -/
theorem TauCeti.IsClassDL.isClassD_restrictIcc {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [LinearOrder ι] [OrderBot ι] [NormedAddCommGroup E] {ℱ : Filtration ι mΩ}
    {X : ι → Ω → E} (hX : IsClassDL X ℱ μ) (b : ι) :
    IsClassD (fun t : Icc ⊥ b ↦ X t) (ℱ.restrictIcc b) μ := by
  have hle (σ : FiniteHorizonStoppingTime (ℱ.restrictIcc b)) (ω : Ω) : σ.val ω ≠ ⊤ := by
    obtain ⟨T, hT⟩ := σ.property.2
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hT ω)
  -- a stopping time of the restricted filtration, read in `ι`, is bounded by `b`
  let f (σ : FiniteHorizonStoppingTime (ℱ.restrictIcc b)) : BoundedStoppingTime ℱ b :=
    ⟨fun ω ↦ (σ.val ω).map Subtype.val, σ.property.1.map_subtypeVal_restrictIcc, fun ω ↦ by
      obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 (hle σ ω)
      simpa [← hx] using x.property.2⟩
  rw [isClassD_iff]
  convert (hX.uniformIntegrable b).comp f using 1
  funext σ ω
  exact stoppedValue_comp_of_ne_top (hle σ ω)
