/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.EReal.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Strict monotonicity and Fatou's lemma for integrals of extended-real functions

For `f : α → EReal`, `MeasureTheory.erealIntegral μ f` is the difference `∫⁻ f⁺ - ∫⁻ f⁻`, computed
in `EReal`. This file completes its order properties: two functions `f ≤ g` with the same finite
integral agree almost everywhere, the integral is strictly monotone, and Fatou's lemma holds for
the limit superior of functions with a common upper bound and for the limit inferior of functions
with a common lower bound.

The bound `g` in Fatou's lemma need not be integrable: for the limit superior only its positive
part must have finite lower integral, and for the limit inferior only its negative part. The
functions of the sequence may have integral `⊥`, respectively `⊤`.

## Main statements

* `MeasureTheory.ae_eq_of_ae_le_of_erealIntegral_le`: if `f ≤ g` almost everywhere and the integral
  of `g` is at most that of `f`, both being finite, then `f = g` almost everywhere.
* `MeasureTheory.erealIntegral_strict_mono_of_ae_le_of_frequently_ae_lt`,
  `MeasureTheory.erealIntegral_strict_mono`: strict monotonicity.
* `MeasureTheory.limsup_erealIntegral_le`: Fatou's lemma for the limit superior.
* `MeasureTheory.erealIntegral_liminf_le`: Fatou's lemma for the limit inferior.

## Provenance

The statements of strict monotonicity and of Fatou's lemma for the limit superior are adapted from
Statlib (https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`,
Apache 2.0, Copyright (c) 2025 Gaëtan Serré: file
`Statlib/ForMathlib/MeasureTheory/Integral/EReal/EIntegral.lean` by Gaëtan Serré and Rémy Degenne,
declarations `eintegral_strict_mono_ae` and `limsup_eintegral_le`.
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → EReal}

/-- If `f ≤ g` almost everywhere and the integral of `g` is at most the integral of `f`, then
`f = g` almost everywhere, provided that the integrals are finite. -/
theorem ae_eq_of_ae_le_of_erealIntegral_le (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfg : f ≤ᵐ[μ] g) (hbot : erealIntegral μ f ≠ ⊥) (htop : erealIntegral μ g ≠ ⊤)
    (h : erealIntegral μ g ≤ erealIntegral μ f) : f =ᵐ[μ] g := by
  have hpos : (fun x ↦ (f x).toENNReal) ≤ᵐ[μ] fun x ↦ (g x).toENNReal :=
    hfg.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal hx
  have hneg : (fun x ↦ (-g x).toENNReal) ≤ᵐ[μ] fun x ↦ (-f x).toENNReal :=
    hfg.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hx)
  -- All four lower integrals are finite, so the inequality between the integrals is one in `ℝ`.
  have hfn : ∫⁻ x, (-f x).toENNReal ∂μ ≠ ∞ := erealIntegral_eq_bot_iff.not.1 hbot
  have hgn : ∫⁻ x, (-g x).toENNReal ∂μ ≠ ∞ := ne_top_of_le_ne_top hfn (lintegral_mono_ae hneg)
  have hgp : ∫⁻ x, (g x).toENNReal ∂μ ≠ ∞ := fun hp ↦ htop (erealIntegral_eq_top_iff.2 ⟨hp, hgn⟩)
  have hfp : ∫⁻ x, (f x).toENNReal ∂μ ≠ ∞ := ne_top_of_le_ne_top hgp (lintegral_mono_ae hpos)
  have hpos_le := ENNReal.toReal_mono hgp (lintegral_mono_ae hpos)
  have hneg_le := ENNReal.toReal_mono hfn (lintegral_mono_ae hneg)
  rw [erealIntegral_def, erealIntegral_def, ← EReal.coe_ennreal_toReal hgp,
    ← EReal.coe_ennreal_toReal hgn, ← EReal.coe_ennreal_toReal hfp,
    ← EReal.coe_ennreal_toReal hfn] at h
  norm_cast at h
  have hpos_eq := ae_eq_of_ae_le_of_lintegral_le hpos hfp hg.ereal_toENNReal
    ((ENNReal.toReal_le_toReal hgp hfp).1 (by linarith))
  have hneg_eq := ae_eq_of_ae_le_of_lintegral_le hneg hgn hf.neg.ereal_toENNReal
    ((ENNReal.toReal_le_toReal hfn hgn).1 (by linarith))
  have hsub (a : EReal) : a = a.toENNReal - (-a).toENNReal := by
    rcases le_total a 0 with ha | ha <;> simp [ha]
  filter_upwards [hpos_eq, hneg_eq] with x hx hx'
  rw [hsub (f x), hsub (g x), hx, hx']

/-- **Strict monotonicity of the integral.** If `f ≤ g` almost everywhere and `f ≠ g` on a set of
positive measure, then the integral of `f` is strictly smaller than that of `g`, unless both are
`⊤` or both are `⊥`. -/
theorem erealIntegral_strict_mono_of_ae_le_of_frequently_ae_lt (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hfi : erealIntegral μ f ≠ ⊤) (hgi : erealIntegral μ g ≠ ⊥)
    (hfg : f ≤ᵐ[μ] g) (h : ∃ᵐ x ∂μ, f x ≠ g x) : erealIntegral μ f < erealIntegral μ g := by
  by_contra! hle
  exact h ((ae_eq_of_ae_le_of_erealIntegral_le hf hg hfg (ne_bot_of_le_ne_bot hgi hle)
    (ne_top_of_le_ne_top hfi hle) hle).mono fun _ hx ↦ not_not.2 hx)

/-- The integral of an extended-real function is strictly monotone for almost everywhere strict
inequality, unless the measure is zero or both integrals are `⊤` or both are `⊥`. -/
theorem erealIntegral_strict_mono (hμ : μ ≠ 0) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfi : erealIntegral μ f ≠ ⊤) (hgi : erealIntegral μ g ≠ ⊥) (hfg : ∀ᵐ x ∂μ, f x < g x) :
    erealIntegral μ f < erealIntegral μ g := by
  have : NeZero μ := ⟨hμ⟩
  exact erealIntegral_strict_mono_of_ae_le_of_frequently_ae_lt hf hg hfi hgi
    (hfg.mono fun _ hx ↦ hx.le) (hfg.mono fun _ hx ↦ hx.ne).frequently

/-! ### Fatou's lemma -/

/-- Fatou's lemma for the positive parts of a sequence with a common upper bound. -/
private theorem limsup_lintegral_toENNReal_le {f : ℕ → α → EReal} (hf : ∀ n, AEMeasurable (f n) μ)
    (hfg : ∀ n, f n ≤ᵐ[μ] g) (hg : ∫⁻ x, (g x).toENNReal ∂μ ≠ ∞) :
    limsup (fun n ↦ ∫⁻ x, (f n x).toENNReal ∂μ) atTop ≤
      ∫⁻ x, (limsup (fun n ↦ f n x) atTop).toENNReal ∂μ := by
  refine (TauCeti.limsup_lintegral_le' (fun x ↦ (g x).toENNReal) (fun n ↦ (hf n).ereal_toENNReal)
    (fun n ↦ (hfg n).mono fun _ hx ↦ EReal.toENNReal_le_toENNReal hx) hg).trans_eq
    (lintegral_congr fun x ↦ ?_)
  exact (Monotone.map_limsup_of_continuousAt (fun _ _ h ↦ EReal.toENNReal_le_toENNReal h) _
    EReal.continuous_toENNReal.continuousAt).symm

/-- Fatou's lemma for the positive parts of a sequence. -/
private theorem lintegral_toENNReal_liminf_le {f : ℕ → α → EReal}
    (hf : ∀ n, AEMeasurable (f n) μ) :
    ∫⁻ x, (liminf (fun n ↦ f n x) atTop).toENNReal ∂μ ≤
      liminf (fun n ↦ ∫⁻ x, (f n x).toENNReal ∂μ) atTop := by
  refine (lintegral_congr fun x ↦ ?_).trans_le
    (lintegral_liminf_le' fun n ↦ (hf n).ereal_toENNReal)
  exact Monotone.map_liminf_of_continuousAt (fun _ _ h ↦ EReal.toENNReal_le_toENNReal h) _
    EReal.continuous_toENNReal.continuousAt

/-- **Fatou's lemma** for the limit superior of extended-real functions. If the functions `f n` are
bounded above by one function whose positive part has finite lower integral, then the limit
superior of their integrals is at most the integral of their limit superior. -/
theorem limsup_erealIntegral_le {f : ℕ → α → EReal} (hf : ∀ n, AEMeasurable (f n) μ)
    (hfg : ∀ n, f n ≤ᵐ[μ] g) (hg : ∫⁻ x, (g x).toENNReal ∂μ ≠ ∞) :
    limsup (fun n ↦ erealIntegral μ (f n)) atTop ≤
      erealIntegral μ (fun x ↦ limsup (fun n ↦ f n x) atTop) := by
  have hpos := limsup_lintegral_toENNReal_le hf hfg hg
  have hneg := lintegral_toENNReal_liminf_le fun n ↦ (hf n).neg
  have hlim (x : α) : liminf (fun n ↦ -f n x) atTop = -limsup (fun n ↦ f n x) atTop :=
    EReal.liminf_neg
  simp only [Pi.neg_apply, hlim] at hneg
  have hbdd : limsup (fun n ↦ ∫⁻ x, (f n x).toENNReal ∂μ) atTop ≠ ∞ :=
    ne_top_of_le_ne_top hg (limsup_le_of_le (h := .of_forall fun n ↦
      lintegral_mono_ae ((hfg n).mono fun _ hx ↦ EReal.toENNReal_le_toENNReal hx)))
  have hcoe := EReal.coe_ennreal_strictMono.monotone.map_limsup_of_continuousAt
    (fun n ↦ ∫⁻ x, (f n x).toENNReal ∂μ) (F := atTop) continuous_coe_ennreal_ereal.continuousAt
  have hcoe' := EReal.coe_ennreal_strictMono.monotone.map_liminf_of_continuousAt
    (fun n ↦ ∫⁻ x, (-f n x).toENNReal ∂μ) (F := atTop) continuous_coe_ennreal_ereal.continuousAt
  simp only [erealIntegral_def, sub_eq_add_neg]
  refine (EReal.limsup_add_le (.inl ?_) (.inl ?_)).trans (add_le_add ?_ ?_)
  · exact hcoe ▸ EReal.coe_ennreal_ne_bot _
  · exact hcoe ▸ EReal.coe_ennreal_eq_top_iff.not.2 hbdd
  · exact hcoe ▸ EReal.coe_ennreal_le_coe_ennreal_iff.2 hpos
  · exact EReal.limsup_neg.trans_le
      (EReal.neg_le_neg_iff.2 (hcoe' ▸ EReal.coe_ennreal_le_coe_ennreal_iff.2 hneg))

/-- **Fatou's lemma** for the limit inferior of extended-real functions. If the functions `f n` are
bounded below by one function whose negative part has finite lower integral, then the integral of
their limit inferior is at most the limit inferior of their integrals. -/
theorem erealIntegral_liminf_le {f : ℕ → α → EReal} (hf : ∀ n, AEMeasurable (f n) μ)
    (hgf : ∀ n, g ≤ᵐ[μ] f n) (hg : ∫⁻ x, (-g x).toENNReal ∂μ ≠ ∞) :
    erealIntegral μ (fun x ↦ liminf (fun n ↦ f n x) atTop) ≤
      liminf (fun n ↦ erealIntegral μ (f n)) atTop := by
  have hpos := lintegral_toENNReal_liminf_le hf
  have hneg := limsup_lintegral_toENNReal_le (g := -g) (fun n ↦ (hf n).neg)
    (fun n ↦ (hgf n).mono fun _ hx ↦ EReal.neg_le_neg_iff.2 hx) hg
  have hlim (x : α) : limsup (fun n ↦ -f n x) atTop = -liminf (fun n ↦ f n x) atTop :=
    EReal.limsup_neg
  simp only [Pi.neg_apply, hlim] at hneg
  have hcoe := EReal.coe_ennreal_strictMono.monotone.map_liminf_of_continuousAt
    (fun n ↦ ∫⁻ x, (f n x).toENNReal ∂μ) (F := atTop) continuous_coe_ennreal_ereal.continuousAt
  have hcoe' := EReal.coe_ennreal_strictMono.monotone.map_limsup_of_continuousAt
    (fun n ↦ ∫⁻ x, (-f n x).toENNReal ∂μ) (F := atTop) continuous_coe_ennreal_ereal.continuousAt
  simp only [erealIntegral_def, sub_eq_add_neg]
  refine (add_le_add ?_ ?_).trans EReal.le_liminf_add
  · exact hcoe ▸ EReal.coe_ennreal_le_coe_ennreal_iff.2 hpos
  · exact (EReal.neg_le_neg_iff.2
      (hcoe' ▸ EReal.coe_ennreal_le_coe_ennreal_iff.2 hneg)).trans_eq EReal.liminf_neg.symm

end MeasureTheory
