/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Probability.RandomSums.Bochner

/-!
# Steinhaus moments of Bochner functions

At equal spatial and random exponents the Steinhaus moment of a tuple of Bochner
functions is the spatial norm of the pointwise moments. This identifies the finite
randomized estimates for Fourier projections with norm inequalities in the Bochner
space itself. The spatial measure need not be σ-finite.

Finite tensor sums with independent uniform phases have the same norm on any
realization of the phases.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- At the same exponent in both variables, taking the spatial norm and taking the
Steinhaus moment commute. -/
theorem ofReal_steinhausMoment_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {n : ℕ} (f : Fin n → Lp E (.ofReal p) μ) :
    ENNReal.ofReal (steinhausMoment p f) =
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ f i x)) (.ofReal p) μ := by
  have hr := independentPhases_addCircle (ι := Fin n)
  let a (i : Fin n) (ω : Fin n → AddCircle (1 : ℝ)) := ((ω i).toCircle : ℂ)
  have ha (i : Fin n) : AEStronglyMeasurable (a i) volume :=
    (by unfold a; fun_prop : Continuous (a i)).aestronglyMeasurable
  have h := eLpNorm_sum_smul_Lp_eq_eLpNorm_eLpNorm ha ENNReal.ofReal_ne_top f
  rw [← eLpNorm_ofReal _ (.of_forall fun _ ↦ steinhausMoment_nonneg _), Function.comp_def]
  simpa only [a, hr.eLpNorm_sum_smul_eq_ofReal_steinhausMoment (Equiv.refl _),
    Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] using h

/-- Bounds on the spatial norms of the pointwise Steinhaus moment and sum of
representatives give the same analysis and synthesis bounds on their Bochner classes. -/
theorem steinhausMoment_Lp_bounds_of_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {n : ℕ} {A B : ℝ≥0}
    {u : Lp E (.ofReal p) μ} {a : α → E} (ha : ⇑u =ᵐ[μ] a)
    {f : Fin n → Lp E (.ofReal p) μ} {g : Fin n → α → E} (hf : ∀ i, ⇑(f i) =ᵐ[μ] g i)
    (hu : eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) (.ofReal p) μ ≤
      A * eLpNorm a (.ofReal p) μ)
    (hl : eLpNorm (fun x ↦ ∑ i, g i x) (.ofReal p) μ ≤
      B * eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) (.ofReal p) μ) :
    steinhausMoment p f ≤ A * ‖u‖ ∧ ‖∑ i, f i‖ ≤ B * steinhausMoment p f := by
  have hr : ENNReal.ofReal (steinhausMoment p f) =
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) (.ofReal p) μ := by
    rw [ofReal_steinhausMoment_Lp]
    apply eLpNorm_congr_ae
    filter_upwards [ae_all_iff.mpr hf] with x hx
    exact congrArg (steinhausMoment p) (funext hx)
  have hs : ⇑(∑ i, f i) =ᵐ[μ] fun x ↦ ∑ i, g i x :=
    (Lp.coeFn_fun_finsetSum _ f).trans <| (ae_all_iff.mpr hf).mono fun _ hx ↦
      Finset.sum_congr rfl fun i _ ↦ hx i
  rw [← hr, ← eLpNorm_congr_ae ha, ← Lp.eNorm_def] at hu
  rw [← hr, ← eLpNorm_congr_ae hs, ← Lp.eNorm_def] at hl
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm,
    ENNReal.toReal_ofReal (steinhausMoment_nonneg _)] using
    And.intro (ENNReal.toReal_mono (by finiteness) hu) (ENNReal.toReal_mono (by finiteness) hl)

/-- The norm of a finite series of elementary tensors with independent uniform phases,
expressed as a Steinhaus moment in any enumeration of the summation set. -/
theorem IndependentPhases.norm_sum_toSpanSingleton_compLp {ι Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} {r : ι → Ω → Circle} (hr : IndependentPhases ν r)
    {p : ℝ} {a : ι → Lp ℂ (.ofReal p) ν} {s : Finset ι} {n : ℕ} (e : s ≃ Fin n)
    (ha : ∀ i ∈ s, ⇑(a i) =ᵐ[ν] fun ω ↦ (r i ω : ℂ)) (x : ι → E) :
    ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton ℂ (x i)).compLp (a i)‖ =
      steinhausMoment p (fun j ↦ x (e.symm j)) := by
  have hs := hr.precomp (g := fun i : s ↦ (i : ι)) Subtype.val_injective
  have he := hs.eLpNorm_sum_smul_eq_ofReal_steinhausMoment e (fun i ↦ x i) p
  rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s a x)]
  refine Eq.trans (congrArg ENNReal.toReal (Eq.trans (eLpNorm_congr_ae ?_) he))
    (ENNReal.toReal_ofReal (steinhausMoment_nonneg _))
  filter_upwards [(Filter.eventually_all_finset s).mpr ha] with ω hω
  rw [Finset.sum_coe_sort s (fun i ↦ (r i ω : ℂ) • x i)]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hω i hi]

end TauCeti
