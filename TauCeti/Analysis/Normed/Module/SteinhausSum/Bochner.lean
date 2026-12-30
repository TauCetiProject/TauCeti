/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Probability.RandomSums.Bochner
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Steinhaus moments of Bochner functions

At equal spatial and random exponents the Steinhaus moment of a tuple of Bochner
functions is the spatial norm of the pointwise moments. This identifies the finite
randomized estimates for Fourier projections with norm inequalities in the Bochner
space itself. The spatial measure need not be σ-finite.

For series, a single product torus supplies all the phases. The construction extends
`independentPhases_addCircle` to arbitrary products. The finite tensor sums on this
torus, or any other realization of the same phases, have these same moments.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The coordinate phases of the product of arbitrarily many unit additive circles
are independent and uniformly distributed on the multiplicative circle. -/
theorem independentPhases_infinitePi_addCircle {ι : Type*} :
    IndependentPhases (Measure.infinitePi fun _ : ι ↦ (volume : Measure (AddCircle (1 : ℝ))))
      (fun i ω ↦ (ω i).toCircle) where
  measurable i := by fun_prop
  independent := ProbabilityTheory.iIndepFun_infinitePi
    (X := fun _ (z : AddCircle (1 : ℝ)) ↦ z.toCircle) (by fun_prop)
  map_mul i a := (measurePreserving_eval_infinitePi
    (fun _ : ι ↦ (volume : Measure (AddCircle (1 : ℝ)))) i).map_mul_toCircle a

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

/-- The norm of a finite series of elementary tensors with independent uniform phases,
expressed as a Steinhaus moment in any enumeration of the summation set. -/
theorem IndependentPhases.norm_sum_toSpanSingleton_compLp {ι Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} {r : ι → Ω → Circle} (hr : IndependentPhases ν r)
    {p : ℝ} {a : ι → Lp ℂ (.ofReal p) ν} (ha : ∀ i, ⇑(a i) =ᵐ[ν] fun ω ↦ (r i ω : ℂ))
    (x : ι → E) {s : Finset ι} {n : ℕ} (e : s ≃ Fin n) :
    ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton ℂ (x i)).compLp (a i)‖ =
      steinhausMoment p (fun j ↦ x (e.symm j)) := by
  have hs := hr.precomp (g := fun i : s ↦ (i : ι)) Subtype.val_injective
  have he := hs.eLpNorm_sum_smul_eq_ofReal_steinhausMoment e (fun i ↦ x i) p
  rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sum_toSpanSingleton_compLp s a x)]
  refine Eq.trans (congrArg ENNReal.toReal (Eq.trans (eLpNorm_congr_ae ?_) he))
    (ENNReal.toReal_ofReal (steinhausMoment_nonneg _))
  filter_upwards [(Filter.eventually_all_finset s).mpr fun i _ ↦ ha i] with ω hω
  rw [Finset.sum_coe_sort s (fun i ↦ (r i ω : ℂ) • x i)]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hω i hi]

end TauCeti
