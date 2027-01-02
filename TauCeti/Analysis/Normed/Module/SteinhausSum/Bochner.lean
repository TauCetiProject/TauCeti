/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import TauCeti.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.Probability.RandomSums.Bochner
import TauCeti.Probability.RandomSums.Duality

/-!
# Steinhaus moments of Bochner functions

At equal spatial and random exponents the Steinhaus moment of a tuple of Bochner
functions is the spatial norm of the pointwise moments. This identifies the finite
randomized estimates for Fourier projections with norm inequalities in the Bochner
space itself. An upper estimate on a family of transposed operators also gives a
synthesis estimate on the original family. The spatial measure need not be σ-finite.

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

/-- The spatial norm of the pointwise Steinhaus moment can be computed using any
representatives of the Bochner classes. -/
theorem ofReal_steinhausMoment_Lp_of_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {n : ℕ}
    {f : Fin n → Lp E (.ofReal p) μ} {g : Fin n → α → E} (hf : ∀ i, ⇑(f i) =ᵐ[μ] g i) :
    ENNReal.ofReal (steinhausMoment p f) =
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) (.ofReal p) μ := by
  rw [ofReal_steinhausMoment_Lp]
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.mpr hf] with x hx
  exact congrArg (steinhausMoment p) (funext hx)

/-- An upper bound for the spatial norm of pointwise Steinhaus moments gives
the same bound on the Steinhaus moment of the Bochner classes. -/
theorem steinhausMoment_Lp_le_of_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {n : ℕ} {A : ℝ≥0}
    {u : Lp E (.ofReal p) μ} {a : α → E} (ha : ⇑u =ᵐ[μ] a)
    {f : Fin n → Lp E (.ofReal p) μ} {g : Fin n → α → E} (hf : ∀ i, ⇑(f i) =ᵐ[μ] g i)
    (hu : eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) (.ofReal p) μ ≤
      A * eLpNorm a (.ofReal p) μ) :
    steinhausMoment p f ≤ A * ‖u‖ := by
  rw [← ofReal_steinhausMoment_Lp_of_ae_eq hf, ← eLpNorm_congr_ae ha, ← Lp.eNorm_def] at hu
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm,
    ENNReal.toReal_ofReal (steinhausMoment_nonneg _)] using ENNReal.toReal_mono (by finiteness) hu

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
  refine ⟨steinhausMoment_Lp_le_of_eLpNorm ha hf hu, ?_⟩
  have hs : ⇑(∑ i, f i) =ᵐ[μ] fun x ↦ ∑ i, g i x :=
    (Lp.coeFn_fun_finsetSum _ f).trans <| (ae_all_iff.mpr hf).mono fun _ hx ↦
      Finset.sum_congr rfl fun i _ ↦ hx i
  rw [← ofReal_steinhausMoment_Lp_of_ae_eq hf, ← eLpNorm_congr_ae hs, ← Lp.eNorm_def] at hl
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm,
    ENNReal.toReal_ofReal (steinhausMoment_nonneg _)] using ENNReal.toReal_mono (by finiteness) hl

/-- An upper Steinhaus moment bound for the transposes under the Bochner pairing
bounds the norm of the sum of the original operators applied to arbitrary inputs. -/
theorem norm_sum_apply_le_of_dual_steinhausMoment_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hpq : p.HolderConjugate q) {n : ℕ} {B : ℝ≥0}
    (P : Fin n → Lp E (.ofReal p) μ → Lp E (.ofReal p) μ)
    (Q : Fin n → Lp (StrongDual ℂ E) (.ofReal q) μ → Lp (StrongDual ℂ E) (.ofReal q) μ)
    (hPQ : have : (ENNReal.ofReal q).HolderConjugate (.ofReal p) := hpq.symm.ennrealOfReal
           let T := bochnerDualMap ℂ E μ (.ofReal p) (.ofReal q)
           ∀ j g x, T g (P j x) = T (Q j g) x)
    (h : ∀ g, steinhausMoment q (fun j ↦ Q j g) ≤ B * ‖g‖)
    (u : Fin n → Lp E (.ofReal p) μ) :
    ‖∑ j, P j (u j)‖ ≤ B * steinhausMoment p u := by
  have : (ENNReal.ofReal q).HolderConjugate (.ofReal p) := hpq.symm.ennrealOfReal
  let T := bochnerDualMap ℂ E μ (.ofReal p) (.ofReal q)
  refine norm_le_of_dual_pairing_bound_of_ne_top (𝕜 := ℂ) (q := .ofReal q)
    ENNReal.ofReal_ne_top _ (mul_nonneg B.coe_nonneg (steinhausMoment_nonneg _)) fun g ↦ ?_
  let v := fun j ↦ Q j g
  have hT : ‖T‖ ≤ 1 :=
    (ContinuousLinearMap.norm_lpPairing_le _).trans ContinuousLinearMap.norm_id_le
  have hv : steinhausMoment q (fun j ↦ T (v j)) ≤ B * ‖g‖ :=
    (radBound_iff.mp (radBound_singleton q T) n (fun _ ↦ T) v (fun _ ↦ rfl)).trans
      ((mul_le_of_le_one_left (steinhausMoment_nonneg v) hT).trans (h g))
  have he : T g (∑ j, P j (u j)) = ∑ j, T (v j) (u j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hPQ j g (u j)
  rw [he]
  exact (norm_sum_apply_le_steinhausMoment_mul hpq (fun j ↦ T (v j)) u).trans
    ((mul_le_mul_of_nonneg_right hv (steinhausMoment_nonneg u)).trans_eq (mul_right_comm _ _ _))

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
