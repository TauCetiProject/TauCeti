/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Dynamics.BirkhoffSum.Integrable
import TauCeti.Analysis.Subadditive
import TauCeti.Dynamics.BirkhoffSum.Integrable

/-!
# Subadditive processes

This file defines subadditive processes over a transformation `T : Ω → Ω` and proves their basic
closure properties, Birkhoff-sum upper bound, and expectation growth theorem via Fekete's lemma
in `EReal`.

## Main definitions

* `TauCeti.IsSubadditiveProcess`: a sequence `f : ℕ → Ω → ℝ` of almost everywhere strongly
  measurable functions for `n ≥ 1` satisfying `f (m + n) ≤ f m + f n ∘ T^[m]` almost everywhere.
* `TauCeti.subadditiveRate`: the growth constant `⨅ n > 0, (∫ x, f n x ∂μ) / n` in `EReal`.

## Main results

* `TauCeti.isSubadditiveProcess_birkhoffSum`: Birkhoff sums form a subadditive process.
* `TauCeti.IsSubadditiveProcess.add` and `TauCeti.IsSubadditiveProcess.max_const_mul`: closure of
  subadditive processes under addition and lower truncation `max (f n) (c * n)`.
* `TauCeti.IsSubadditiveProcess.ae_le_birkhoffSum`: `f n ≤ birkhoffSum T (f 1) n` almost
  everywhere.
* `TauCeti.IsSubadditiveProcess.tendsto_integral_div`: `(∫ f n) / n → subadditiveRate μ f` in
  `EReal`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace TauCeti

section SubadditiveProcess

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

/-- A subadditive process over `T`: almost everywhere strongly measurable functions `f n`, `n ≥ 1`,
satisfying `f (m + n) ≤ f m + f n ∘ T^[m]` almost everywhere for `m, n ≥ 1`. The term `f 0` is
unconstrained. -/
structure IsSubadditiveProcess (μ : Measure Ω) (T : Ω → Ω) (f : ℕ → Ω → ℝ) : Prop where
  aestronglyMeasurable : ∀ n, 0 < n → AEStronglyMeasurable (f n) μ
  ae_le : ∀ m n, 0 < m → 0 < n → ∀ᵐ x ∂μ, f (m + n) x ≤ f m x + f n (T^[m] x)

/-- The growth constant `γ = inf_{n ≥ 1} (∫ f n) / n` of a subadditive process, in `EReal`. -/
def subadditiveRate (μ : Measure Ω) (f : ℕ → Ω → ℝ) : EReal :=
  ⨅ (n : ℕ) (_ : 0 < n), (((∫ x, f n x ∂μ) / n : ℝ) : EReal)

/-- Birkhoff sums form a subadditive (indeed additive) process. -/
theorem isSubadditiveProcess_birkhoffSum (hT : QuasiMeasurePreserving T μ μ) {φ : Ω → ℝ}
    (hφ : AEStronglyMeasurable φ μ) : IsSubadditiveProcess μ T (fun n ↦ birkhoffSum T φ n) where
  aestronglyMeasurable _ _ := aestronglyMeasurable_birkhoffSum hT hφ
  ae_le m n _ _ := ae_of_all _ fun x ↦ (birkhoffSum_add_right_apply T φ m n x).le

/-- The sum of two subadditive processes is a subadditive process. -/
theorem IsSubadditiveProcess.add {f g : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hg : IsSubadditiveProcess μ T g) :
    IsSubadditiveProcess μ T (fun n x ↦ f n x + g n x) where
  aestronglyMeasurable n hn := (hf.aestronglyMeasurable n hn).add (hg.aestronglyMeasurable n hn)
  ae_le m n hm hn := by
    filter_upwards [hf.ae_le m n hm hn, hg.ae_le m n hm hn] with x hfx hgx; linarith

/-- Truncating a subadditive process from below by `n ↦ c * n` yields a subadditive process. -/
theorem IsSubadditiveProcess.max_const_mul {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (c : ℝ) : IsSubadditiveProcess μ T (fun n x ↦ max (f n x) (c * n)) where
  aestronglyMeasurable n hn := (hf.aestronglyMeasurable n hn).sup aestronglyMeasurable_const
  ae_le m n hm hn := by
    filter_upwards [hf.ae_le m n hm hn] with x hfx
    refine max_le (hfx.trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ?_
    calc c * ((m + n : ℕ) : ℝ) = c * m + c * n := by push_cast; ring
      _ ≤ max (f m x) (c * m) + max (f n (T^[m] x)) (c * n) :=
          add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Every term `f n` (`n ≥ 1`) of a subadditive process is almost everywhere bounded above by the
`n`-th Birkhoff sum of `f 1`. -/
theorem IsSubadditiveProcess.ae_le_birkhoffSum (hT : QuasiMeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂μ, f n x ≤ birkhoffSum T (f 1) n x := by
  induction n with
  | zero => exact (hn.ne rfl).elim
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [birkhoffSum_one_apply]
    · have ih' := hT.ae (ih (Nat.pos_of_ne_zero hn0))
      filter_upwards [hf.ae_le 1 n one_pos (Nat.pos_of_ne_zero hn0), ih'] with x h1 h2
      rw [birkhoffSum_succ_apply', Nat.add_comm n 1]
      exact h1.trans (add_le_add le_rfl h2)

private lemma integral_comp_iterate (hT : MeasurePreserving T μ μ) {φ : Ω → ℝ}
    (hφ : AEStronglyMeasurable φ μ) (m : ℕ) : ∫ x, φ (T^[m] x) ∂μ = ∫ x, φ x ∂μ := by
  have hm := hT.iterate m
  calc ∫ x, φ (T^[m] x) ∂μ = ∫ y, φ y ∂(μ.map T^[m]) :=
        (integral_map hm.aemeasurable (hm.map_eq.symm ▸ hφ)).symm
    _ = ∫ x, φ x ∂μ := by rw [hm.map_eq]

/-- The expectations of an integrable subadditive process grow at the rate `subadditiveRate μ f`. -/
theorem IsSubadditiveProcess.tendsto_integral_div (hT : MeasurePreserving T μ μ)
    {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f) (hint : ∀ n, 0 < n → Integrable (f n) μ) :
    Tendsto (fun n : ℕ ↦ (((∫ x, f n x ∂μ) / n : ℝ) : EReal)) atTop
      (𝓝 (subadditiveRate μ f)) := by
  let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ∫ x, f n x ∂μ
  have hu : Subadditive u := fun m n ↦ by
    rcases eq_or_ne m 0 with rfl | hm; · simp [u]
    rcases eq_or_ne n 0 with rfl | hn; · simp [u]
    have hm0 := Nat.pos_of_ne_zero hm
    have hn0 := Nat.pos_of_ne_zero hn
    have hcomp := (hT.iterate m).integrable_comp_of_integrable (hint n hn0)
    have hle := integral_mono_ae (hint (m + n) (by omega)) ((hint m hm0).add hcomp)
      (hf.ae_le m n hm0 hn0)
    have hadd : ∫ x, (f m + f n ∘ T^[m]) x ∂μ = ∫ x, f m x ∂μ + ∫ x, f n (T^[m] x) ∂μ :=
      integral_add (hint m hm0) hcomp
    rw [hadd, integral_comp_iterate hT (hint n hn0).aestronglyMeasurable m] at hle
    simpa [u, hm, hn, Nat.add_eq_zero_iff] using hle
  have ht := tendsto_div_ereal_of_subadditive hu
  have hrate : (⨅ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal)) = subadditiveRate μ f :=
    iInf_congr fun n ↦ iInf_congr fun hn ↦ by simp [u, hn.ne']
  rw [hrate] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by simp [u, hn.ne'])

end SubadditiveProcess

end TauCeti
