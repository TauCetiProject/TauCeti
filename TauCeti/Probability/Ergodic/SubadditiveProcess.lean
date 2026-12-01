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
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.Subadditive

/-!
# Subadditive processes

This file defines subadditive processes over a transformation `T : Ω → Ω` and proves their basic
closure properties, characterizing bounds for `subadditiveRate`, Birkhoff-sum upper bounds, and
the expectation growth theorem via Fekete's lemma in `EReal`.

## Main definitions

* `TauCeti.IsSubadditiveProcess`: a sequence `f : ℕ → Ω → ℝ` of almost everywhere strongly
  measurable functions for `n ≥ 1` satisfying `f (m + n) ≤ f m + f n ∘ T^[m]` almost everywhere.
* `TauCeti.subadditiveRate`: the growth constant `⨅ n > 0, (∫ x, f n x ∂μ) / n` in `EReal`.

## Main results

* `TauCeti.subadditiveRate_def`, `TauCeti.subadditiveRate_le_div`,
  `TauCeti.le_subadditiveRate_iff`, `TauCeti.subadditiveRate_lt_top`,
  `TauCeti.subadditiveRate_ne_top`, and `TauCeti.coe_toReal_subadditiveRate`: basic unfolding,
  order, and finiteness characterization of `subadditiveRate`.
* `TauCeti.isSubadditiveProcess_birkhoffSum`: Birkhoff sums form a subadditive process.
* `TauCeti.IsSubadditiveProcess.add` and `TauCeti.IsSubadditiveProcess.max_const_mul`: closure of
  subadditive processes under addition and lower truncation `max (f n) (c * n)`.
* `TauCeti.IsSubadditiveProcess.ae_le_birkhoffSum` and
  `TauCeti.IsSubadditiveProcess.ae_le_birkhoffSum_max`: `f n ≤ birkhoffSum T (f 1) n` and
  `f n ≤ birkhoffSum T (max (f 1 ·) 0) n` almost everywhere.
* `TauCeti.IsSubadditiveProcess.tendsto_integral_div`: `(∫ f n) / n → subadditiveRate μ f` in
  `EReal`.
-/

public section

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

/-- Unfolding lemma for `subadditiveRate`. -/
theorem subadditiveRate_def (μ : Measure Ω) (f : ℕ → Ω → ℝ) :
    subadditiveRate μ f = ⨅ (n : ℕ) (_ : 0 < n), (((∫ x, f n x ∂μ) / n : ℝ) : EReal) := by
  rfl

/-- For every `n > 0`, `subadditiveRate μ f` is at most `(∫ x, f n x ∂μ) / n`. -/
theorem subadditiveRate_le_div {f : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) :
    subadditiveRate μ f ≤ (((∫ x, f n x ∂μ) / n : ℝ) : EReal) :=
  iInf₂_le (f := fun k _ ↦ (((∫ x, f k x ∂μ) / k : ℝ) : EReal)) n hn

/-- `a ≤ subadditiveRate μ f` holds iff `a` is bounded above by every normalized expectation
`(∫ x, f n x ∂μ) / n` for `n > 0`. -/
theorem le_subadditiveRate_iff {f : ℕ → Ω → ℝ} {a : EReal} :
    a ≤ subadditiveRate μ f ↔ ∀ n, 0 < n → a ≤ (((∫ x, f n x ∂μ) / n : ℝ) : EReal) :=
  le_iInf₂_iff

/-- `subadditiveRate μ f` is never `⊤`. -/
@[simp]
theorem subadditiveRate_lt_top (μ : Measure Ω) (f : ℕ → Ω → ℝ) : subadditiveRate μ f < ⊤ :=
  (subadditiveRate_le_div one_pos).trans_lt (EReal.coe_lt_top _)

/-- `subadditiveRate μ f` is not equal to `⊤`. -/
@[simp]
theorem subadditiveRate_ne_top (μ : Measure Ω) (f : ℕ → Ω → ℝ) : subadditiveRate μ f ≠ ⊤ :=
  (subadditiveRate_lt_top μ f).ne

/-- When `⊥ < subadditiveRate μ f`, `subadditiveRate μ f` is the coercion of its `.toReal`
value. -/
theorem coe_toReal_subadditiveRate {f : ℕ → Ω → ℝ} (hγ : ⊥ < subadditiveRate μ f) :
    ((subadditiveRate μ f).toReal : EReal) = subadditiveRate μ f :=
  EReal.coe_toReal (subadditiveRate_ne_top μ f) hγ.ne'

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
theorem IsSubadditiveProcess.ae_le_birkhoffSum {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂μ, f n x ≤ birkhoffSum T (f 1) n x := by
  induction n with
  | zero => exact (hn.ne rfl).elim
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [birkhoffSum_one_apply]
    · filter_upwards [hf.ae_le n 1 (Nat.pos_of_ne_zero hn0) one_pos,
        ih (Nat.pos_of_ne_zero hn0)] with x h1 h2
      rw [birkhoffSum_add_right_apply, birkhoffSum_one_apply]
      exact h1.trans (add_le_add h2 le_rfl)

/-- Every term `f n` (`n ≥ 1`) of a subadditive process is almost everywhere bounded above by the
`n`-th Birkhoff sum of `max (f 1 ·) 0`. -/
theorem IsSubadditiveProcess.ae_le_birkhoffSum_max {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x ∂μ, f n x ≤ birkhoffSum T (fun y ↦ max (f 1 y) 0) n x :=
  (hf.ae_le_birkhoffSum hn).mono fun _ hx ↦
    hx.trans (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _)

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
    have hadd : ∫ x, (f m + f n ∘ T^[m]) x ∂μ = ∫ x, f m x ∂μ + ∫ x, (f n ∘ T^[m]) x ∂μ :=
      integral_add (hint m hm0) hcomp
    rw [hadd, (hT.iterate m).hasLaw.integral_comp (hint n hn0).aestronglyMeasurable] at hle
    simpa [u, hm, hn, Nat.add_eq_zero_iff] using hle
  have ht := tendsto_div_ereal_of_subadditive hu
  have hrate : (⨅ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal)) = subadditiveRate μ f :=
    iInf_congr fun n ↦ iInf_congr fun hn ↦ by simp [u, hn.ne']
  rw [hrate] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by simp [u, hn.ne'])

end SubadditiveProcess

end TauCeti
