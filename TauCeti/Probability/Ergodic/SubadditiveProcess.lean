/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Probability.HasLaw
import TauCeti.Analysis.Subadditive
import TauCeti.Dynamics.BirkhoffSum.Integrable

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
  `TauCeti.subadditiveRate_ne_top`, `TauCeti.coe_toReal_subadditiveRate`,
  `TauCeti.bot_lt_subadditiveRate_of_le`, `TauCeti.bot_lt_subadditiveRate_of_ae_le`, and
  `TauCeti.subadditiveRate_birkhoffSum`: unfolding, order, finiteness, and Birkhoff-sum
  evaluation of `subadditiveRate`.
* `TauCeti.isSubadditiveProcess_birkhoffSum`: Birkhoff sums form a subadditive process.
* `TauCeti.IsSubadditiveProcess.add`, `TauCeti.IsSubadditiveProcess.max`, and
  `TauCeti.IsSubadditiveProcess.max_const_mul`: closure of subadditive processes under addition,
  pointwise maximum, and lower truncation `max (f n) (c * n)`.
* `TauCeti.IsSubadditiveProcess.ae_le_birkhoffSum`,
  `TauCeti.IsSubadditiveProcess.ae_le_birkhoffSum_max`, and
  `TauCeti.IsSubadditiveProcess.ae_le_birkhoffSum_iterate`: `f n ≤ birkhoffSum T (f 1) n`,
  `f n ≤ birkhoffSum T (max (f 1 ·) 0) n`, and `f (q * m) ≤ birkhoffSum T^[m] (f m) q` almost
  everywhere.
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

/-- If the expectations satisfy a linear lower bound `c * n ≤ ∫ x, f n x ∂μ` for all `n > 0`, then
`⊥ < subadditiveRate μ f`. -/
theorem bot_lt_subadditiveRate_of_le {f : ℕ → Ω → ℝ} {c : ℝ}
    (hc : ∀ n, 0 < n → c * n ≤ ∫ x, f n x ∂μ) :
    ⊥ < subadditiveRate μ f :=
  lt_of_lt_of_le (EReal.bot_lt_coe c) <|
    le_subadditiveRate_iff.mpr fun n hn ↦
      EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (hc n hn))

/-- On a finite measure space, if `c * n ≤ f n x` almost everywhere for all `n > 0`, then
`⊥ < subadditiveRate μ f`. -/
theorem bot_lt_subadditiveRate_of_ae_le [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {c : ℝ}
    (hc : ∀ n, 0 < n → ∀ᵐ x ∂μ, c * n ≤ f n x) :
    ⊥ < subadditiveRate μ f := by
  refine bot_lt_subadditiveRate_of_le (c := min (c * μ.real Set.univ) 0) fun n hn ↦ ?_
  by_cases hi : Integrable (f n) μ
  · have h1 := integral_mono_ae (integrable_const _) hi (hc n hn)
    rw [integral_const, smul_eq_mul] at h1
    nlinarith [min_le_left (c * μ.real Set.univ) 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rw [integral_undef hi]
    exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (Nat.cast_nonneg n)

/-- Birkhoff sums form a subadditive (indeed additive) process. -/
theorem isSubadditiveProcess_birkhoffSum (hT : QuasiMeasurePreserving T μ μ) {φ : Ω → ℝ}
    (hφ : AEStronglyMeasurable φ μ) : IsSubadditiveProcess μ T (fun n ↦ birkhoffSum T φ n) where
  aestronglyMeasurable _ _ := aestronglyMeasurable_birkhoffSum hT hφ
  ae_le m n _ _ := ae_of_all _ fun x ↦ (birkhoffSum_add_right_apply T φ m n x).le

/-- For a measure-preserving map `T` and an integrable function `φ`, the subadditive rate of the
Birkhoff sum sequence `n ↦ birkhoffSum T φ n` equals `∫ φ`. -/
@[simp]
theorem subadditiveRate_birkhoffSum (hT : MeasurePreserving T μ μ) {φ : Ω → ℝ}
    (hφ : Integrable φ μ) :
    subadditiveRate μ (fun n ↦ birkhoffSum T φ n) = ((∫ x, φ x ∂μ : ℝ) : EReal) := by
  rw [subadditiveRate_def]
  refine le_antisymm ?_ (le_iInf₂ fun n hn ↦ ?_)
  · simpa using
      iInf₂_le (f := fun k _ ↦ (((∫ x, birkhoffSum T φ k x ∂μ) / k : ℝ) : EReal)) 1 one_pos
  · rw [hT.integral_birkhoffSum hφ n, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- The sum of two subadditive processes is a subadditive process. -/
theorem IsSubadditiveProcess.add {f g : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hg : IsSubadditiveProcess μ T g) :
    IsSubadditiveProcess μ T (fun n x ↦ f n x + g n x) where
  aestronglyMeasurable n hn := (hf.aestronglyMeasurable n hn).add (hg.aestronglyMeasurable n hn)
  ae_le m n hm hn := by
    filter_upwards [hf.ae_le m n hm hn, hg.ae_le m n hm hn] with x hfx hgx; linarith

/-- The pointwise maximum of two subadditive processes is a subadditive process. -/
protected theorem IsSubadditiveProcess.max {f g : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (hg : IsSubadditiveProcess μ T g) :
    IsSubadditiveProcess μ T (fun n x ↦ max (f n x) (g n x)) where
  aestronglyMeasurable n hn := (hf.aestronglyMeasurable n hn).sup (hg.aestronglyMeasurable n hn)
  ae_le m n hm hn := by
    filter_upwards [hf.ae_le m n hm hn, hg.ae_le m n hm hn] with x hfx hgx
    exact max_le (hfx.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (hgx.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Truncating a subadditive process from below by `n ↦ c * n` yields a subadditive process. -/
theorem IsSubadditiveProcess.max_const_mul {f : ℕ → Ω → ℝ} (hf : IsSubadditiveProcess μ T f)
    (c : ℝ) : IsSubadditiveProcess μ T (fun n x ↦ max (f n x) (c * n)) :=
  hf.max
    { aestronglyMeasurable := fun _ _ ↦ aestronglyMeasurable_const
      ae_le := fun _ _ _ _ ↦ ae_of_all _ fun _ ↦ le_of_eq (by push_cast; ring) }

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

/-- Block subadditivity over `T^[m]`: `f (q * m)` (`q, m ≥ 1`) is almost everywhere bounded above by
the `q`-th Birkhoff sum of `f m` under `T^[m]`. -/
theorem IsSubadditiveProcess.ae_le_birkhoffSum_iterate {f : ℕ → Ω → ℝ}
    (hf : IsSubadditiveProcess μ T f) {m : ℕ} (hm : 0 < m) {q : ℕ} (hq : 0 < q) :
    ∀ᵐ x ∂μ, f (q * m) x ≤ birkhoffSum T^[m] (f m) q x := by
  let fm : IsSubadditiveProcess μ T^[m] (fun k x ↦ f (k * m) x) :=
    { aestronglyMeasurable := fun k hk ↦ hf.aestronglyMeasurable (k * m) (Nat.mul_pos hk hm)
      ae_le := fun k l hk hl ↦
        (hf.ae_le (k * m) (l * m) (Nat.mul_pos hk hm) (Nat.mul_pos hl hm)).mono fun x hx ↦ by
          rw [Nat.add_mul, ← iterate_mul, Nat.mul_comm m k]
          exact hx }
  simpa only [one_mul] using fm.ae_le_birkhoffSum hq

/-- Over a measure-preserving map `T`, the expectations of an integrable subadditive process grow at
the rate `subadditiveRate μ f`. -/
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
  have ht := hu.tendsto_div_ereal
  have hrate : (⨅ (n : ℕ) (_ : 0 < n), ((u n / n : ℝ) : EReal)) = subadditiveRate μ f :=
    iInf_congr fun n ↦ iInf_congr fun hn ↦ by simp [u, hn.ne']
  rw [hrate] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by simp [u, hn.ne'])

end SubadditiveProcess

end TauCeti
