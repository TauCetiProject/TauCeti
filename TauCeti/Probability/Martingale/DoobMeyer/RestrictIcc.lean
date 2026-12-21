/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Filtration.RestrictIcc
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.RestrictIcc
import TauCeti.Topology.Order.Cadlag

/-!
# Doob–Meyer decompositions are local in time

A Doob–Meyer decomposition of a real process `S` is `S = M + A` with `M` a martingale with càdlàg
paths and `A` a strongly predictable process with càdlàg nondecreasing paths and `A ⊥ = 0`. On a
time set with a last time, the classical existence theorem is about càdlàg submartingales of class
D for a filtration satisfying the usual conditions. On a time set without last time the natural
hypothesis is class DL, and the restriction of a process of class DL to every interval `[⊥, b]` is
of class D (`TauCeti.IsClassDL.isClassD_restrictIcc`).

This file proves that a process has a Doob–Meyer decomposition if and only if its restriction to
`[⊥, b]` has one for every `b` (`TauCeti.exists_doobMeyer_iff_forall_restrictIcc`). The
decompositions on the different intervals need not be compatible with each other, and no uniqueness
is used: only their increments between consecutive horizons `b 0 ≤ b 1 ≤ ⋯` are kept, and these are
summed.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/StochasticIntegral/DoobMeyerClassDL.lean` by Rémy Degenne, the proofs of
`ClassDL.exists_doob_meyer_increment` and `ClassDL.doob_meyer`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] {b : ℕ → ι} {X : ∀ n, Icc ⊥ (b n) → Ω → ℝ}

/-- The increment between the horizons `b (n - 1)` and `b n` of the process `X n` on `[⊥, b n]`,
as a process on `ι`. The increment of index `0` is `X 0` itself, extended after `b 0`. -/
private def increment (X : ∀ n, Icc ⊥ (b n) → Ω → ℝ) : ℕ → ι → Ω → ℝ
  | 0 => IccExtend bot_le (X 0)
  | n + 1 => fun t ↦ IccExtend bot_le (X (n + 1)) t - IccExtend bot_le (X (n + 1)) (min (b n) t)

/-- The sum of the increments of the processes `X n`. At each time only finitely many of them are
nonzero, when the horizons `b n` are nondecreasing and cofinal. -/
private noncomputable def glue (X : ∀ n, Icc ⊥ (b n) → Ω → ℝ) (t : ι) : Ω → ℝ :=
  ∑' n, increment X n t

private theorem increment_eq_zero (hb : Monotone b) {k n : ℕ} (hkn : k < n) {t : ι}
    (ht : t ≤ b k) : increment X n t = 0 := by
  cases n with
  | zero => exact absurd hkn (Nat.not_lt_zero k)
  | succ n =>
    simp only [increment]
    rw [min_eq_right (ht.trans (hb (Nat.lt_succ_iff.1 hkn))), sub_self]

/-- Up to time `b k`, the glued process is the sum of the first `k + 1` increments. -/
private theorem glue_eq_sum (hb : Monotone b) {k : ℕ} {t : ι} (ht : t ≤ b k) :
    glue X t = (∑ n ∈ Finset.range (k + 1), increment X n) t := by
  rw [Finset.sum_apply]
  exact tsum_eq_sum fun n hn ↦ increment_eq_zero hb (by simpa [Nat.lt_succ_iff] using hn) ht

/-- If each `X n + Y n` is the restriction of `S`, the increments of `X` and `Y` sum to `S`. -/
private theorem glue_add_glue (hb : Monotone b) (hbt : Tendsto b atTop atTop) {S : ι → Ω → ℝ}
    {Y : ∀ n, Icc ⊥ (b n) → Ω → ℝ} (hS : ∀ n, (fun t : Icc ⊥ (b n) ↦ S t) = X n + Y n) :
    S = glue X + glue Y := by
  have hE (n : ℕ) (t : ι) :
      IccExtend bot_le (X n) t + IccExtend bot_le (Y n) t = S (min (b n) t) := by
    simpa [IccExtend, coe_projIcc] using (congrFun (hS n) (projIcc ⊥ (b n) bot_le t)).symm
  have hsum (k : ℕ) (t : ι) : ∑ n ∈ Finset.range (k + 1), (increment X n t + increment Y n t) =
      S (min (b k) t) := by
    induction k with
    | zero => simp only [zero_add, Finset.sum_range_one, increment, hE]
    | succ k ih =>
      have h := hE (k + 1) (min (b k) t)
      rw [← min_assoc, min_eq_right (hb k.le_succ)] at h
      rw [Finset.sum_range_succ, ih, increment, increment, sub_add_sub_comm, hE, h,
        add_sub_cancel]
  funext t
  obtain ⟨k, hk⟩ := (hbt.eventually_ge_atTop t).exists
  rw [Pi.add_apply, glue_eq_sum hb hk, glue_eq_sum hb hk, Finset.sum_apply, Finset.sum_apply,
    ← Finset.sum_add_distrib, hsum, min_eq_right hk]

private theorem martingale_glue {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ι mΩ}
    [SigmaFiniteFiltration μ ℱ] (hb : Monotone b) (hbt : Tendsto b atTop atTop)
    (hX : ∀ n, Martingale (X n) (ℱ.restrictIcc (b n)) μ) : Martingale (glue X) ℱ μ := by
  have hinc (n : ℕ) : Martingale (increment X n) ℱ μ := by
    cases n with
    | zero => exact (hX 0).IccExtend
    | succ n => exact (hX (n + 1)).IccExtend.sub ((hX (n + 1)).IccExtend.const_min (b n))
  have hsum (k : ℕ) : Martingale (∑ n ∈ Finset.range (k + 1), increment X n) ℱ μ :=
    Finset.sum_induction _ (Martingale · ℱ μ) (fun _ _ h h' ↦ h.add h') (martingale_zero ℝ ℱ μ)
      fun n _ ↦ hinc n
  refine ⟨fun t ↦ ?_, fun {s t} hst ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (hbt.eventually_ge_atTop t).exists
    rw [glue_eq_sum hb hk]
    exact (hsum k).stronglyAdapted t
  · obtain ⟨k, hk⟩ := (hbt.eventually_ge_atTop t).exists
    rw [glue_eq_sum hb hk, glue_eq_sum hb (hst.trans hk)]
    exact (hsum k).condExp_ae_eq hst

private theorem isStronglyPredictable_glue {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
    (hb : Monotone b) (hbt : Tendsto b atTop atTop)
    (hX : ∀ n, IsStronglyPredictable (ℱ.restrictIcc (b n)) (X n)) :
    IsStronglyPredictable ℱ (glue X) := by
  have hinc (n : ℕ) : IsStronglyPredictable ℱ (increment X n) := by
    cases n with
    | zero => exact (hX 0).IccExtend
    | succ n => exact (hX (n + 1)).IccExtend.sub ((hX (n + 1)).IccExtend.const_min (b n))
  have hsum (k : ℕ) : IsStronglyPredictable ℱ (∑ n ∈ Finset.range (k + 1), increment X n) :=
    Finset.sum_induction _ (IsStronglyPredictable ℱ ·) (fun _ _ h h' ↦ h.add h')
      (isStronglyPredictable_const ℱ 0) fun n _ ↦ hinc n
  refine stronglyMeasurable_of_tendsto atTop hsum (tendsto_pi_nhds.2 fun p ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hbt.eventually_ge_atTop p.1] with k hk
  exact congrFun (glue_eq_sum hb hk) p.2

private theorem isCadlag_glue [TopologicalSpace ι] [OrderTopology ι] (hb : Monotone b)
    (hbt : Tendsto b atTop atTop) (hX : ∀ n ω, IsCadlag (X n · ω)) (ω : Ω) :
    IsCadlag (glue X · ω) := by
  have hext (n : ℕ) : IsCadlag (fun t ↦ IccExtend bot_le (X n) t ω) :=
    (hX n ω).comp_monotone (monotone_projIcc bot_le) continuous_projIcc
  have hinc (n : ℕ) : IsCadlag (increment X n · ω) := by
    cases n with
    | zero => exact hext 0
    | succ n =>
      simpa only [increment, min_comm (b n)] using! (hext (n + 1)).sub
        ((hext (n + 1)).comp_min_const (b n))
  have hsum (k : ℕ) : IsCadlag ((∑ n ∈ Finset.range (k + 1), increment X n) · ω) :=
    Finset.sum_induction _ (fun Y : ι → Ω → ℝ ↦ IsCadlag (Y · ω)) (fun _ _ h h' ↦ h.add h')
      IsCadlag.const fun n _ ↦ hinc n
  refine isCadlag_iff_forall_comp_min_const.2 fun u ↦ ?_
  obtain ⟨k, hk⟩ := (hbt.eventually_ge_atTop u).exists
  simpa only [glue_eq_sum hb ((min_le_right _ u).trans hk)] using (hsum k).comp_min_const u

private theorem monotone_glue (hb : Monotone b) (hbt : Tendsto b atTop atTop)
    (hX : ∀ n ω, Monotone (X n · ω)) (ω : Ω) : Monotone (glue X · ω) := by
  have hext (n : ℕ) : Monotone (fun t ↦ IccExtend bot_le (X n) t ω) :=
    (hX n ω).comp (monotone_projIcc bot_le)
  have hinc (n : ℕ) : Monotone (increment X n · ω) := by
    cases n with
    | zero => exact hext 0
    | succ n =>
      intro s t hst
      simp only [increment, Pi.sub_apply]
      obtain hs | hs := le_total s (b n)
      · rw [min_eq_right hs, sub_self]
        exact sub_nonneg.2 (hext (n + 1) (min_le_right _ _))
      · rw [min_eq_left hs, min_eq_left (hs.trans hst)]
        exact sub_le_sub_right (hext (n + 1) hst) _
  intro s t hst
  obtain ⟨k, hk⟩ := (hbt.eventually_ge_atTop t).exists
  simp only [glue_eq_sum hb hk, glue_eq_sum hb (hst.trans hk), Finset.sum_apply]
  exact Finset.sum_le_sum fun n _ ↦ hinc n hst

/-- **Doob–Meyer decompositions are local in time.** A real process `S` is the sum of a martingale
with càdlàg paths and of a strongly predictable process with càdlàg nondecreasing paths started
from `0` if and only if, for every `b`, its restriction to `[⊥, b]` is such a sum for the restricted
filtration. The decompositions on the intervals `[⊥, b]` are not assumed to be compatible. -/
theorem exists_doobMeyer_iff_forall_restrictIcc {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [TopologicalSpace ι] [OrderTopology ι] [(atTop : Filter ι).IsCountablyGenerated]
    {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ] {S : ι → Ω → ℝ} :
    (∃ M A : ι → Ω → ℝ, S = M + A ∧ Martingale M ℱ μ ∧ (∀ ω, IsCadlag (M · ω)) ∧
        IsStronglyPredictable ℱ A ∧ (∀ ω, IsCadlag (A · ω)) ∧ (∀ ω, Monotone (A · ω)) ∧ A ⊥ = 0) ↔
      ∀ b, ∃ M A : Icc ⊥ b → Ω → ℝ, (fun t : Icc ⊥ b ↦ S t) = M + A ∧
        Martingale M (ℱ.restrictIcc b) μ ∧ (∀ ω, IsCadlag (M · ω)) ∧
        IsStronglyPredictable (ℱ.restrictIcc b) A ∧ (∀ ω, IsCadlag (A · ω)) ∧
        (∀ ω, Monotone (A · ω)) ∧ A ⊥ = 0 := by
  constructor
  · rintro ⟨M, A, rfl, hM, hMc, hA, hAc, hAm, hA0⟩ b
    have hmono : Monotone (Subtype.val : Icc ⊥ b → ι) := Subtype.val_monotone _
    exact ⟨fun t ↦ M t, fun t ↦ A t, rfl, hM.comp hmono,
      fun ω ↦ (hMc ω).comp_monotone hmono continuous_subtypeVal, hA.restrictIcc b,
      fun ω ↦ (hAc ω).comp_monotone hmono continuous_subtypeVal, fun ω ↦ (hAm ω).comp hmono,
      by simpa using hA0⟩
  · intro h
    obtain ⟨b, hb, hbt⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    choose M A hS hM hMc hA hAc hAm hA0 using fun n ↦ h (b n)
    refine ⟨glue M, glue A, glue_add_glue hb hbt hS, martingale_glue hb hbt hM,
      isCadlag_glue hb hbt hMc, isStronglyPredictable_glue hb hbt hA, isCadlag_glue hb hbt hAc,
      monotone_glue hb hbt hAm, ?_⟩
    rw [glue_eq_sum hb (k := 0) bot_le]
    simpa [increment, IccExtend] using hA0 0

end TauCeti
