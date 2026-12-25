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
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.RestrictIcc
import TauCeti.Probability.Process.StochasticInterval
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
`[⊥, b]` has one for every `b` (`TauCeti.exists_doob_meyer_iff_forall_restrictIcc`), when the
measure is σ-finite relative to the filtration and the time set has a countable cofinal sequence of
times, that is, `atTop` is countably generated. The decompositions on the different
intervals need not be compatible with each other, and no uniqueness is used: only their increments
between consecutive horizons `b 0 ≤ b 1 ≤ ⋯` are kept, and these are summed.

The same holds for the decompositions `S = M + A` where the nondecreasing process `A` is not
required to be predictable (`TauCeti.exists_martingale_monotone_sub_iff_forall_restrictIcc`).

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

/-- A property of processes that passes to differences and to processes frozen at a fixed date
passes from the extended processes to their increments. -/
private theorem increment_induction {P : (ι → Ω → ℝ) → Prop}
    (hsub : ∀ {Y Z}, P Y → P Z → P (Y - Z)) (hmin : ∀ {Y} w, P Y → P fun t ↦ Y (min w t))
    (hX : ∀ n, P (IccExtend bot_le (X n))) : ∀ n, P (increment X n)
  | 0 => hX 0
  | n + 1 => hsub (hX (n + 1)) (hmin (b n) (hX (n + 1)))

/-- A property of processes that moreover passes to sums passes to the finite sums of increments. -/
private theorem sum_increment_induction {P : (ι → Ω → ℝ) → Prop} (hzero : P 0)
    (hadd : ∀ {Y Z}, P Y → P Z → P (Y + Z)) (hsub : ∀ {Y Z}, P Y → P Z → P (Y - Z))
    (hmin : ∀ {Y} w, P Y → P fun t ↦ Y (min w t)) (hX : ∀ n, P (IccExtend bot_le (X n))) (k : ℕ) :
    P (∑ n ∈ Finset.range k, increment X n) :=
  Finset.sum_induction _ P (fun _ _ ↦ hadd) hzero fun n _ ↦ increment_induction hsub hmin hX n

/-- The sum of the increments of the processes `X n`. At each time only finitely many of them are
nonzero, when the horizons `b n` are nondecreasing and cofinal. -/
private noncomputable def glue (X : ∀ n, Icc ⊥ (b n) → Ω → ℝ) (t : ι) (ω : Ω) : ℝ :=
  ∑' n, increment X n t ω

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
  funext ω
  rw [Finset.sum_apply, Finset.sum_apply]
  exact tsum_eq_sum fun n hn ↦
    congrFun (increment_eq_zero hb (by simpa [Nat.lt_succ_iff] using hn) ht) ω

/-- If each `X n + Y n` is the restriction of `S`, the increments of `X` and `Y` sum to `S`. -/
private theorem glue_add_glue (hb : Monotone b) (hbt : Tendsto b atTop atTop) {S : ι → Ω → ℝ}
    {Y : ∀ n, Icc ⊥ (b n) → Ω → ℝ} (hS : ∀ n, (fun t : Icc ⊥ (b n) ↦ S t) = X n + Y n) :
    S = glue X + glue Y := by
  have hE (n : ℕ) (t : ι) :
      IccExtend bot_le (X n) t + IccExtend bot_le (Y n) t = S (min (b n) t) := by
    simpa [IccExtend_apply] using
      (congrFun (hS n) ⟨min (b n) t, bot_le, min_le_left _ _⟩).symm
  have hsum (k : ℕ) (t : ι) : ∑ n ∈ Finset.range (k + 1), (increment X n t + increment Y n t) =
      S (min (b k) t) := by
    rw [Finset.eq_sum_range_sub' (fun n ↦ S (min (b n) t)) k]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    cases n with
    | zero => simp only [increment, hE, ite_true]
    | succ n =>
      have hmin : min (b (n + 1)) (min (b n) t) = min (b n) t :=
        min_eq_right ((min_le_left _ _).trans (hb n.le_succ))
      simp only [increment, sub_add_sub_comm, hE, hmin, n.succ_ne_zero, ite_false,
        Nat.add_sub_cancel]
  funext t
  obtain ⟨k, hk⟩ := (hbt.eventually_ge_atTop t).exists
  simp only [Pi.add_apply, glue_eq_sum hb hk, Finset.sum_apply]
  rw [← Finset.sum_add_distrib, hsum, min_eq_right hk]

private theorem martingale_glue {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ι mΩ}
    [SigmaFiniteFiltration μ ℱ] (hb : Monotone b) (hbt : Tendsto b atTop atTop)
    (hX : ∀ n, Martingale (X n) (ℱ.restrictIcc (b n)) μ) : Martingale (glue X) ℱ μ := by
  have hsum (k : ℕ) : Martingale (∑ n ∈ Finset.range (k + 1), increment X n) ℱ μ :=
    sum_increment_induction (P := (Martingale · ℱ μ)) (martingale_zero ℝ ℱ μ) .add .sub
      (fun w h ↦ h.const_min w) (fun n ↦ (hX n).IccExtend) _
  refine ⟨fun t ↦ ?_, fun {s t} hst ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (hbt.eventually_ge_atTop t).exists
    rw [glue_eq_sum hb hk]
    exact (hsum k).stronglyAdapted t
  · obtain ⟨k, hk⟩ := (hbt.eventually_ge_atTop t).exists
    rw [glue_eq_sum hb hk, glue_eq_sum hb (hst.trans hk)]
    exact (hsum k).condExp_ae_eq hst

private theorem isStronglyPredictable_glue {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
    (hX : ∀ n, IsStronglyPredictable (ℱ.restrictIcc (b n)) (X n)) :
    IsStronglyPredictable ℱ (glue X) := by
  have hinc : ∀ n, IsStronglyPredictable ℱ (increment X n) :=
    increment_induction .sub (fun w h ↦ by
      -- freezing at the date `w` is stopping at the constant time `w`
      convert h.stoppedProcess (isStoppingTime_const ℱ w) using 1
      ext t ω
      simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopD_coe, min_comm w])
      fun n ↦ (hX n).IccExtend
  -- `IsStronglyPredictable` is by definition strong measurability of the uncurried process, and the
  -- uncurried `glue X` is by definition the pointwise sum of the uncurried increments.
  let : MeasurableSpace (ι × Ω) := ℱ.predictable
  exact StronglyMeasurable.tsum hinc

private theorem isCadlag_glue [TopologicalSpace ι] [OrderClosedTopology ι] (hb : Monotone b)
    (hbt : Tendsto b atTop atTop) (hX : ∀ n ω, IsCadlag (X n · ω)) (ω : Ω) :
    IsCadlag (glue X · ω) := by
  have hsum (k : ℕ) : IsCadlag ((∑ n ∈ Finset.range (k + 1), increment X n) · ω) :=
    sum_increment_induction (P := fun Y ↦ IsCadlag (Y · ω)) IsCadlag.const .add .sub
      (fun w h ↦ by simpa only [min_comm w] using h.comp_min_const w)
      (fun n ↦ by
        simpa only [IccExtend, Function.comp_def] using (hX n ω).IccExtend bot_le) _
  refine isCadlag_of_forall_exists_eqOn_Iic fun u ↦ ?_
  obtain ⟨k, hk⟩ := (hbt.eventually_ge_atTop u).exists
  exact ⟨_, hsum k, fun t ht ↦ congrFun (glue_eq_sum hb (ht.trans hk)) ω⟩

private theorem monotone_glue (hb : Monotone b) (hbt : Tendsto b atTop atTop)
    (hX : ∀ n ω, Monotone (X n · ω)) (ω : Ω) : Monotone (glue X · ω) := by
  have hext (n : ℕ) : Monotone (fun t ↦ IccExtend bot_le (X n) t ω) := by
    simpa only [IccExtend, Function.comp_def] using (hX n ω).IccExtend bot_le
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

/-- **Doob–Meyer decompositions are local in time.** Suppose that the time set has a countable
cofinal sequence of times (`atTop` is countably generated) and that the measure is σ-finite relative
to the filtration. A real process `S` is the sum of a martingale
with càdlàg paths and of a strongly predictable process with càdlàg nondecreasing paths started
from `0` if and only if, for every `b`, its restriction to `[⊥, b]` is such a sum for the restricted
filtration. The decompositions on the intervals `[⊥, b]` are not assumed to be compatible. -/
theorem exists_doob_meyer_iff_forall_restrictIcc {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [TopologicalSpace ι] [OrderClosedTopology ι] [(atTop : Filter ι).IsCountablyGenerated]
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
      isCadlag_glue hb hbt hMc, isStronglyPredictable_glue hA, isCadlag_glue hb hbt hAc,
      monotone_glue hb hbt hAm, ?_⟩
    rw [glue_eq_sum hb (k := 0) bot_le]
    simpa [increment, IccExtend_left] using hA0 0

/-- **Splitting off a martingale with nondecreasing remainder is local in time.** Suppose that the
time set has a countable cofinal sequence of times (`atTop` is countably generated) and that the
measure is σ-finite relative to the filtration. For a real process `S` there is a martingale `M`
with càdlàg paths and `M ⊥ = S ⊥` such that all paths of `S - M` are nondecreasing if and only if,
for every `b`, there is one for the restriction of `S` to `[⊥, b]` and the restricted filtration.
The martingales on the intervals `[⊥, b]` are not assumed to be compatible.

In contrast with `TauCeti.exists_doob_meyer_iff_forall_restrictIcc`, nothing is said here about the
predictability of `S - M`, and such a martingale `M` is not unique in general. -/
theorem exists_martingale_monotone_sub_iff_forall_restrictIcc {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [TopologicalSpace ι] [OrderClosedTopology ι]
    [(atTop : Filter ι).IsCountablyGenerated] {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ]
    {S : ι → Ω → ℝ} :
    (∃ M : ι → Ω → ℝ, Martingale M ℱ μ ∧ (∀ ω, IsCadlag (M · ω)) ∧ M ⊥ = S ⊥ ∧
        ∀ ω, Monotone fun t ↦ S t ω - M t ω) ↔
      ∀ b, ∃ M : Icc ⊥ b → Ω → ℝ, Martingale M (ℱ.restrictIcc b) μ ∧ (∀ ω, IsCadlag (M · ω)) ∧
        M ⊥ = S ⊥ ∧ ∀ ω, Monotone fun t : Icc ⊥ b ↦ S t ω - M t ω := by
  constructor
  · rintro ⟨M, hM, hMc, hM0, hMS⟩ b
    have hmono : Monotone (Subtype.val : Icc ⊥ b → ι) := Subtype.val_monotone _
    exact ⟨fun t ↦ M t, hM.comp hmono,
      fun ω ↦ (hMc ω).comp_monotone hmono continuous_subtypeVal, by simpa using hM0,
      fun ω ↦ (hMS ω).comp hmono⟩
  · intro h
    obtain ⟨b, hb, hbt⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    choose M hM hMc hM0 hMS using fun n ↦ h (b n)
    let A (n : ℕ) (t : Icc ⊥ (b n)) (ω : Ω) : ℝ := S t ω - M n t ω
    have hS : S = glue M + glue A := glue_add_glue hb hbt fun n ↦ by ext; simp [A]
    refine ⟨glue M, martingale_glue hb hbt hM, isCadlag_glue hb hbt hMc, ?_, ?_⟩
    · rw [glue_eq_sum hb (k := 0) bot_le]
      simpa [increment, IccExtend_left] using hM0 0
    · intro ω
      have hA (t : ι) : S t ω - glue M t ω = glue A t ω :=
        sub_eq_of_eq_add' (congrFun (congrFun hS t) ω)
      simpa only [hA] using monotone_glue (X := A) hb hbt hMS ω

end TauCeti
