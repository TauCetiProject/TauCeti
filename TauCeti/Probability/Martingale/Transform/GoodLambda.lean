/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover

/-!
# The good-λ inequality for martingale transforms

Let `f` be a martingale on a cover (`TauCeti.MartingaleOnCover`) of a filtration `ℱ` indexed by
`ℤ`, with values in a Banach space `E`, and let `v j : Ω → E →L[𝕜] Y` be operator-valued
coefficients. A martingale transform of `f` started at time `a` is a process `g` whose increments
are `g j - g (j - 1) = v j (f j - f (j - 1))` for `a < j`.

The coefficients satisfy a **started distribution bound** with constants `α` and `η`
(`TauCeti.StartedDistributionBound`) if, for every martingale on a cover `f`, all times `k ≤ b`
and every `ℱ k`-measurable set `A` of finite measure, the transform of the differences of `f` on
`(k, b]` exceeds `α ‖f b - f k‖_∞` on at most the fraction `η` of `A`. This is the form in which a
weak-type bound for the transform enters Burkholder's good-λ method.

The main result is **Burkholder's good-λ inequality** for the maximal function
`M = max_{a ≤ j ≤ b} ‖g j‖` of such a transform
(`TauCeti.StartedDistributionBound.goodLambda`). Let `w j` be an `ℱ (j - 1)`-measurable majorant
of `‖f j - f (j - 1)‖`, let the coefficients satisfy `‖v j (f j - f (j - 1))‖ ≤ L ‖f j - f (j - 1)‖`
and the initial value `‖g a‖ ≤ L ‖f a‖`, and put
`B = max (max_{a ≤ j ≤ b} ‖f j‖) (max_{a < j ≤ b} w j)`. If the coefficients satisfy a started
distribution bound with constants `α` and `η ≠ 0`, and `1 + δ (3 α + L) ≤ θ`, then for every
`t ≥ 0`

`μ {θ t < M, B ≤ δ t} ≤ η μ {t < M}`.

Integrating over `t` (`TauCeti.eLpNorm_le_of_goodLambda`) turns this into a bound of `‖M‖_p` by a
multiple of `‖B‖_p`. The filtration need not be σ-finite and the levels need not be integrable.

## Implementation notes

On the event, let `k` be the first time with `‖g k‖ > t`. Up to that time `‖g‖ ≤ t`, and the jump at
time `k` is at most `L w k ≤ L δ t`, so `‖g k‖ ≤ t + L δ t`. The martingale `f`, started at `k`
on the `ℱ k`-measurable set `A_k` of such first crossings and stopped at the first time at which
`‖g‖ > θ t`, `‖f‖ > δ t` or the next majorant exceeds `δ t`, is a martingale on a cover
(`TauCeti.MartingaleOnCover.sum_Ioc_indicator_sub`) bounded by `3 δ t`. On the event its transform
from `k` to `b` is `g σ - g k`, where `σ` is the first time with `‖g σ‖ > θ t`, and so has norm
greater than `(θ - 1 - L δ) t ≥ 3 α δ t`. The started distribution bound then controls each first
crossing, and the sets `A_k` are disjoint and contained in `{t < M}`.

## References

* D. L. Burkholder, *Distribution function inequalities for martingales*, Ann. Probab. 1 (1973),
  19–42.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.5, 3.5.13–3.5.16, pp. 229–235.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedAddCommGroup Y] {ℱ : Filtration ℤ m}

section Pathwise

variable {G : Type*} [AddCommGroup G]

/-- Some `m ∈ [k, n]` is the first index from `k` on at which `P` fails, or `n` if `P` holds on
all of `[k, n)`. -/
private theorem exists_forall_Ico_and_not (P : ℤ → Prop) {k n : ℤ} (hkn : k ≤ n) :
    ∃ m ∈ Icc k n, (∀ i ∈ Ico k m, P i) ∧ (m < n → ¬ P m) := by
  induction hkn using Succ.rec with
  | rfl => exact ⟨k, by simp, by simp, by simp⟩
  | succ n hkn ih =>
    obtain ⟨m, hm, hPm, hmn⟩ := ih
    rw [mem_Icc] at hm
    rw [Order.succ_eq_add_one]
    by_cases hlt : m < n
    · exact ⟨m, mem_Icc.2 ⟨hm.1, by omega⟩, hPm, fun _ ↦ hmn hlt⟩
    obtain rfl : m = n := by omega
    by_cases hP : P m
    · refine ⟨m + 1, mem_Icc.2 ⟨by omega, le_rfl⟩, fun i hi ↦ ?_, by omega⟩
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 (mem_Ico.1 hi).2) with h | rfl
      · exact hPm i (mem_Ico.2 ⟨(mem_Ico.1 hi).1, h⟩)
      · exact hP
    · exact ⟨m, mem_Icc.2 ⟨hm.1, by omega⟩, hPm, fun _ ↦ hP⟩

/-- Summing the increments of `x` over `(k, n]` for as long as `P` has held at every index from
`k` on telescopes to `x m - x k`, where `m` is the first index from `k` on at which `P` fails, or
`n` if there is none. -/
private theorem sum_Ioc_ite_eq_sub (x : ℤ → G) (P : ℤ → Prop) [DecidablePred P] {k m n : ℤ}
    (hm : m ∈ Icc k n) (hP : ∀ i ∈ Ico k m, P i) (hPm : m < n → ¬ P m) :
    ∑ j ∈ Ioc k n, (if ∀ i ∈ Ico k j, P i then x j - x (j - 1) else 0) = x m - x k := by
  rw [mem_Icc] at hm
  -- For `k ≤ l ≤ n`, the partial sum up to `l` is `x (min l m) - x k`.
  suffices h : ∀ l, k ≤ l → l ≤ n →
      ∑ j ∈ Ioc k l, (if ∀ i ∈ Ico k j, P i then x j - x (j - 1) else 0) = x (min l m) - x k by
    rw [h n (hm.1.trans hm.2) le_rfl, min_eq_right hm.2]
  intro l hkl
  induction hkl using Succ.rec with
  | rfl => simp [min_eq_left hm.1]
  | succ l hkl ih =>
    intro hln
    rw [Order.succ_eq_add_one] at hln ⊢
    rw [← insert_Ioc_right_eq_Ioc_add_one hkl, sum_insert (by simp), ih (by omega),
      add_sub_cancel_right]
    by_cases hlm : l < m
    · rw [ite_eq_left fun i hi ↦ hP i (by simp only [mem_Ico] at hi ⊢; omega),
        min_eq_left (by omega : l + 1 ≤ m), min_eq_left hlm.le]
      abel
    · rw [ite_eq_right fun h ↦ hPm (by omega) (h m (mem_Ico.2 ⟨hm.1, by omega⟩)),
        min_eq_right (by omega : m ≤ l + 1), min_eq_right (by omega : m ≤ l), zero_add]

/-- If `‖x k‖ ≤ c`, `‖x i‖ ≤ c` and `W (i + 1) ≤ c` for every `i ∈ [k, m)`, and `W m` majorizes the
last increment `‖x m - x (m - 1)‖`, then `‖x m - x k‖ ≤ 3 c`. -/
private theorem norm_sub_le_three_mul {x : ℤ → E} {W : ℤ → ℝ} {k m : ℤ} {c : ℝ} (hkm : k ≤ m)
    (hk : ‖x k‖ ≤ c) (hP : ∀ i ∈ Ico k m, ‖x i‖ ≤ c ∧ W (i + 1) ≤ c)
    (hW : k < m → ‖x m - x (m - 1)‖ ≤ W m) : ‖x m - x k‖ ≤ 3 * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hk
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · simpa using hc
  obtain ⟨h₁, h₂⟩ := hP (m - 1) (mem_Ico.2 ⟨by omega, by omega⟩)
  rw [sub_add_cancel] at h₂
  have h₃ := norm_le_norm_add_norm_sub' (x m) (x (m - 1))
  have h₄ := norm_sub_le (x m) (x k)
  linarith [hW hlt]

end Pathwise

section Measurability

variable {f : ℤ → Ω → E} {g : ℤ → Ω → Y} {w : ℤ → Ω → ℝ≥0} {a b k : ℤ}

/-- The event that `‖g‖` first exceeds `s` at time `k`, at which `‖f k‖ ≤ c`, is measurable at
time `k`. -/
private theorem measurableSet_firstCrossing (hf : StronglyAdapted ℱ f)
    (hg : ∀ j ∈ Icc a b, StronglyMeasurable[ℱ j] (g j)) (hk : k ∈ Icc a b) (s c : ℝ) :
    MeasurableSet[ℱ k] {ω | s < ‖g k ω‖ ∧ (∀ i ∈ Ico a k, ‖g i ω‖ ≤ s) ∧ ‖f k ω‖ ≤ c} := by
  have hforall : {ω | ∀ i ∈ Ico a k, ‖g i ω‖ ≤ s} = ⋂ i ∈ Ico a k, {ω | ‖g i ω‖ ≤ s} := by
    ext; simp
  rw [Set.ofPred_and, Set.ofPred_and, hforall]
  refine (measurableSet_lt measurable_const (hg k hk).norm.measurable).inter
    ((Finset.measurableSet_biInter _ fun i hi ↦ ?_).inter
      (measurableSet_le (hf k).norm.measurable measurable_const))
  rw [mem_Ico] at hi
  rw [mem_Icc] at hk
  exact measurableSet_le ((hg i (mem_Icc.2 ⟨hi.1, by omega⟩)).mono
    (ℱ.mono hi.2.le)).norm.measurable measurable_const

/-- The event that, at every time `i` from `k` until before `j ≤ b`, `‖g i‖ ≤ s`, `‖f i‖ ≤ c`
and `w (i + 1) ≤ c`, is measurable at time `j - 1` when each `w (i + 1)` is predictable. -/
private theorem measurableSet_forall_Ico (hf : StronglyAdapted ℱ f)
    (hg : ∀ j ∈ Icc a b, StronglyMeasurable[ℱ j] (g j))
    (hw : ∀ j ∈ Ioc a b, StronglyMeasurable[ℱ (j - 1)] (w j)) (hak : a ≤ k) {j : ℤ}
    (hjb : j ≤ b) (s c : ℝ) :
    MeasurableSet[ℱ (j - 1)]
      {ω | ∀ i ∈ Ico k j, ‖g i ω‖ ≤ s ∧ ‖f i ω‖ ≤ c ∧ (w (i + 1) ω : ℝ) ≤ c} := by
  have hforall : {ω | ∀ i ∈ Ico k j, ‖g i ω‖ ≤ s ∧ ‖f i ω‖ ≤ c ∧ (w (i + 1) ω : ℝ) ≤ c} =
      ⋂ i ∈ Ico k j, ({ω | ‖g i ω‖ ≤ s} ∩ ({ω | ‖f i ω‖ ≤ c} ∩ {ω | (w (i + 1) ω : ℝ) ≤ c})) := by
    ext; simp
  rw [hforall]
  refine Finset.measurableSet_biInter _ fun i hi ↦ ?_
  rw [mem_Ico] at hi
  have hle : ℱ i ≤ ℱ (j - 1) := ℱ.mono (by omega)
  have hwi : StronglyMeasurable[ℱ i] (w (i + 1)) := by
    have h := hw (i + 1) (mem_Ioc.2 ⟨by omega, by omega⟩)
    rwa [add_sub_cancel_right] at h
  exact (measurableSet_le ((hg i (mem_Icc.2 ⟨by omega, by omega⟩)).mono hle).norm.measurable
    measurable_const).inter ((measurableSet_le ((hf i).mono hle).norm.measurable
      measurable_const).inter (measurableSet_le (hwi.mono hle).measurable.coe_nnreal_real
        measurable_const))

end Measurability

/-- **The crossing estimate**, along one path. Let `‖y‖` first exceed `t` at time `k ∈ [a, b]` and
exceed `θ t ≥ t` at some time of `[a, b]`, and let `m ∈ [k, b]` be such that for every `i ∈ [k, m)`
`‖y i‖ ≤ θ t`, `‖x i‖ ≤ δ t` and `W (i + 1) ≤ δ t`, and these fail together at `m` if `m < b`. If
`‖x‖ ≤ δ t` on `[a, b]`, `W ≤ δ t` on `(a, b]`, the increments of `y` on `(a, b]` are at most `L W`
and `‖y a‖ ≤ L ‖x a‖`, then `‖y m - y k‖ > θ t - t - L δ t`. -/
private theorem lt_norm_sub_of_crossing {x : ℤ → E} {y : ℤ → Y} {W : ℤ → ℝ} {a b k m : ℤ}
    {θ δ L t : ℝ} (hθ : 1 ≤ θ) (ht : 0 ≤ t) (hL : 0 ≤ L) (hk : k ∈ Icc a b) (hm : m ∈ Icc k b)
    (hcross : ∃ j ∈ Icc a b, θ * t < ‖y j‖) (hx : ∀ j ∈ Icc a b, ‖x j‖ ≤ δ * t)
    (hW : ∀ j ∈ Ioc a b, W j ≤ δ * t) (hya : ‖y a‖ ≤ L * ‖x a‖)
    (hy : ∀ j ∈ Ioc a b, ‖y j - y (j - 1)‖ ≤ L * W j)
    (hfirst : t < ‖y k‖ ∧ ∀ i ∈ Ico a k, ‖y i‖ ≤ t)
    (hP : ∀ i ∈ Ico k m, ‖y i‖ ≤ θ * t ∧ ‖x i‖ ≤ δ * t ∧ W (i + 1) ≤ δ * t)
    (hPm : m < b → ¬ (‖y m‖ ≤ θ * t ∧ ‖x m‖ ≤ δ * t ∧ W (m + 1) ≤ δ * t)) :
    θ * t - t - L * (δ * t) < ‖y m - y k‖ := by
  rw [mem_Icc] at hk hm
  -- `‖y‖` exceeds `θ t` at time `m`: before `k` it is at most `t ≤ θ t`, and on `[k, m)` at
  -- most `θ t`.
  have hym : θ * t < ‖y m‖ := by
    obtain ⟨j, hj, hyj⟩ := hcross
    rw [mem_Icc] at hj
    by_contra hle
    rcases lt_or_eq_of_le hm.2 with hlt | rfl
    · exact hPm hlt ⟨not_lt.1 hle, hx m (mem_Icc.2 ⟨by omega, by omega⟩),
        hW (m + 1) (mem_Ioc.2 ⟨by omega, by omega⟩)⟩
    rcases lt_or_ge j k with hjk | hkj
    · exact (hfirst.2 j (mem_Ico.2 ⟨hj.1, hjk⟩)).not_gt
        ((le_mul_of_one_le_left ht hθ).trans_lt hyj)
    rcases lt_or_eq_of_le hj.2 with hjm | rfl
    · exact (hP j (mem_Ico.2 ⟨hkj, hjm⟩)).1.not_gt hyj
    · exact hle hyj
  -- `‖y k‖ ≤ t + L δ t`: either `k = a`, or the jump at `k` is at most `L W k ≤ L δ t`.
  have hyk : ‖y k‖ ≤ t + L * (δ * t) := by
    rcases eq_or_lt_of_le hk.1 with hak | hak
    · rw [← hak]
      have := hx a (mem_Icc.2 ⟨le_rfl, hak ▸ hk.2⟩)
      nlinarith
    · have h₁ := norm_le_norm_add_norm_sub' (y k) (y (k - 1))
      have h₂ := hfirst.2 (k - 1) (mem_Ico.2 ⟨by omega, by omega⟩)
      have h₃ := hy k (mem_Ioc.2 ⟨hak, hk.2⟩)
      have h₄ := hW k (mem_Ioc.2 ⟨hak, hk.2⟩)
      nlinarith
  linarith [norm_sub_norm_le (y m) (y k)]

/-- The points of the good-λ event satisfy the corresponding real inequalities. -/
private theorem forall_le_of_mem_goodLambda {f : ℤ → Ω → E} {g : ℤ → Ω → Y}
    {w : ℤ → Ω → ℝ≥0} {a b : ℤ} {θ δ t : ℝ≥0} {ω : Ω}
    (h : (θ : ℝ≥0∞) * t < ⨆ j ∈ Icc a b, ‖g j ω‖ₑ ∧
      max (⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞)) ≤ δ * t) :
    (∃ j ∈ Icc a b, (θ * t : ℝ) < ‖g j ω‖) ∧ (∀ j ∈ Icc a b, ‖f j ω‖ ≤ δ * t) ∧
      ∀ j ∈ Ioc a b, (w j ω : ℝ) ≤ δ * t := by
  obtain ⟨h₁, h₂⟩ := h
  simp only [lt_iSup_iff, max_le_iff, iSup₂_le_iff] at h₁ h₂
  obtain ⟨j, hj, h₁⟩ := h₁
  refine ⟨⟨j, hj, ?_⟩, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rwa [← ENNReal.coe_mul, eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      coe_nnNorm, NNReal.coe_mul] at h₁
  · have h := h₂.1 j hj
    rwa [← ENNReal.coe_mul, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      coe_nnNorm, NNReal.coe_mul] at h
  · have h := h₂.2 j hj
    rwa [← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul] at h

section StartedStopped

variable {f : ℤ → Ω → E} {A : Set Ω} {P : ℤ → Ω → Prop} {k b : ℤ}

variable (f A P k b) in
/-- The process `f` started at time `k` on the set `A` and stopped at the first time `j` at which
`P j` fails, or at time `b`: `n ↦ ∑_{k < j ≤ n} 1_{C j} (f j - f (j - 1))`, where `C j` is the set
of points of `A` at which `P i` holds for all `k ≤ i < j`, for `j ≤ b`, and empty after `b`. -/
private noncomputable def startedStopped : ℤ → Ω → E := fun n ↦
  ∑ j ∈ Ioc k n, (if j ≤ b then A ∩ {ω | ∀ i ∈ Ico k j, P i ω} else ∅).indicator (f j - f (j - 1))

private theorem startedStopped_self : startedStopped f A P k b k = 0 := by
  simp [startedStopped]

private theorem startedStopped_of_notMem {ω : Ω} (hω : ω ∉ A) (n : ℤ) :
    startedStopped f A P k b n ω = 0 := by
  simp only [startedStopped, Finset.sum_apply]
  refine sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun h ↦ hω ?_) _
  by_cases hjb : j ≤ b
  · rw [ite_eq_left hjb] at h
    exact h.1
  · simp [hjb] at h

open scoped Classical in
/-- On `A`, up to time `b`, the event of the `j`-th summand of the started and stopped process is
the event that `P` has held since time `k`. -/
private theorem indicator_apply_of_mem {ω : Ω} (hω : ω ∈ A) {j : ℤ} (hjb : j ≤ b) :
    (if j ≤ b then A ∩ {ω | ∀ i ∈ Ico k j, P i ω} else ∅).indicator (f j - f (j - 1)) ω =
      if ∀ i ∈ Ico k j, P i ω then f j ω - f (j - 1) ω else 0 := by
  rw [ite_eq_left hjb]
  by_cases hP : ∀ i ∈ Ico k j, P i ω
  · rw [ite_eq_left hP, Set.indicator_of_mem
      (⟨hω, hP⟩ : ω ∈ A ∩ {ω | ∀ i ∈ Ico k j, P i ω}), Pi.sub_apply]
  · rw [ite_eq_right hP, Set.indicator_of_notMem
      (fun h ↦ hP h.2 : ω ∉ A ∩ {ω | ∀ i ∈ Ico k j, P i ω})]

open scoped Classical in
/-- On `A`, the increments of the started and stopped process are those of `f` for as long as `P`
has held since time `k`. -/
private theorem startedStopped_sub_sub_one {ω : Ω} (hω : ω ∈ A) {j : ℤ} (hj : j ∈ Ioc k b) :
    startedStopped f A P k b j ω - startedStopped f A P k b (j - 1) ω =
      if ∀ i ∈ Ico k j, P i ω then f j ω - f (j - 1) ω else 0 := by
  rw [mem_Ioc] at hj
  have hins : Ioc k j = insert j (Ioc k (j - 1)) := by
    ext i
    simp only [mem_Ioc, mem_insert]
    omega
  simp only [startedStopped, hins, sum_insert (by simp : j ∉ Ioc k (j - 1)), Finset.sum_apply,
    add_sub_cancel_right]
  exact indicator_apply_of_mem hω hj.2

open scoped Classical in
/-- On `A`, the started and stopped process at time `b` is `f m - f k`, where `m` is the first
time from `k` on at which `P` fails, or `b`. -/
private theorem startedStopped_eq_sub {ω : Ω} (hω : ω ∈ A) {m : ℤ} (hm : m ∈ Icc k b)
    (hP : ∀ i ∈ Ico k m, P i ω) (hPm : m < b → ¬ P m ω) :
    startedStopped f A P k b b ω = f m ω - f k ω := by
  simp only [startedStopped, Finset.sum_apply]
  rw [sum_congr rfl fun j hj ↦ indicator_apply_of_mem hω (mem_Ioc.1 hj).2]
  exact sum_Ioc_ite_eq_sub (f · ω) (P · ω) hm hP hPm

end StartedStopped

variable [NormedField 𝕜] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [NormedSpace 𝕜 Y]
  {v : ℤ → Ω → E →L[𝕜] Y}

variable (μ ℱ v) in
/-- The coefficients `v` satisfy a **started distribution bound** with constants `α` and `η` if,
for every martingale on a cover `f`, all times `k ≤ b` and every `ℱ k`-measurable set `A` of
finite measure, the points of `A` at which the transform of the differences of `f` on `(k, b]`,
`∑_{k < j ≤ b} v j (f j - f (j - 1))`, exceeds `α ‖f b - f k‖_∞` form a set of measure at most
`η μ(A)`. -/
def StartedDistributionBound (α η : ℝ≥0∞) : Prop :=
  ∀ ⦃k b : ℤ⦄, k ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
    ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ k] A → μ A < ∞ →
      μ (A ∩ {ω | α * eLpNorm (f b - f k) ∞ μ <
        ‖∑ j ∈ Ioc k b, v j ω (f j ω - f (j - 1) ω)‖ₑ}) ≤ η * μ A

/-- The defining property of a started distribution bound. -/
theorem startedDistributionBound_iff {α η : ℝ≥0∞} :
    StartedDistributionBound μ ℱ v α η ↔
      ∀ ⦃k b : ℤ⦄, k ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
        ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ k] A → μ A < ∞ →
          μ (A ∩ {ω | α * eLpNorm (f b - f k) ∞ μ <
            ‖∑ j ∈ Ioc k b, v j ω (f j ω - f (j - 1) ω)‖ₑ}) ≤ η * μ A :=
  Iff.rfl

/-- A started distribution bound persists when either constant is increased. -/
theorem StartedDistributionBound.mono {α α' η η' : ℝ≥0∞} (h : StartedDistributionBound μ ℱ v α η)
    (hα : α ≤ α') (hη : η ≤ η') : StartedDistributionBound μ ℱ v α' η' :=
  fun _ _ hkb _ hf _ hA hAμ ↦ (measure_mono (Set.inter_subset_inter_right _
    fun _ hω ↦ (mul_le_mul_left hα _).trans_lt hω)).trans
      ((h hkb hf hA hAμ).trans (mul_le_mul_left hη _))

/-- The started and stopped process is a martingale on a cover when `A` is measurable at time `k`
and the event that `P` has held on `[k, j)` is measurable at time `j - 1` for `k < j ≤ b`. -/
private theorem martingaleOnCover_startedStopped [CompleteSpace E] {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) {A : Set Ω} {P : ℤ → Ω → Prop} {k b : ℤ}
    (hA : MeasurableSet[ℱ k] A)
    (hP : ∀ j, k < j → j ≤ b → MeasurableSet[ℱ (j - 1)] {ω | ∀ i ∈ Ico k j, P i ω}) :
    MartingaleOnCover (startedStopped f A P k b) ℱ μ := by
  refine hf.sum_Ioc_indicator_sub k fun j hkj ↦ ?_
  by_cases hjb : j ≤ b
  · rw [ite_eq_left hjb]
    exact (ℱ.mono (by omega) _ hA).inter (hP j hkj hjb)
  · rw [ite_eq_right hjb]
    exact @MeasurableSet.empty _ (ℱ (j - 1))

/-- If `0 ≤ c`, `‖f k‖ ≤ c` on `A`, `P i` forces `‖f i‖ ≤ c` and `W (i + 1) ≤ c`, and `W j`
majorizes `‖f j - f (j - 1)‖` almost everywhere for `k < j ≤ b`, then the started and stopped
process is essentially bounded by `3 c` at time `b`. -/
private theorem eLpNorm_startedStopped_le {f : ℤ → Ω → E} {A : Set Ω}
    {P : ℤ → Ω → Prop} {k b : ℤ} (hF : MartingaleOnCover (startedStopped f A P k b) ℱ μ)
    (hkb : k ≤ b) {W : ℤ → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ ω ∈ A, ‖f k ω‖ ≤ c)
    (hP : ∀ i ω, P i ω → ‖f i ω‖ ≤ c ∧ W (i + 1) ω ≤ c)
    (hW : ∀ᵐ ω ∂μ, ∀ j ∈ Ioc k b, ‖f j ω - f (j - 1) ω‖ ≤ W j ω) :
    eLpNorm (startedStopped f A P k b b - startedStopped f A P k b k) ∞ μ ≤
      ENNReal.ofReal (3 * c) := by
  rw [eLpNorm_exponent_top (((hF.stronglyAdapted b).mono (ℱ.le b)).sub
    ((hF.stronglyAdapted k).mono (ℱ.le k))).aestronglyMeasurable, startedStopped_self, sub_zero]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [hW] with ω hω
  by_cases hωA : ω ∈ A
  · obtain ⟨m, hm, hPm, hmb⟩ := exists_forall_Ico_and_not (P · ω) hkb
    rw [startedStopped_eq_sub hωA hm hPm hmb]
    exact norm_sub_le_three_mul (W := (W · ω)) (mem_Icc.1 hm).1 (hA ω hωA)
      (fun i hi ↦ hP i ω (hPm i hi)) fun hkm ↦ hω m (mem_Ioc.2 ⟨hkm, (mem_Icc.1 hm).2⟩)
  · rw [startedStopped_of_notMem hωA, norm_zero]
    positivity

omit [NormedSpace ℝ E] in
/-- Almost every point satisfies the hypotheses of the good-λ inequality on the initial value and
on every increment in the window. -/
private theorem ae_increments_le {L : ℝ≥0} {a b : ℤ} {f : ℤ → Ω → E} {g : ℤ → Ω → Y}
    {w : ℤ → Ω → ℝ≥0} (hga : ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ L * ‖f a ω‖)
    (hgv : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω))
    (hvL : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖v j ω (f j ω - f (j - 1) ω)‖ ≤ L * ‖f j ω - f (j - 1) ω‖)
    (hfw : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖f j ω - f (j - 1) ω‖ₑ ≤ w j ω) :
    ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ L * ‖f a ω‖ ∧ ∀ j ∈ Ioc a b,
      g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω) ∧ ‖g j ω - g (j - 1) ω‖ ≤ L * w j ω ∧
      ‖f j ω - f (j - 1) ω‖ ≤ w j ω := by
  filter_upwards [hga, (Filter.eventually_all_finset _).2 hgv,
    (Filter.eventually_all_finset _).2 hvL, (Filter.eventually_all_finset _).2 hfw]
    with ω h₀ h₁ h₂ h₃
  refine ⟨h₀, fun j hj ↦ ?_⟩
  have h := h₃ j hj
  rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at h
  exact ⟨h₁ j hj, (h₁ j hj ▸ h₂ j hj).trans (by gcongr), h⟩

/-- **One first crossing.** On the set `A` where `‖g‖` first exceeds `t` at time `k`, with
`‖f k‖ ≤ δ t`, the part of the good-λ event has measure at most `η μ(A)`. -/
private theorem measure_inter_firstCrossing_le [CompleteSpace E] {η : ℝ≥0∞} {α δ θ L t : ℝ≥0}
    (hd : StartedDistributionBound μ ℱ v α η) (hscale : 1 + δ * (3 * α + L) ≤ θ) {a b k : ℤ}
    (hk : k ∈ Icc a b) {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {g : ℤ → Ω → Y}
    (hg : ∀ j ∈ Icc a b, StronglyMeasurable[ℱ j] (g j)) {w : ℤ → Ω → ℝ≥0}
    (hw : ∀ j ∈ Ioc a b, StronglyMeasurable[ℱ (j - 1)] (w j))
    (hgood : ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ L * ‖f a ω‖ ∧ ∀ j ∈ Ioc a b,
      g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω) ∧ ‖g j ω - g (j - 1) ω‖ ≤ L * w j ω ∧
      ‖f j ω - f (j - 1) ω‖ ≤ w j ω)
    {S : Set Ω} (hS : ∀ ω ∈ S, (∃ j ∈ Icc a b, (θ * t : ℝ) < ‖g j ω‖) ∧
      (∀ j ∈ Icc a b, ‖f j ω‖ ≤ δ * t) ∧ ∀ j ∈ Ioc a b, (w j ω : ℝ) ≤ δ * t)
    (hA : μ {ω | (t : ℝ) < ‖g k ω‖ ∧ (∀ i ∈ Ico a k, ‖g i ω‖ ≤ t) ∧ ‖f k ω‖ ≤ δ * t} ≠ ∞) :
    μ (S ∩ {ω | (t : ℝ) < ‖g k ω‖ ∧ (∀ i ∈ Ico a k, ‖g i ω‖ ≤ t) ∧ ‖f k ω‖ ≤ δ * t}) ≤
      η * μ {ω | (t : ℝ) < ‖g k ω‖ ∧ (∀ i ∈ Ico a k, ‖g i ω‖ ≤ t) ∧ ‖f k ω‖ ≤ δ * t} := by
  classical
  set A := {ω | (t : ℝ) < ‖g k ω‖ ∧ (∀ i ∈ Ico a k, ‖g i ω‖ ≤ t) ∧ ‖f k ω‖ ≤ δ * t}
  -- The process is stopped once `‖g‖ > θ t`, `‖f‖ > δ t`, or the next majorant exceeds `δ t`.
  let P : ℤ → Ω → Prop := fun i ω ↦
    ‖g i ω‖ ≤ θ * t ∧ ‖f i ω‖ ≤ δ * t ∧ (w (i + 1) ω : ℝ) ≤ δ * t
  have hk' := mem_Icc.1 hk
  have hAk : MeasurableSet[ℱ k] A := measurableSet_firstCrossing hf.stronglyAdapted hg hk _ _
  have hF := martingaleOnCover_startedStopped hf (P := P) (b := b) hAk fun j _ hjb ↦
    measurableSet_forall_Ico hf.stronglyAdapted hg hw hk'.1 hjb _ _
  have hnorm := eLpNorm_startedStopped_le hF hk'.2 (W := fun j ω ↦ (w j ω : ℝ))
    (by positivity) (fun _ hω ↦ hω.2.2) (fun _ _ h ↦ h.2)
    (hgood.mono fun _ hω j hj ↦ (hω.2 j (Ioc_subset_Ioc_left hk'.1 hj)).2.2)
  refine (measure_mono_ae (Filter.eventuallySubset_iff.2 ?_)).trans (hd hk'.2 hF hAk hA.lt_top)
  filter_upwards [hgood] with ω hω ⟨hωS, hωA⟩
  refine ⟨hωA, ?_⟩
  obtain ⟨hcross, hfS, hwS⟩ := hS ω hωS
  obtain ⟨m, hm, hPm, hmb⟩ := exists_forall_Ico_and_not (P · ω) hk'.2
  -- The transform of the started process telescopes to `g m - g k`.
  have hsum : ∑ j ∈ Ioc k b, v j ω (startedStopped f A P k b j ω -
      startedStopped f A P k b (j - 1) ω) = g m ω - g k ω := by
    calc _ = ∑ j ∈ Ioc k b, (if ∀ i ∈ Ico k j, P i ω then g j ω - g (j - 1) ω else 0) :=
          sum_congr rfl fun j hj ↦ by
            rw [startedStopped_sub_sub_one hωA hj, apply_ite (v j ω), map_zero,
              (hω.2 j (Ioc_subset_Ioc_left hk'.1 hj)).1]
            split_ifs <;> rfl
      _ = g m ω - g k ω := sum_Ioc_ite_eq_sub (g · ω) (P · ω) hm hPm hmb
  have hlt := lt_norm_sub_of_crossing (x := (f · ω)) (W := fun j ↦ (w j ω : ℝ)) (L := L)
    (by exact_mod_cast le_self_add.trans hscale) t.coe_nonneg L.coe_nonneg hk hm hcross hfS hwS
    hω.1 (fun j hj ↦ (hω.2 j hj).2.1) ⟨hωA.1, hωA.2.1⟩ hPm hmb
  have hscaleR : ((1 + δ * (3 * α + L) : ℝ≥0) : ℝ) * t ≤ θ * t :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hscale) t.coe_nonneg
  push_cast at hscaleR
  have hpos : (0 : ℝ) ≤ α * (3 * (δ * t)) := by positivity
  rw [Set.mem_ofPred_eq, hsum, ← ofReal_norm]
  calc (α : ℝ≥0∞) * eLpNorm _ ∞ μ ≤ α * ENNReal.ofReal (3 * (δ * t)) := by gcongr
    _ = ENNReal.ofReal (α * (3 * (δ * t))) := by
      rw [ENNReal.ofReal_mul α.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ < ENNReal.ofReal ‖g m ω - g k ω‖ :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- **Burkholder's good-λ inequality** for a martingale transform with a predictable majorant.
Let `f` be a martingale on a cover and let `g` be strongly adapted on `[a, b]` with increments
`g j - g (j - 1) = v j (f j - f (j - 1))` for `a < j ≤ b`, where
`‖v j (f j - f (j - 1))‖ ≤ L ‖f j - f (j - 1)‖` and `‖g a‖ ≤ L ‖f a‖`. Let `w j` be
`ℱ (j - 1)`-measurable with `‖f j - f (j - 1)‖ ≤ w j`. If the coefficients satisfy a started
distribution bound with constants `α` and `η ≠ 0`, and `1 + δ (3 α + L) ≤ θ`, then the maximal
function `M = max_{a ≤ j ≤ b} ‖g j‖` and `B = max (max_{a ≤ j ≤ b} ‖f j‖) (max_{a < j ≤ b} w j)`
satisfy `μ {θ t < M, B ≤ δ t} ≤ η μ {t < M}`. -/
theorem StartedDistributionBound.goodLambda {η : ℝ≥0∞} {α δ θ L t : ℝ≥0}
    (hd : StartedDistributionBound μ ℱ v α η) (hη : η ≠ 0) (hscale : 1 + δ * (3 * α + L) ≤ θ)
    [CompleteSpace E] {a b : ℤ} {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {g : ℤ → Ω → Y}
    (hg : ∀ j ∈ Icc a b, StronglyMeasurable[ℱ j] (g j)) (hga : ∀ᵐ ω ∂μ, ‖g a ω‖ ≤ L * ‖f a ω‖)
    (hgv : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, g j ω - g (j - 1) ω = v j ω (f j ω - f (j - 1) ω))
    (hvL : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖v j ω (f j ω - f (j - 1) ω)‖ ≤ L * ‖f j ω - f (j - 1) ω‖)
    {w : ℤ → Ω → ℝ≥0} (hw : ∀ j ∈ Ioc a b, StronglyMeasurable[ℱ (j - 1)] (w j))
    (hfw : ∀ j ∈ Ioc a b, ∀ᵐ ω ∂μ, ‖f j ω - f (j - 1) ω‖ₑ ≤ w j ω) :
    μ {ω | (θ : ℝ≥0∞) * t < ⨆ j ∈ Icc a b, ‖g j ω‖ₑ ∧
        max (⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞)) ≤ δ * t} ≤
      η * μ {ω | (t : ℝ≥0∞) < ⨆ j ∈ Icc a b, ‖g j ω‖ₑ} := by
  have hgood := ae_increments_le hga hgv hvL hfw
  set S := {ω | (θ : ℝ≥0∞) * t < ⨆ j ∈ Icc a b, ‖g j ω‖ₑ ∧
    max (⨆ j ∈ Icc a b, ‖f j ω‖ₑ) (⨆ j ∈ Ioc a b, (w j ω : ℝ≥0∞)) ≤ δ * t}
  -- `A k`: `‖g‖` first exceeds `t` at time `k`, and `‖f k‖ ≤ δ t`.
  set A : ℤ → Set Ω := fun k ↦
    {ω | (t : ℝ) < ‖g k ω‖ ∧ (∀ i ∈ Ico a k, ‖g i ω‖ ≤ t) ∧ ‖f k ω‖ ≤ δ * t}
  have hS : ∀ ω ∈ S, _ := fun ω hω ↦ forall_le_of_mem_goodLambda hω
  -- The first crossing of `t` splits the event.
  have hcover : S ⊆ ⋃ k ∈ Icc a b, S ∩ A k := by
    intro ω hω
    obtain ⟨⟨j, hj, hgj⟩, hfS, -⟩ := hS ω hω
    rw [mem_Icc] at hj
    obtain ⟨k, hk, hPk, hkj⟩ := exists_forall_Ico_and_not (fun i ↦ ‖g i ω‖ ≤ t) hj.1
    rw [mem_Icc] at hk
    have hkab : k ∈ Icc a b := mem_Icc.2 ⟨hk.1, hk.2.trans hj.2⟩
    refine Set.mem_iUnion₂.2 ⟨k, hkab, hω, ?_, hPk, hfS k hkab⟩
    rcases lt_or_eq_of_le hk.2 with hlt | rfl
    · exact lt_of_not_ge (hkj hlt)
    · exact (le_mul_of_one_le_left t.coe_nonneg
        (by exact_mod_cast le_self_add.trans hscale)).trans_lt hgj
  -- Distinct first crossing times give disjoint events.
  have hdisj : (Icc a b : Set ℤ).PairwiseDisjoint A := by
    intro k hk k' hk' hkk'
    rcases lt_or_gt_of_ne hkk' with h | h
    · exact Set.disjoint_left.2 fun ω hω hω' ↦
        (hω'.2.1 k (mem_Ico.2 ⟨(mem_Icc.1 hk).1, h⟩)).not_gt hω.1
    · exact Set.disjoint_left.2 fun ω hω hω' ↦
        (hω.2.1 k' (mem_Ico.2 ⟨(mem_Icc.1 hk').1, h⟩)).not_gt hω'.1
  have hAsub : ⋃ k ∈ Icc a b, A k ⊆ {ω | (t : ℝ≥0∞) < ⨆ j ∈ Icc a b, ‖g j ω‖ₑ} :=
    Set.iUnion₂_subset fun k hk ω hω ↦ lt_of_lt_of_le (by
      rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm]
      exact hω.1) (le_iSup₂ (f := fun j (_ : j ∈ Icc a b) ↦ ‖g j ω‖ₑ) k hk)
  calc μ S ≤ ∑ k ∈ Icc a b, μ (S ∩ A k) :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ k ∈ Icc a b, η * μ (A k) := sum_le_sum fun k hk ↦ by
      rcases eq_or_ne (μ (A k)) ∞ with hfin | hfin
      · rw [hfin, ENNReal.mul_top hη]
        exact le_top
      exact measure_inter_firstCrossing_le hd hscale hk hf hg hw hgood hS hfin
    _ = η * μ (⋃ k ∈ Icc a b, A k) := by
      rw [measure_biUnion_finset hdisj fun k hk ↦ ℱ.le k _
        (measurableSet_firstCrossing hf.stronglyAdapted hg hk _ _), mul_sum]
    _ ≤ η * μ {ω | (t : ℝ≥0∞) < ⨆ j ∈ Icc a b, ‖g j ω‖ₑ} := by gcongr

end TauCeti
