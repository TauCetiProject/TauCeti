/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Process.RunningMax
import TauCeti.Probability.Martingale.OnCover.Stopping

/-!
# Localizing a weak bound for martingale transforms

Let `ℱ` be a σ-finite filtration indexed by `ℤ`, let `v j : Ω → E →L[𝕜] Y` be operator-valued
coefficients, and let `0 < q < ∞`. Suppose the martingale transforms
`∑_{a < j ≤ b} v j (g j - g (j - 1))` of finite tests `g`, martingales on a cover
(`TauCeti.MartingaleOnCover`) that vanish up to time `a`, are constant from time `b` on and have
`g b ∈ L^q`, satisfy the weak-type bound from `H^q` to `L^{q, ∞}`

`‖∑_{a < j ≤ b} v j (g j - g (j - 1))‖_{q, ∞} ≤ K ‖g★‖_q`,

where `g★ = sup_{j ≤ b} ‖g j‖` is the running maximum (`TauCeti.runningMax`) and `‖·‖_{q, ∞}` is
the weak `L^q` gauge `TauCeti.eLorentzNorm · q ∞`.

Then, for every martingale on a cover `f`, all times `k ≤ b`, every `ℱ k`-measurable set `A` and
every `α ≠ 0`, the transform of the differences of `f` on `(k, b]` exceeds `α ‖f b - f k‖_∞` on at
most the fraction `(K / α) ^ q` of `A`
(`TauCeti.MartingaleOnCover.measure_inter_lt_eNorm_sum_le`):

`μ (A ∩ {α ‖f b - f k‖_∞ < ‖∑_{k < j ≤ b} v j (f j - f (j - 1))‖}) ≤ (K / α) ^ q μ(A)`.

This is the form in which a weak-type bound for a martingale transform enters Burkholder's good-λ
method, which compares the maximal function of the transform with that of the martingale.

## Implementation notes

The proof tests the weak bound on the martingale started at time `k` on `A` and stopped at
time `b`, namely `1_A (f (min n b) - f (min n k))`, a difference of two stopped processes. Its
transform is `1_A` times the transform of `f` on `(k, b]`, and by conditional contraction its
running maximum is at most `‖f b - f k‖_∞` on `A` and vanishes off `A`. Chebyshev's inequality for
weak `L^q` then gives the bound for `A` of finite measure, and an exhaustion of `A` by
`ℱ k`-measurable sets of finite measure removes that restriction. No measurability of the
coefficients is needed: the identity between the two transforms holds pointwise.

## References

* D. L. Burkholder, *Distribution function inequalities for martingales*, Ann. Probab. 1 (1973),
  19–42.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.5, pp. 229–235.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {Ω 𝕜 E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Y]
  [Semiring 𝕜] [Module 𝕜 E] [Module 𝕜 Y] {ℱ : Filtration ℤ m}

namespace MartingaleOnCover

/-- A martingale on a cover, started at time `k` on an `ℱ k`-measurable set `A` and stopped at
time `b ≥ k`, is a martingale on a cover. It is the difference of `f` stopped at `b` and `f`
stopped at the stopping time equal to `k` on `A` and to `b` off `A`. -/
private theorem indicator_sub_min {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {k b : ℤ}
    (hkb : k ≤ b) {A : Set Ω} (hA : MeasurableSet[ℱ k] A) :
    MartingaleOnCover (fun n ↦ A.indicator (f (min n b) - f (min n k))) ℱ μ := by
  classical
  -- Where a stopping time equals `t`, the stopped process samples `f` at `min n t`.
  have hval (τ : Ω → WithTop ℤ) {t : ℤ} (n : ℤ) {ω : Ω} (h : τ ω = t) :
      MeasureTheory.stoppedProcess f τ n ω = f (min n t) ω := by
    rcases le_total n t with h' | h'
    · rw [stoppedProcess_eq_of_le (h ▸ WithTop.coe_le_coe.2 h'), min_eq_left h']
    · rw [stoppedProcess_eq_of_ge (h ▸ WithTop.coe_le_coe.2 h')]
      simp [h, min_eq_right h']
  have heq : MeasureTheory.stoppedProcess f (fun _ ↦ (b : WithTop ℤ)) -
      MeasureTheory.stoppedProcess f (A.piecewise (fun _ ↦ (k : WithTop ℤ)) fun _ ↦ b) =
        fun n ↦ A.indicator (f (min n b) - f (min n k)) := by
    funext n ω
    by_cases hω : ω ∈ A
    · simp [Set.indicator_of_mem hω, hval (fun _ ↦ (b : WithTop ℤ)) (t := b) n (ω := ω) rfl,
        hval (A.piecewise (fun _ ↦ (k : WithTop ℤ)) fun _ ↦ b) (t := k) n
          (Set.piecewise_eq_of_mem A (fun _ ↦ (k : WithTop ℤ)) (fun _ ↦ (b : WithTop ℤ)) hω)]
    · simp [Set.indicator_of_notMem hω, hval (fun _ ↦ (b : WithTop ℤ)) (t := b) n (ω := ω) rfl,
        hval (A.piecewise (fun _ ↦ (k : WithTop ℤ)) fun _ ↦ b) (t := b) n
          (Set.piecewise_eq_of_notMem A (fun _ ↦ (k : WithTop ℤ)) (fun _ ↦ (b : WithTop ℤ)) hω)]
  exact heq ▸ (hf.stoppedProcess (isStoppingTime_const ℱ b)).sub
    (hf.stoppedProcess (isStoppingTime_piecewise_const hkb hA))

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The transform on `(k, b]` of `f` started at time `k` on `A` and stopped at time `b` is `1_A`
times the transform of `f` on `(k, b]`. -/
private theorem sum_indicator_sub_min (v : ℤ → Ω → E →L[𝕜] Y) (f : ℤ → Ω → E) (k b : ℤ)
    (A : Set Ω) :
    (fun ω ↦ ∑ j ∈ Ioc k b, v j ω (A.indicator (f (min j b) - f (min j k)) ω -
        A.indicator (f (min (j - 1) b) - f (min (j - 1) k)) ω)) =
      A.indicator fun ω ↦ ∑ j ∈ Ioc k b, v j ω (f j ω - f (j - 1) ω) := by
  funext ω
  by_cases hω : ω ∈ A
  · refine (sum_congr rfl fun j hj ↦ ?_).trans
      (Set.indicator_of_mem hω fun ω ↦ ∑ j ∈ Ioc k b, v j ω (f j ω - f (j - 1) ω)).symm
    rw [mem_Ioc] at hj
    simp only [Set.indicator_of_mem hω, Pi.sub_apply, min_eq_left hj.2,
      min_eq_left (show j - 1 ≤ b by omega), min_eq_right (show k ≤ j - 1 by omega),
      min_eq_right hj.1.le, sub_sub_sub_cancel_right]
  · simp [Set.indicator_of_notMem hω]

variable [SigmaFiniteFiltration μ ℱ]

/-- On a σ-finite filtration, every level of `f` started at time `k` on `A` and stopped at time
`b` is almost everywhere bounded by `‖f b - f k‖_∞`, by conditional contraction at `p = ∞`. -/
private theorem ae_eNorm_indicator_sub_min_le {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    {k b : ℤ} (hkb : k ≤ b) {A : Set Ω} (hA : MeasurableSet[ℱ k] A) :
    ∀ᵐ ω ∂μ, ∀ n, ‖A.indicator (f (min n b) - f (min n k)) ω‖ₑ ≤ eLpNorm (f b - f k) ∞ μ := by
  refine ae_all_iff.2 fun n ↦ (ae_le_eLpNormEssSup (μ := μ)).mono fun ω hω ↦
    hω.trans (eLpNormEssSup_le_eLpNorm_top.trans ?_)
  have hle : eLpNorm (A.indicator (f (min n b) - f (min n k))) ∞ μ ≤
      eLpNorm (A.indicator (f b - f k)) ∞ μ := by
    simpa [min_assoc, min_eq_right hkb] using
      (hf.indicator_sub_min hkb hA).eLpNorm_le (min_le_right n b) (p := ∞) le_top
  exact hle.trans (eLpNorm_indicator_le _ (ℱ.le k _ hA).nullMeasurableSet)

/-- On a σ-finite filtration, the running maximum up to time `b` of `f` started at time `k` on `A`
and stopped at time `b` has `L^q` norm at most `‖f b - f k‖_∞ μ(A) ^ (1 / q)`: it is at most
`‖f b - f k‖_∞` on `A` and vanishes off `A`. -/
private theorem eLpNorm_runningMax_indicator_sub_min_le {f : ℤ → Ω → E}
    (hf : MartingaleOnCover f ℱ μ) {k b : ℤ} (hkb : k ≤ b) {A : Set Ω}
    (hA : MeasurableSet[ℱ k] A) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) :
    eLpNorm (runningMax (fun n ↦ A.indicator (f (min n b) - f (min n k))) b) q μ ≤
      eLpNorm (f b - f k) ∞ μ * μ A ^ (1 / q.toReal) := by
  set M := eLpNorm (f b - f k) ∞ μ
  have hmeas := (measurable_runningMax (hf.indicator_sub_min hkb hA).stronglyAdapted b).mono
    (ℱ.le b) le_rfl
  calc _ ≤ eLpNorm (A.indicator fun _ ↦ M) q μ := by
          refine eLpNorm_mono_eNorm_ae hmeas.aestronglyMeasurable
            ((hf.ae_eNorm_indicator_sub_min_le hkb hA).mono fun ω hω ↦ ?_)
          rw [eNorm_eq_self, eNorm_eq_self]
          by_cases hωA : ω ∈ A
          · simpa [Set.indicator_of_mem hωA] using fun j _ ↦ hω j
          · rw [Set.indicator_of_notMem hωA]
            exact runningMax_le_iff.2 fun j _ ↦ by simp [Set.indicator_of_notMem hωA]
    _ = M * μ A ^ (1 / q.toReal) := by
          rw [eLpNorm_indicator_const (ℱ.le k _ hA).nullMeasurableSet hq0 hq, eNorm_eq_self]

/-- The localized estimate for a set `A` of finite measure. -/
private theorem measure_inter_lt_eNorm_sum_le_of_lt_top {v : ℤ → Ω → E →L[𝕜] Y}
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) {K : ℝ≥0∞}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = 0) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (g j ω - g (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax g b) q μ)
    {α : ℝ≥0∞} (hα : α ≠ 0) {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {k b : ℤ}
    (hkb : k ≤ b) {A : Set Ω} (hA : MeasurableSet[ℱ k] A) (hAμ : μ A < ∞) :
    μ (A ∩ {ω | α * eLpNorm (f b - f k) ∞ μ <
        ‖∑ j ∈ Ioc k b, v j ω (f j ω - f (j - 1) ω)‖ₑ}) ≤ (K / α) ^ q.toReal * μ A := by
  set M := eLpNorm (f b - f k) ∞ μ
  set S : Ω → Y := fun ω ↦ ∑ j ∈ Ioc k b, v j ω (f j ω - f (j - 1) ω)
  -- If `α M = ∞`, the event is empty.
  by_cases hαM : α * M = ∞
  · simp [hαM]
  have hM : M ≠ ∞ := fun h ↦ hαM (by rw [h, ENNReal.mul_top hα])
  -- Test the weak bound on `f` started at time `k` on `A` and stopped at time `b`, whose transform
  -- is `1_A S` and whose running maximum is controlled by `M`.
  set g : ℤ → Ω → E := fun n ↦ A.indicator (f (min n b) - f (min n k))
  have hT : (fun ω ↦ ∑ j ∈ Ioc k b, v j ω (g j ω - g (j - 1) ω)) = A.indicator S :=
    sum_indicator_sub_min v f k b A
  have hmax := hf.eLpNorm_runningMax_indicator_sub_min_le hkb hA hq0 hq
  have hw : eLorentzNorm (A.indicator S) q ∞ μ ≤ K * (M * μ A ^ (1 / q.toReal)) := by
    refine hT ▸ (hK hkb (hf.indicator_sub_min hkb hA) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      ?_).trans (by gcongr)
    · funext ω
      simp [min_eq_left (hj.trans hkb), min_eq_left hj]
    · simp [min_eq_right hj, min_eq_right (hkb.trans hj), min_eq_right hkb]
    · refine memLp_iff.2 (lt_of_le_of_lt ?_ (hmax.trans_lt (ENNReal.mul_lt_top hM.lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hAμ.ne))))
      exact eLpNorm_mono_eNorm
        (((hf.indicator_sub_min hkb hA).stronglyAdapted b).mono (ℱ.le b)).aestronglyMeasurable
        fun ω ↦ (eNorm_le_runningMax (f := g) le_rfl).trans_eq (eNorm_eq_self _).symm
  -- The event is the set where `1_A S` exceeds `α M`.
  have hset : A ∩ {ω | α * M < ‖S ω‖ₑ} = {ω | α * M < ‖A.indicator S ω‖ₑ} := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [hset]
  by_cases hM0 : M = 0
  · -- If `M = 0` the test vanishes almost everywhere, and so does its transform `1_A S`.
    have h0 : ∀ᵐ ω ∂μ, A.indicator S ω = 0 :=
      (hf.ae_eNorm_indicator_sub_min_le hkb hA).mono fun ω hω ↦ by
        have hg0 (n : ℤ) : g n ω = 0 := eNorm_eq_zero.1 (le_antisymm (hM0 ▸ hω n) zero_le)
        simp [← congrFun hT ω, hg0]
    have hnull : μ {ω | α * M < ‖A.indicator S ω‖ₑ} = 0 :=
      measure_mono_null (by
        intro ω (hω : α * M < ‖A.indicator S ω‖ₑ) (h : A.indicator S ω = 0)
        simp [h] at hω) (ae_iff.1 h0)
    exact hnull ▸ zero_le
  -- Otherwise apply Chebyshev's inequality for weak `L^q` at the height `α M`.
  have hαM0 : α * M ≠ 0 := mul_ne_zero hα hM0
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  calc μ {ω | α * M < ‖A.indicator S ω‖ₑ}
      ≤ (eLorentzNorm (A.indicator S) q ∞ μ / (α * M)) ^ q.toReal :=
        measure_gt_le_eLorentzNorm_top_div_rpow hq0 hq hαM0 hαM
    _ ≤ (K * (M * μ A ^ (1 / q.toReal)) / (α * M)) ^ q.toReal := by gcongr
    _ = (K / α) ^ q.toReal * μ A := by
        rw [mul_left_comm, mul_comm α, ENNReal.mul_div_mul_left _ _ hM0 hM,
          ENNReal.mul_div_right_comm, ENNReal.mul_rpow_of_nonneg _ _ hq'.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq'.ne', ENNReal.rpow_one]

/-- **Localizing a weak bound for martingale transforms.** Let `0 < q < ∞` and suppose that the
transforms `∑_{a < j ≤ b} v j (g j - g (j - 1))` of all martingales on a cover `g` that vanish up to
time `a`, are constant from time `b` on and have `g b ∈ L^q` satisfy the weak-type bound
`‖∑_{a < j ≤ b} v j (g j - g (j - 1))‖_{q, ∞} ≤ K ‖g★‖_q`, where `g★` is the running maximum up to
time `b`. Then for every martingale on a cover `f`, all times `k ≤ b`, every `ℱ k`-measurable set
`A` and every `α ≠ 0`, the transform of the differences of `f` on `(k, b]` exceeds
`α ‖f b - f k‖_∞` on a part of `A` of measure at most `(K / α) ^ q μ(A)`. -/
theorem measure_inter_lt_eNorm_sum_le {v : ℤ → Ω → E →L[𝕜] Y} {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) {K : ℝ≥0∞}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = 0) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (g j ω - g (j - 1) ω)) q ∞ μ ≤
        K * eLpNorm (runningMax g b) q μ)
    {α : ℝ≥0∞} (hα : α ≠ 0) {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {k b : ℤ}
    (hkb : k ≤ b) {A : Set Ω} (hA : MeasurableSet[ℱ k] A) :
    μ (A ∩ {ω | α * eLpNorm (f b - f k) ∞ μ <
        ‖∑ j ∈ Ioc k b, v j ω (f j ω - f (j - 1) ω)‖ₑ}) ≤ (K / α) ^ q.toReal * μ A := by
  -- Exhaust `A` by the `ℱ k`-measurable sets `A ∩ Sₙ` of finite measure, where `Sₙ` are the
  -- spanning sets of the σ-finite measure `μ.trim (ℱ.le k)`.
  set ν := μ.trim (ℱ.le k)
  set B := {ω | α * eLpNorm (f b - f k) ∞ μ < ‖∑ j ∈ Ioc k b, v j ω (f j ω - f (j - 1) ω)‖ₑ}
  have hS (n : ℕ) : MeasurableSet[ℱ k] (A ∩ spanningSets ν n) :=
    hA.inter (measurableSet_spanningSets ν n)
  have hmono : Monotone fun n ↦ A ∩ spanningSets ν n :=
    fun _ _ hmn ↦ Set.inter_subset_inter_right A (monotone_spanningSets ν hmn)
  have hunion : ⋃ n, A ∩ spanningSets ν n = A := by
    rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
  have hfin (n : ℕ) : μ (A ∩ spanningSets ν n) < ∞ := by
    refine (measure_mono Set.inter_subset_right).trans_lt ?_
    rw [← trim_measurableSet_eq (ℱ.le k) (measurableSet_spanningSets ν n)]
    exact measure_spanningSets_lt_top ν n
  calc μ (A ∩ B)
      = μ (⋃ n, A ∩ spanningSets ν n ∩ B) := by rw [← Set.iUnion_inter, hunion]
    _ = ⨆ n, μ (A ∩ spanningSets ν n ∩ B) := (hmono.inter monotone_const).measure_iUnion
    _ ≤ ⨆ n, (K / α) ^ q.toReal * μ (A ∩ spanningSets ν n) :=
        iSup_mono fun n ↦ measure_inter_lt_eNorm_sum_le_of_lt_top hq0 hq hK hα hf hkb (hS n)
          (hfin n)
    _ = (K / α) ^ q.toReal * μ A := by
        rw [← ENNReal.mul_iSup, ← hmono.measure_iUnion, hunion]

end MartingaleOnCover

end TauCeti
