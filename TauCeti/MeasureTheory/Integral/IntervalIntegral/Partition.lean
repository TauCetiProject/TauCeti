/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval integrals over partitions

`Monotone.integral_eq_sum_add` splits the integral of an interval-integrable function
at an initial segment of a nondecreasing sequence of knots. The sum uses the indices of the
original partition.

`TauCeti.intervalIntegral.sum_integral_le_of_nonneg` bounds the sum of the integrals of a
nonnegative function over ordered nonoverlapping subintervals `[a i, b i]` of `[c, T]` by the
integral over `[c, T]`.

`TauCeti.intervalIntegral.sum_integral_le_add_mul_of_neg_le` extends this to a function bounded
below by `-M` a.e. on `(c, T]` with respect to Lebesgue measure, adding `M` times the omitted
length `(T - c) - ∑ i, (b i - a i)`.
-/

public section

open Finset MeasureTheory TauCeti

/-- For nondecreasing knots `t` and `τ ≥ tᵢ`, split the integral of an interval-integrable
function on `[t₀, τ]` into the complete cells before `i` and the integral from `tᵢ` to `τ`.
The endpoint can lie beyond the last knot. -/
theorem Monotone.integral_eq_sum_add {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : Monotone t) {i : Fin N}
    {τ : ℝ} (hτ : t i.castSucc ≤ τ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {μ : Measure ℝ} (hf : IntervalIntegrable f μ (t 0) τ) :
    ∫ s in t 0..τ, f s ∂μ =
      (∑ k ∈ univ.filter (· < i), ∫ s in t k.castSucc..t k.succ, f s ∂μ) +
        ∫ s in t i.castSucc..τ, f s ∂μ := by
  have hi := Set.mem_uIcc_of_le (ht (Fin.zero_le _)) hτ
  let u (k : Fin (i.val + 1)) := t (k.castLE (Nat.succ_le_succ i.isLt.le))
  have hu (k : Fin (i.val + 1)) : u k ∈ Set.uIcc (t 0) τ := by
    refine Set.mem_uIcc_of_le (ht (Fin.zero_le _)) ((ht ?_).trans hτ)
    simpa only [Fin.le_def, Fin.val_castLE, Fin.val_castSucc] using Nat.le_of_lt_succ k.isLt
  have hprev := intervalIntegral.sum_integral_adjacent_intervals_fin u fun k ↦
    hf.mono_set (Set.uIcc_subset_uIcc (hu k.castSucc) (hu k.succ))
  have hzero : u 0 = t 0 := by simp [u]
  have hlast : u (Fin.last i.val) = t i.castSucc := congrArg t (Fin.ext (by simp))
  rw [hzero, hlast] at hprev
  simp only [Fin.lt_def, ← prefixSum_def, prefixSum_eq_sum_castLE i.isLt.le]
  -- Casting the two endpoints of each prefix cell into the full mesh commutes with
  -- `castSucc` and `succ`: the underlying indices are still k and k + 1.
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (Set.uIcc_subset_uIcc_left hi)) (hf.mono_set (Set.uIcc_subset_uIcc_right hi)),
    ← hprev]
  simp [u]

/-- The sum of the integrals of a nonnegative function over ordered nonoverlapping subintervals
`[a i, b i]` of `[c, T]` is at most the integral over `[c, T]`. -/
theorem TauCeti.intervalIntegral.sum_integral_le_of_nonneg {μ : Measure ℝ} {f : ℝ → ℝ}
    {c T : ℝ} (hcT : c ≤ T) (hf : 0 ≤ᵐ[μ.restrict (Set.Ioc c T)] f)
    (hfi : IntervalIntegrable f μ c T) {k : ℕ} {a b : Fin k → ℝ}
    (ha0 : ∀ i : Fin k, i.val = 0 → c ≤ a i) (hab : ∀ i : Fin k, a i ≤ b i)
    (hstep : ∀ (i : Fin k) (hi : i.val + 1 < k), b i ≤ a ⟨i.val + 1, hi⟩)
    (hbT : ∀ i : Fin k, i.val + 1 = k → b i ≤ T) :
    ∑ i : Fin k, ∫ u in a i..b i, f u ∂μ ≤ ∫ u in c..T, f u ∂μ := by
  rcases k with _ | m
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [_root_.intervalIntegral.integral_of_le hcT]
    exact MeasureTheory.setIntegral_nonneg_of_ae_restrict hf
  let τ : Fin (m + 2) → ℝ := Fin.snoc a T
  have hb_succ (i : Fin (m + 1)) : b i ≤ τ i.succ := by
    by_cases hi : i.val + 1 < m + 1
    · have heq : i.succ = (⟨i.val + 1, hi⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
      rw [heq]
      simpa only [τ, Fin.snoc_castSucc] using hstep i hi
    · have heq : i.succ = Fin.last (m + 1) := Fin.ext (by simp; omega)
      rw [heq]
      simpa only [τ, Fin.snoc_last] using hbT i (by omega)
  have hτ : Monotone τ := Fin.monotone_iff_le_succ.2 fun i ↦ by
    simpa only [τ, Fin.snoc_castSucc] using (hab i).trans (hb_succ i)
  have hτ0 : τ 0 = a 0 := Fin.snoc_castSucc (α := fun _ ↦ ℝ) T a 0
  have hτlast : τ (Fin.last (m + 1)) = T := Fin.snoc_last (α := fun _ ↦ ℝ) T a
  have hcτ0 : c ≤ τ 0 := hτ0 ▸ ha0 0 rfl
  have hint (i : Fin (m + 1)) : IntervalIntegrable f μ (τ i.castSucc) (τ i.succ) :=
    hfi.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le (hcτ0.trans (hτ (Fin.zero_le _)))
        ((hτ (Fin.le_last _)).trans hτlast.le))
      (Set.mem_uIcc_of_le (hcτ0.trans (hτ (Fin.zero_le _)))
        ((hτ (Fin.le_last _)).trans hτlast.le)))
  calc ∑ i : Fin (m + 1), ∫ u in a i..b i, f u ∂μ
      ≤ ∑ i : Fin (m + 1), ∫ u in τ i.castSucc..τ i.succ, f u ∂μ :=
        Finset.sum_le_sum fun i _ ↦ by
          have hsub : Set.Ioc (τ i.castSucc) (τ i.succ) ⊆ Set.Ioc c T :=
            Set.Ioc_subset_Ioc (hcτ0.trans (hτ (Fin.zero_le _)))
              ((hτ (Fin.le_last _)).trans hτlast.le)
          exact _root_.intervalIntegral.integral_mono_interval
            (by simp only [τ, Fin.snoc_castSucc, le_rfl]) (hab i) (hb_succ i)
            (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hsub le_rfl) hf) (hint i)
    _ = ∫ u in τ 0..τ (Fin.last (m + 1)), f u ∂μ :=
        TauCeti.intervalIntegral.sum_integral_adjacent_intervals_fin τ hint
    _ ≤ ∫ u in c..T, f u ∂μ := by
        rw [hτlast]
        exact _root_.intervalIntegral.integral_mono_interval hcτ0
          (hτlast ▸ hτ (Fin.zero_le (Fin.last (m + 1)))) le_rfl hf hfi

/-- For a function bounded below by `-M` a.e. on `(c, T]`, the sum of its integrals over ordered
nonoverlapping subintervals `[a i, b i]` of `[c, T]` is at most the integral over `[c, T]` plus `M`
times the omitted length `(T - c) - ∑ i, (b i - a i)`. -/
theorem TauCeti.intervalIntegral.sum_integral_le_add_mul_of_neg_le {f : ℝ → ℝ}
    {c T M : ℝ} (hcT : c ≤ T) (hf : ∀ᵐ u ∂volume.restrict (Set.Ioc c T), -M ≤ f u)
    (hfi : IntervalIntegrable f volume c T) {k : ℕ} {a b : Fin k → ℝ}
    (ha0 : ∀ i : Fin k, i.val = 0 → c ≤ a i) (hab : ∀ i : Fin k, a i ≤ b i)
    (hstep : ∀ (i : Fin k) (hi : i.val + 1 < k), b i ≤ a ⟨i.val + 1, hi⟩)
    (hbT : ∀ i : Fin k, i.val + 1 = k → b i ≤ T) :
    ∑ i : Fin k, ∫ u in a i..b i, f u ≤
      (∫ u in c..T, f u) + ((T - c) - ∑ i : Fin k, (b i - a i)) * M := by
  have hfi_i (i : Fin k) : IntervalIntegrable f volume (a i) (b i) := by
    rcases k with _ | m
    · exact i.elim0
    have ha_mono : Monotone a := Fin.monotone_iff_le_succ.2 fun j ↦
      (hab j.castSucc).trans (hstep j.castSucc j.succ.isLt)
    have hb_mono : Monotone b := Fin.monotone_iff_le_succ.2 fun j ↦
      (hstep j.castSucc j.succ.isLt).trans (hab j.succ)
    have hca : c ≤ a i := (ha0 0 rfl).trans (ha_mono (Fin.zero_le i))
    have hbT' : b i ≤ T := (hb_mono (Fin.le_last i)).trans (hbT (Fin.last m) rfl)
    exact hfi.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le hca ((hab i).trans hbT'))
      (Set.mem_uIcc_of_le (hca.trans (hab i)) hbT'))
  have hsum := sum_integral_le_of_nonneg (μ := volume) (f := fun u ↦ f u + M) hcT
    (hf.mono fun _ hu ↦ neg_le_iff_add_nonneg.1 hu)
    (hfi.add intervalIntegrable_const) ha0 hab hstep hbT
  have hadd (i : Fin k) :
      ∫ u in a i..b i, (f u + M) = (∫ u in a i..b i, f u) + (b i - a i) * M := by
    rw [_root_.intervalIntegral.integral_add (hfi_i i) intervalIntegrable_const,
      _root_.intervalIntegral.integral_const, smul_eq_mul]
  simp only [hadd, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  rw [_root_.intervalIntegral.integral_add hfi intervalIntegrable_const,
    _root_.intervalIntegral.integral_const, smul_eq_mul] at hsum
  linarith
