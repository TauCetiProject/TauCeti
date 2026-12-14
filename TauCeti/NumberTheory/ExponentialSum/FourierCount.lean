/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.NumberTheory.ExponentialSum.NearIntegerCount
import TauCeti.Analysis.Fourier.Fejer

/-!
# Fourier bounds for near-integer counts

`TauCeti.nearIntegerCount_le_sum_norm_intervalExpSum` specializes the finite-sample bound
`Finset.card_filter_norm_lt_le_sum_norm_fourier` to an interval of integers with its exact
zero-frequency mass.
`TauCeti.nearIntegerCount_le_sum_norm_intervalExpSum_of_le_floor` gives the length-based bound
with the natural-floor frequency cutoff.
-/

public section

open Finset AddCircle

namespace TauCeti

/-- The near-integer count is bounded by the interval exponential sums of the integer multiples
of the phase, for `H > 0` and `(H - 1) * δ ≤ 1 / 8`. The zero-frequency sum equals the interval
cardinality and contributes `2 / H` times that cardinality to the bound.
See Filaseta, *Short interval results for squarefree numbers*, and the TME-EMT wiki article
on integer points near curves (art11, lines 183–186). -/
theorem nearIntegerCount_le_sum_norm_intervalExpSum (f : ℝ → ℝ) (a N : ℝ) {δ : ℝ} {H : ℕ}
    (hH : 0 < H) (hδ : ((H : ℝ) - 1) * δ ≤ 1 / 8) :
    (nearIntegerCount f a N δ : ℝ) ≤
      2 / (H : ℝ) * ‖intervalExpSum (fun _ ↦ 0) a (a + N)‖ +
        4 / (H : ℝ) * ∑ k ∈ Icc (1 : ℤ) H,
          ‖intervalExpSum (fun x ↦ (k : ℝ) * f x) a (a + N)‖ := by
  let s : Finset ℤ := Icc ⌈a⌉ ⌊a + N⌋
  let z : ℤ → UnitAddCircle := fun n ↦ (f n : ℝ)
  have hmode (k : ℤ) : ∑ n ∈ s, AddCircle.fourier k (z n) =
      intervalExpSum (fun x ↦ (k : ℝ) * f x) a (a + N) := by
    rw [intervalExpSum_def]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [AddCircle.fourier_coe_apply, expTwoPiI_def]
    push_cast
    simp only [div_one, mul_assoc]
  have hzero : (s.card : ℝ) = ‖intervalExpSum (fun _ ↦ 0) a (a + N)‖ := by
    simp only [s, intervalExpSum_const, expTwoPiI_zero, mul_one, Complex.norm_natCast, Int.card_Icc]
  have hcount : nearIntegerCount f a N δ = (s.filter fun i ↦ ‖z i‖ < δ).card := by
    simp only [nearIntegerCount_def, distInt_eq_norm, s, z]
  have hbound := s.card_filter_norm_lt_le_sum_norm_fourier z δ hH hδ
  simp_rw [hzero, hmode] at hbound
  rwa [hcount]

/-- On an interval of length `N ≥ 1`, the floor cutoff `H ≤ ⌊1 / (8 * δ)⌋₊ + 1`
gives the near-integer count bound with zero-frequency contribution at most `4 * N / H`.
This is the length-based bound in the TME-EMT wiki (art11, lines 183–186). -/
theorem nearIntegerCount_le_sum_norm_intervalExpSum_of_le_floor (f : ℝ → ℝ) (a : ℝ)
    {N δ : ℝ} {H : ℕ} (hN : 1 ≤ N) (hH : 0 < H) (hcut : H ≤ ⌊1 / (8 * δ)⌋₊ + 1) :
    (nearIntegerCount f a N δ : ℝ) ≤
      4 * N / (H : ℝ) + 4 / (H : ℝ) * ∑ k ∈ Icc (1 : ℤ) H,
        ‖intervalExpSum (fun x ↦ (k : ℝ) * f x) a (a + N)‖ := by
  have hδ : ((H : ℝ) - 1) * δ ≤ 1 / 8 := by
    have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
    by_cases hp : 0 < δ
    · have hle : ((H - 1 : ℕ) : ℝ) ≤ 1 / (8 * δ) :=
        (Nat.cast_le.mpr (by omega : H - 1 ≤ ⌊1 / (8 * δ)⌋₊)).trans
          (Nat.floor_le (by positivity))
      rw [Nat.cast_sub (by omega), Nat.cast_one, le_div_iff₀ (by positivity)] at hle
      linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hH₁) (le_of_not_gt hp)).trans
        (by positivity)
  refine (nearIntegerCount_le_sum_norm_intervalExpSum f a N hH hδ).trans ?_
  have hzero : ‖intervalExpSum (fun _ ↦ 0) a (a + N)‖ ≤ 2 * N :=
    (norm_intervalExpSum_le _ (a := a) (b := a + N) (by linarith)).trans (by linarith)
  have hmass : 2 / (H : ℝ) * (2 * N) = 4 * N / (H : ℝ) := by ring
  rw [← hmass]
  gcongr

end TauCeti
