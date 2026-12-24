/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.RandomGrid
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Basic

/-!
# Binary coding of nested dyadic grids

Every nested dyadic grid on the real line is represented by a single two-sided sequence
of binary digits. At each scale the binary offset is the representative of the original
offset in the half-open cell starting at zero. Thus the original cells and the cells
constructed from the digits agree after an integer translation of their indices.

This converse to the construction of random grids lets deterministic grid estimates
and digit-parameterized averages refer to the same family of grids. The scale convention
for `randomDyadicOffset` is cell length `2 ^ k`, whereas `IsDyadicOffset` uses `2 ^ (-k)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.1.
-/

public noncomputable section

open Filter Set Topology

namespace TauCeti

private theorem eq_randomDyadicOffset_of_add_one (a : ℤ → ℝ) (ω : ℤ → Fin 2)
    (ha : ∀ k, a k ∈ Icc 0 ((2 : ℝ) ^ k))
    (hstep : ∀ k, a (k + 1) = a k + (2 : ℝ) ^ k * (ω k : ℕ)) (k : ℤ) :
    a k = randomDyadicOffset ω k := by
  have hdiff (n : ℕ) :
      a k - randomDyadicOffset ω k = a (k - n) - randomDyadicOffset ω (k - n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hstep (k - (n + 1 : ℕ))
      have h' := randomDyadicOffset_add_one ω (k - (n + 1 : ℕ))
      have he : k - (n + 1 : ℕ) + 1 = k - n := by omega
      rw [he] at h h'
      rw [ih, h, h']
      ring
  have hbound (n : ℕ) : |a k - randomDyadicOffset ω k| ≤
      (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ n := by
    rw [hdiff n]
    have hb := abs_sub_le_of_le_of_le (ha (k - n)).1 (ha (k - n)).2
      (randomDyadicOffset_mem_Icc ω (k - n)).1 (randomDyadicOffset_mem_Icc ω (k - n)).2
    simpa only [sub_zero, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
      div_eq_mul_inv, inv_pow] using hb
  have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul ((2 : ℝ) ^ k)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hlim (.of_forall hbound)))

/-- Every compatible family of offsets at lengths `2 ^ k` has a binary code whose offsets
are precisely its half-open-cell representatives. This fixes the terminating binary expansion
at dyadic endpoints and works simultaneously at all integer scales. -/
theorem exists_randomDyadicOffset_eq_mul_fract (b : ℤ → ℝ)
    (hb : ∀ k, ∃ z : ℤ, b (k + 1) = b k + (2 : ℝ) ^ k * z) :
    ∃ ω : ℤ → Fin 2, ∀ k,
      randomDyadicOffset ω k = (2 : ℝ) ^ k * Int.fract (b k / (2 : ℝ) ^ k) := by
  let a (k : ℤ) := (2 : ℝ) ^ k * Int.fract (b k / (2 : ℝ) ^ k)
  let q (k : ℤ) := ⌊b k / (2 : ℝ) ^ k⌋
  have ha (k : ℤ) : a k ∈ Ico 0 ((2 : ℝ) ^ k) :=
    ⟨mul_nonneg (by positivity) (Int.fract_nonneg _),
      mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)⟩
  have hdecomp (k : ℤ) : b k = a k + (2 : ℝ) ^ k * q k := by
    dsimp only [a, q]
    rw [← mul_add, Int.fract_add_floor, mul_div_cancel₀ _ (zpow_ne_zero _ two_ne_zero)]
  have hstep (k : ℤ) : ∃ ε : Fin 2,
      a (k + 1) = a k + (2 : ℝ) ^ k * (ε : ℕ) := by
    obtain ⟨z, hz⟩ := hb k
    let m : ℤ := z + q k - 2 * q (k + 1)
    have hp : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
      rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm]
    have hm : a (k + 1) = a k + (2 : ℝ) ^ k * m := by
      have hd := hdecomp k
      have hd' := hdecomp (k + 1)
      rw [hp] at hd'
      dsimp only [m]
      push_cast
      nlinarith
    have hm0 : 0 ≤ m := by
      have h : (-1 : ℝ) < m := by
        have := (ha (k + 1)).1
        have := (ha k).2
        nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]
      have : (-1 : ℤ) < m := by exact_mod_cast h
      omega
    have hm2 : m < 2 := by
      have h : (m : ℝ) < 2 := by
        have hu := (ha (k + 1)).2
        have hl := (ha k).1
        rw [hp] at hu
        nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) k]
      exact_mod_cast h
    refine ⟨⟨m.toNat, by omega⟩, ?_⟩
    have hmcast : (m.toNat : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm0
    simpa only [Fin.val_mk, hmcast] using hm
  choose ω hω using hstep
  exact ⟨ω, fun k ↦ (eq_randomDyadicOffset_of_add_one a ω
    (fun j ↦ Ico_subset_Icc_self (ha j)) hω k).symm⟩

/-- Every nested dyadic grid is represented by one binary digit sequence, modulo an integer
multiple of the cell length at each generation. The original offsets need not be bounded. -/
theorem IsDyadicOffset.exists_randomDyadicOffset {b : ℤ → ℝ} (hb : IsDyadicOffset b) :
    ∃ ω : ℤ → Fin 2, ∀ k, ∃ z : ℤ,
      b k = randomDyadicOffset ω (-k) + (z : ℝ) * (2 : ℝ) ^ (-k) := by
  have hb' (k : ℤ) : ∃ z : ℤ, b (-(k + 1)) = b (-k) + (2 : ℝ) ^ k * z := by
    obtain ⟨z, hz⟩ := (isDyadicOffset_iff b).mp hb (-k - 1)
    refine ⟨z, ?_⟩
    have h₁ : -k - 1 + 1 = -k := by omega
    have h₃ : -(k + 1) = -k - 1 := by omega
    simpa only [h₁, h₃, neg_neg, mul_comm] using hz
  obtain ⟨ω, hω⟩ := exists_randomDyadicOffset_eq_mul_fract (fun k ↦ b (-k)) hb'
  refine ⟨ω, fun k ↦ ⟨⌊b k / (2 : ℝ) ^ (-k)⌋, ?_⟩⟩
  rw [hω, neg_neg, mul_comm (⌊_⌋ : ℝ), ← mul_add, Int.fract_add_floor,
    mul_div_cancel₀ _ (zpow_ne_zero _ two_ne_zero)]

/-- The cells of any nested dyadic grid are the cells of a binary-coded grid, with their
integer indices translated independently at each generation. -/
theorem IsDyadicOffset.exists_randomDyadicCell {b : ℤ → ℝ} (hb : IsDyadicOffset b) :
    ∃ (ω : ℤ → Fin 2) (z : ℤ → ℤ), ∀ k j,
      dyadicGridCell b k j = randomDyadicCell ω (-k) (j + z k) := by
  obtain ⟨ω, hω⟩ := hb.exists_randomDyadicOffset
  choose z hz using hω
  refine ⟨ω, z, fun k j ↦ ?_⟩
  rw [dyadicGridCell_def, dyadicGridPoint_def, dyadicGridPoint_def, randomDyadicCell_def,
    hz k]
  push_cast
  congr 1 <;> ring

end TauCeti
