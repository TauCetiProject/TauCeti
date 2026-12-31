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

open Set

namespace TauCeti

/-- Binary-coded offsets define a nested dyadic grid after reflecting the scale index. -/
@[simp]
theorem isDyadicOffset_randomDyadicOffset (ω : ℤ → Fin 2) :
    IsDyadicOffset (fun k ↦ randomDyadicOffset ω (-k)) := by
  rw [isDyadicOffset_iff]
  intro k
  refine ⟨(ω (-(k + 1)) : ℕ), ?_⟩
  have h := randomDyadicOffset_add_one ω (-(k + 1))
  have hk : -(k + 1) + 1 = -k := by omega
  simpa only [hk, Int.cast_natCast, mul_comm] using h

/-- The deterministic cell with binary-coded offsets is the random cell at the reflected scale,
with the same integer index. -/
@[simp]
theorem dyadicGridCell_randomDyadicOffset (ω : ℤ → Fin 2) (k j : ℤ) :
    dyadicGridCell (fun k ↦ randomDyadicOffset ω (-k)) k j = randomDyadicCell ω (-k) j := by
  simp only [dyadicGridCell_def, dyadicGridPoint_def, randomDyadicCell_def,
    Int.cast_add, Int.cast_one, mul_comm]

/-- Every compatible family of offsets at lengths `2 ^ k` has a binary code whose offsets
are precisely its half-open-cell representatives. This fixes the terminating binary expansion
at dyadic endpoints and works simultaneously at all integer scales. -/
theorem exists_randomDyadicOffset_eq_mul_fract (b : ℤ → ℝ)
    (hb : ∀ k, ∃ z : ℤ, b (k + 1) = b k + (2 : ℝ) ^ k * z) :
    ∃ ω : ℤ → Fin 2, ∀ k,
      randomDyadicOffset ω k = (2 : ℝ) ^ k * Int.fract (b k / (2 : ℝ) ^ k) := by
  let a (k : ℤ) := (2 : ℝ) ^ k * Int.fract (b k / (2 : ℝ) ^ k)
  let q (k : ℤ) := ⌊b k / (2 : ℝ) ^ k⌋
  have ha (k : ℤ) : a k ∈ Ico 0 ((2 : ℝ) ^ k) := by
    simpa only [a, mul_comm] using
      Int.fract_div_mul_self_mem_Ico ((2 : ℝ) ^ k) (b k) (by positivity)
  have hdecomp (k : ℤ) : b k = a k + (2 : ℝ) ^ k * q k := by
    simpa only [a, q, zsmul_eq_mul, mul_comm] using
      (Int.fract_div_mul_self_add_zsmul_eq ((2 : ℝ) ^ k) (b k)
        (zpow_ne_zero _ two_ne_zero)).symm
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
  rw [hω, neg_neg]
  simpa only [zsmul_eq_mul, mul_comm] using
    (Int.fract_div_mul_self_add_zsmul_eq ((2 : ℝ) ^ (-k)) (b k)
      (zpow_ne_zero _ two_ne_zero)).symm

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
