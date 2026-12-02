/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.NumberTheory.FrobeniusRiesz.TileGap
import TauCeti.Algebra.BigOperators.Finset.Translation
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.OrbitWindows

/-!
# Counting tops on a good Frobenius orbit

Two local tests control the total number of selected positions. Each short run of
complete tiles must contain a tile with a top, which forces a global lower bound.
The upper bound is the average of the counts over all cyclic long windows, with no
boundary loss. At the logarithmic cutoffs these give the top budget and the lower
count required by the small-prime depth estimate.

The cutoffs follow Levent Alpöge's `Formalism.MainNotions.G.TopChoiceBounds` in
[`TopChoiceBounds.lean`][alpoege-rh]. Only the occupancy consequence of marking a
tile is needed for the lower bound; the positions of the tops inside the tile are irrelevant.

[alpoege-rh]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean
-/

public section

open Finset Filter Real
open TauCeti (completeTileEmbedding)

namespace TauCeti.FrobeniusRiesz

/-- On an orbit with `n ≥ x ^ e`, cells of width `⌈x ^ d⌉` and a logarithmic search for a
nonempty tile force enough tops for the small-prime depth estimate: the total is at least
`N²`, where `N` is the rounded long-window cutoff. If every cyclic `G`-window respects that
cutoff, the total is at most `40n x ^ (-d)`. The orbit-growth exponent must exceed the
cell-growth exponent. The fit of both types of windows follows for all sufficiently large `x`. -/
theorem eventually_goodOrbit_topCount_bounds (r : ℕ) (H : ℝ) {d e : ℝ}
    (hd : 0 ≤ d) (hde : d < e) :
    ∀ᶠ x : ℝ in atTop, ∀ (n : ℕ), x ^ e ≤ (n : ℝ) →
      let w := (6 * r + 1) * ⌈x ^ d⌉₊
      let M := ⌈(10 : ℝ) ^ (6 * r + 1) * H * log x⌉₊
      let G := (M + 5) * (6 * r + 1) * ⌈x ^ d⌉₊
      let N := ⌈max (6 * exp 1 * G * x ^ (-d)) (H * logb 2 x)⌉₊ + 1
      ∃ (hG : G ≤ n) (hM : M + 1 ≤ n / w), ∀ s : Finset (Fin n),
        ((∀ t : Fin (n / w), ∃ i : Fin (M + 1), ∃ j : Fin w,
          completeTileEmbedding n w (t + Fin.castLE hM i, j) ∈ s) → N ^ 2 ≤ s.card) ∧
        ((∀ a : Fin n, (univ.filter fun i : Fin G ↦ a + Fin.castLE hG i ∈ s).card ≤ N) →
          (s.card : ℝ) ≤ 40 * n * x ^ (-d)) := by
  filter_upwards [eventually_ge_atTop (exp 1),
    eventually_frobeniusOrbit_tileWindow_mul_topCutoff_sq_le r ((10 : ℝ) ^ (6 * r + 1) * H) H
      hd hde] with x hx hscale
  intro n hn w M G N
  replace hscale : 2 * (G : ℝ) * (N : ℝ) ^ 2 ≤ x ^ e := hscale
  have hx₀ : 0 < x := (exp_pos 1).trans_le hx
  have hw : 0 < w := by
    dsimp only [w]
    exact Nat.mul_pos (by omega) (Nat.ceil_pos.mpr (rpow_pos_of_pos hx₀ _))
  have hsize : 2 * G * N ^ 2 ≤ n := by exact_mod_cast hscale.trans hn
  have hN₀ : 0 < N := Nat.succ_pos _
  have hG : G ≤ n := (calc
    G ≤ 2 * G := by omega
    _ ≤ 2 * G * N ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hN₀ _)).trans hsize
  have hwG : (M + 1) * w ≤ G := by
    dsimp only [G, w]
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hG₀ : 0 < G := (Nat.mul_pos (by omega) hw).trans_le hwG
  have hM : M + 1 ≤ n / w := (Nat.le_div_iff_mul_le hw).mpr (hwG.trans hG)
  refine ⟨hG, hM, fun s ↦ ⟨?_, ?_⟩⟩
  · intro hgap
    have hlo : n ≤ 2 * G * s.card :=
      (le_two_mul_mul_card_of_exists_mem_completeTileEmbedding s hM hgap).trans (by gcongr)
    exact Nat.le_of_mul_le_mul_left (hsize.trans hlo) (by omega)
  · intro hwindow
    have hup : (G : ℝ) * s.card ≤ (n : ℝ) * N := by
      exact_mod_cast s.mul_card_le_of_card_filter_cyclic_window_le hG hwindow
    have hN : (N : ℝ) ≤ 40 * G * x ^ (-d) := frobeniusOrbit_topCutoff_le_forty_mul r H hx₀
    apply (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hG₀)).mp
    calc
      _ ≤ (n : ℝ) * N := hup
      _ ≤ (n : ℝ) * (40 * G * x ^ (-d)) := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)
      _ = _ := by ring

end TauCeti.FrobeniusRiesz
