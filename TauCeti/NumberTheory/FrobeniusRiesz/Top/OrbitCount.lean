/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.NumberTheory.FrobeniusRiesz.TileGap
import Mathlib.Analysis.Complex.ExponentialBounds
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

namespace Finset

/-- If each cyclic run of `M + 1` complete tiles contains a tile meeting `s`, then there are
at most `(M + 1) * |s|` complete tiles. A tile meeting `s` supplies one distinct point, and
it can meet the test for at most `M + 1` starting tiles. -/
theorem le_mul_card_of_exists_mem_completeTile {n w M : ℕ} (s : Finset (Fin n))
    (hM : M + 1 ≤ n / w)
    (h : ∀ t : Fin (n / w), ∃ i : Fin (M + 1), ∃ j : Fin w,
      completeTileEmbedding n w (t + Fin.castLE hM i, j) ∈ s) :
    n / w ≤ (M + 1) * s.card := by
  classical
  let : NeZero (n / w) := ⟨by omega⟩
  let T := univ.filter fun t : Fin (n / w) ↦ ∃ j : Fin w, completeTileEmbedding n w (t, j) ∈ s
  have hcard : T.card ≤ s.card := by
    have ht (t : T) : ∃ j : Fin w, completeTileEmbedding n w (t, j) ∈ s :=
      (mem_filter.mp t.property).2
    choose j hj using ht
    rw [← Fintype.card_coe T, ← Fintype.card_coe s]
    exact Fintype.card_le_of_injective (fun t : T ↦ ⟨_, hj t⟩) fun t u he ↦
      Subtype.ext (congrArg Prod.fst
        ((completeTileEmbedding n w).injective (congrArg Subtype.val he)))
  calc
    n / w = ∑ _ : Fin (n / w), 1 := by simp
    _ ≤ ∑ t : Fin (n / w), (univ.filter fun i : Fin (M + 1) ↦ t + Fin.castLE hM i ∈ T).card := by
      apply sum_le_sum
      intro t _
      obtain ⟨i, j, hj⟩ := h t
      exact Nat.one_le_iff_ne_zero.mpr <| card_ne_zero.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, j, hj⟩⟩⟩
    _ = (M + 1) * T.card := by
      simpa only [card_univ, Fintype.card_fin] using
        univ.sum_card_filter_add_mem_eq_mul_card T (Fin.castLE hM)
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

end Finset

namespace TauCeti.FrobeniusRiesz

/-- Convert the bound on the number of complete tiles to a bound on the orbit length,
including the incomplete suffix. -/
private theorem le_two_mul_window_mul_card {n w M : ℕ} {s : Finset (Fin n)}
    (hM : M + 1 ≤ n / w)
    (h : ∀ t : Fin (n / w), ∃ i : Fin (M + 1), ∃ j : Fin w,
      completeTileEmbedding n w (t + Fin.castLE hM i, j) ∈ s) :
    n ≤ 2 * ((M + 1) * w) * s.card := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hM
  have hw' : w ≤ (n / w) * w := Nat.le_mul_of_pos_left w (by omega)
  calc
    n = (n / w) * w + n % w := by rw [Nat.div_add_mod' n w]
    _ ≤ (n / w) * w + (n / w) * w := by
      exact Nat.add_le_add_left ((Nat.mod_lt n (Nat.pos_of_ne_zero hw)).le.trans hw') _
    _ = 2 * w * (n / w) := by ring
    _ ≤ 2 * w * ((M + 1) * s.card) :=
      Nat.mul_le_mul_left _ (s.le_mul_card_of_exists_mem_completeTile hM h)
    _ = 2 * ((M + 1) * w) * s.card := by ring

/-- At the marked-tile search length, the rounded long-window cutoff is bounded by forty
times the window length times the sampling density. -/
private theorem topCutoff_le_forty_mul {r : ℕ} (H : ℝ) {x d : ℝ} (hx : 0 < x) :
    let M := ⌈(10 : ℝ) ^ (6 * r + 1) * H * log x⌉₊
    let G := (M + 5) * (6 * r + 1) * ⌈x ^ d⌉₊
    let N := ⌈max (6 * exp 1 * G * x ^ (-d)) (H * logb 2 x)⌉₊ + 1
    (N : ℝ) ≤ 40 * G * x ^ (-d) := by
  intro M G N
  have hu : 1 ≤ (⌈x ^ d⌉₊ : ℝ) * x ^ (-d) := by
    calc
      1 = x ^ d * x ^ (-d) := by rw [← rpow_add hx, add_neg_cancel, rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (rpow_nonneg hx.le _)
  have hmean : (M : ℝ) + 5 ≤ (G : ℝ) * x ^ (-d) := by
    dsimp only [G]
    push_cast
    rw [mul_assoc, mul_assoc ((M : ℝ) + 5)]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) hu)
  have hH : H * log x ≤ M := by
    by_cases h : 0 ≤ H * log x
    · refine le_trans ?_ (Nat.le_ceil _)
      rw [mul_assoc]
      exact le_mul_of_one_le_left h (one_le_pow₀ (by norm_num))
    · exact (le_of_not_ge h).trans (Nat.cast_nonneg _)
  have hlg : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hbase : H * logb 2 x ≤ 2 * (G : ℝ) * x ^ (-d) := by
    rw [logb, ← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < log 2)).mpr
    have hb := mul_le_mul_of_nonneg_left hlg (show 0 ≤ 2 * (G : ℝ) * x ^ (-d) by positivity)
    linarith only [hH, hmean, hb]
  have h₀ : 0 ≤ 6 * exp 1 * (G : ℝ) * x ^ (-d) := by positivity
  have h₁ : 6 * exp 1 * (G : ℝ) * x ^ (-d) ≤ 18 * G * x ^ (-d) := by
    gcongr
    linarith [exp_one_lt_three]
  have hc := Nat.ceil_lt_add_one (h₀.trans (le_max_left _ (H * logb 2 x)))
  have hm := max_le h₁ (hbase.trans (by gcongr; norm_num : 2 * (G : ℝ) * x ^ (-d) ≤ _))
  dsimp only [N]
  push_cast
  linarith only [hc, hm, hmean, Nat.cast_nonneg (α := ℝ) M]

/-- The enlarged window times the square of the rounded cutoff fits twice in an orbit of
length at least `x ^ e` when the cells grow at rate `x ^ d` with `d < e`. -/
private theorem eventually_window_mul_topCutoff_sq_le (r : ℕ) (H : ℝ) {d e : ℝ}
    (hd : 0 ≤ d) (hde : d < e) :
    ∀ᶠ x : ℝ in atTop,
      let M := ⌈(10 : ℝ) ^ (6 * r + 1) * H * log x⌉₊
      let G := (M + 5) * (6 * r + 1) * ⌈x ^ d⌉₊
      let N := ⌈max (6 * exp 1 * G * x ^ (-d)) (H * logb 2 x)⌉₊ + 1
      2 * (G : ℝ) * (N : ℝ) ^ 2 ≤ x ^ e := by
  let B := (10 : ℝ) ^ (6 * r + 1) * H
  let C := 2 * (|B| + 6) * (6 * (r : ℝ) + 1)
  let D := max (12 * exp 1 * (|B| + 6) * (6 * (r : ℝ) + 1)) (H / log 2) + 2
  have hpow : ∀ᶠ x : ℝ in atTop, 2 * C * D ^ 2 * log x ^ 3 ≤ x ^ (e - d) := by
    have h := ((isLittleO_log_rpow_rpow_atTop (3 : ℕ) (sub_pos.mpr hde)).const_mul_left
      (2 * C * D ^ 2)).eventuallyLE
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with x hx hx₀
    rw [Real.rpow_natCast, Real.norm_of_nonneg (rpow_nonneg hx₀ _)] at hx
    exact (le_abs_self _).trans hx
  filter_upwards [eventually_ge_atTop (exp 1), hpow] with x hx hpow
  intro M G N
  have hx₀ : 0 < x := (exp_pos 1).trans_le hx
  have hG : (G : ℝ) * x ^ (-d) ≤ C * log x :=
    frobeniusOrbit_tileWindow_mul_rpow_neg_le r B hx hd
  have hN : (N : ℝ) ≤ D * log x := frobeniusOrbit_topCutoff_le_log r B H hx hd
  apply (mul_le_mul_iff_of_pos_right (rpow_pos_of_pos hx₀ (-d))).mp
  calc
    2 * (G : ℝ) * (N : ℝ) ^ 2 * x ^ (-d) =
        2 * ((G : ℝ) * x ^ (-d)) * (N : ℝ) ^ 2 := by ring
    _ ≤ 2 * (C * log x) * (D * log x) ^ 2 := by
      gcongr
      exact mul_nonneg (by norm_num) ((by positivity : 0 ≤ (G : ℝ) * x ^ (-d)).trans hG)
    _ = 2 * C * D ^ 2 * log x ^ 3 := by ring
    _ ≤ x ^ (e - d) := hpow
    _ = x ^ e * x ^ (-d) := by rw [sub_eq_add_neg, rpow_add hx₀]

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
      let G := (M + 5) * w
      let N := ⌈max (6 * exp 1 * G * x ^ (-d)) (H * logb 2 x)⌉₊ + 1
      ∃ (hG : G ≤ n) (hM : M + 1 ≤ n / w), ∀ s : Finset (Fin n),
        ((∀ t : Fin (n / w), ∃ i : Fin (M + 1), ∃ j : Fin w,
          completeTileEmbedding n w (t + Fin.castLE hM i, j) ∈ s) → N ^ 2 ≤ s.card) ∧
        ((∀ a : Fin n, (univ.filter fun i : Fin G ↦ a + Fin.castLE hG i ∈ s).card ≤ N) →
          (s.card : ℝ) ≤ 40 * n * x ^ (-d)) := by
  filter_upwards [eventually_ge_atTop (exp 1), eventually_window_mul_topCutoff_sq_le r H hd hde]
    with x hx hscale'
  intro n hn w M G N
  have hscale : 2 * (G : ℝ) * (N : ℝ) ^ 2 ≤ x ^ e := by
    simpa only [M, G, w, N, mul_assoc] using hscale'
  have hx₀ : 0 < x := (exp_pos 1).trans_le hx
  have hw : 0 < w := by
    dsimp only [w]
    exact Nat.mul_pos (by omega) (Nat.ceil_pos.mpr (rpow_pos_of_pos hx₀ _))
  have hG₀ : 0 < G := Nat.mul_pos (by omega) hw
  have hsize : 2 * G * N ^ 2 ≤ n := by exact_mod_cast hscale.trans hn
  have hN₀ : 0 < N := Nat.succ_pos _
  have hG : G ≤ n := (calc
    G ≤ 2 * G := by omega
    _ ≤ 2 * G * N ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hN₀ _)).trans hsize
  have hwG : (M + 1) * w ≤ G := Nat.mul_le_mul_right w (by omega)
  have hM : M + 1 ≤ n / w := (Nat.le_div_iff_mul_le hw).mpr (hwG.trans hG)
  refine ⟨hG, hM, fun s ↦ ⟨?_, ?_⟩⟩
  · intro hgap
    have hlo : n ≤ 2 * G * s.card := (le_two_mul_window_mul_card hM hgap).trans (by gcongr)
    exact Nat.le_of_mul_le_mul_left (hsize.trans hlo) (by omega)
  · intro hwindow
    have hup : (G : ℝ) * s.card ≤ (n : ℝ) * N := by
      exact_mod_cast s.mul_card_le_of_card_filter_cyclic_window_le hG hwindow
    have hN : (N : ℝ) ≤ 40 * G * x ^ (-d) := by
      simpa only [M, G, w, N, mul_assoc] using topCutoff_le_forty_mul (r := r) (d := d) H hx₀
    apply (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hG₀)).mp
    calc
      _ ≤ (n : ℝ) * N := hup
      _ ≤ (n : ℝ) * (40 * G * x ^ (-d)) := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)
      _ = _ := by ring

end TauCeti.FrobeniusRiesz
