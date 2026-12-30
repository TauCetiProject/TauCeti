/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Order.Floor.Semiring
import TauCeti.Order.Fin.Adjacent

/-!
# Uniform meshes and cell indexing

For a uniform mesh of step `h > 0` on a period `n h`, the intervals `[j h, j h + h]` and
`[k h, k h + h]` of two distinct steps `j ≠ k` in `{0, …, n - 1}` overlap at most at an endpoint,
even after shifting one of them by an integer multiple of the period. On each half-open cell
`[n * h, (n + 1) * h)`, the floor quotient `⌊t / h⌋₊` identifies the cell index `n`. The `N` cells
`[a + k * h, a + (k + 1) * h]`, `k < N`, cover `[a, a + N * h]`, and a point of the cell
`[x / c, (x + 1) / c]` of the mesh of step `1 / c` is within one step of both of its ends.

## Main results

* `TauCeti.add_mul_add_h_le_or_le_of_ne`: the shifted interval `[j h + m n h, j h + m n h + h]` lies
  on one side of `[k h, k h + h]`.
* `TauCeti.floor_div_eq_of_mem_Ico`: `⌊t / h⌋₊ = n` on `[n * h, (n + 1) * h)`.
* `TauCeti.exists_lt_mem_Icc_add_natCast_mul`: the cells `[a + k * h, a + (k + 1) * h]`, `k < N`,
  cover `[a, a + N * h]`.
* `TauCeti.abs_div_sub_le_one_div_of_mul_mem_Icc`: if `c * p ∈ [x, x + 1]` with `c > 0`, then `p` is
  within `1 / c` of `x / c` and of `(x + 1) / c`.
* `TauCeti.exists_code_abs_sub_lt`: coding sequences `Fin k → K` with bounded increments into
  `Fin k → ℕ` with alphabet size `⌊b / σ⌋₊ + 2` so that equal codes force coordinatewise
  agreement within `σ`.
-/

public section

namespace TauCeti

/-- Distinct steps `j ≠ k` of a uniform mesh `h = T / n` stay distinct modulo the period `n h`: the
interval `[j h + m n h, j h + m n h + h]` and `[k h, k h + h]` overlap at most at an endpoint. -/
theorem add_mul_add_h_le_or_le_of_ne {n j k : ℕ} (hj : j < n) (hk : k < n) (hjk : j ≠ k)
    {h : ℝ} (hh : 0 < h) (m : ℤ) :
    j * h + m * (n * h) + h ≤ k * h ∨ k * h + h ≤ j * h + m * (n * h) := by
  have hne : (j : ℤ) + m * n ≠ k := fun he ↦ hjk <| by
    have h0 := Int.eq_zero_of_abs_lt_dvd (m := n) (x := k - j) ⟨m, by rw [← he]; ring⟩
      (abs_sub_lt_iff.2 ⟨by omega, by omega⟩)
    omega
  rcases hne.lt_or_gt with hlt | hlt
  · left
    have : ((j : ℝ) + m * n + 1) * h ≤ k * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh.le
    linarith
  · right
    have : ((k : ℝ) + 1) * h ≤ (j + m * n) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh.le
    linarith

/-- On the half-open cell `[n * h, (n + 1) * h)` of a uniform mesh of step `h > 0`, the floor of
`t / h` equals `n`. -/
theorem floor_div_eq_of_mem_Ico {K : Type*} [DivisionSemiring K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] {h : K} (hh : 0 < h) {n : ℕ} {t : K}
    (ht : t ∈ Set.Ico ((n : K) * h) (((n + 1 : ℕ) : K) * h)) : ⌊t / h⌋₊ = n := by
  have h1 : (n : K) ≤ t / h := (le_div_iff₀ hh).mpr ht.1
  have h2 : t / h < (n : K) + 1 :=
    (div_lt_iff₀ hh).mpr (by simpa only [Nat.cast_add, Nat.cast_one] using ht.2)
  exact Nat.floor_eq_on_Ico n (t / h) ⟨h1, h2⟩

/-- **The cells cover the interval.** For `N ≠ 0`, every time of `[a, a + N * h]` lies in one of
the `N` cells `[a + k * h, a + (k + 1) * h]`, `k < N`. For `h < 0` the interval is empty, and for
`h = 0` it is the single cell `{a}`. -/
theorem exists_lt_mem_Icc_add_natCast_mul {a h t : ℝ} {N : ℕ} (hN : N ≠ 0)
    (ht : t ∈ Set.Icc a (a + N * h)) :
    ∃ k < N, t ∈ Set.Icc (a + k * h) (a + (k + 1) * h) := by
  rcases le_or_gt h 0 with hh | hh
  · have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    refine ⟨0, Nat.pos_of_ne_zero hN, by simpa using ht.1, ?_⟩
    push_cast
    nlinarith [ht.2, mul_nonneg (sub_nonneg.2 this) (neg_nonneg.2 hh)]
  have h0 : 0 ≤ (t - a) / h := div_nonneg (by linarith [ht.1]) hh.le
  have hfl := (le_div_iff₀ hh).1 (Nat.floor_le h0)
  have hfl' := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one ((t - a) / h))
  refine ⟨min ⌊(t - a) / h⌋₊ (N - 1), by omega, ?_, ?_⟩
  · have : ((min ⌊(t - a) / h⌋₊ (N - 1) : ℕ) : ℝ) ≤ ⌊(t - a) / h⌋₊ := by
      exact_mod_cast min_le_left _ _
    nlinarith
  · rcases le_total ⌊(t - a) / h⌋₊ (N - 1) with hle | hle
    · rw [min_eq_left hle]
      linarith
    · rw [min_eq_right hle, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
      exact ht.2

/-- **A point of a cell is within one step of its ends.** On the mesh of step `1 / c`, `c > 0`, a
point `p` with `c * p ∈ [x, x + 1]` lies in the cell `[x / c, (x + 1) / c]`, so it is within `1 / c`
of both ends. -/
theorem abs_div_sub_le_one_div_of_mul_mem_Icc {c x p : ℝ} (hc : 0 < c)
    (hp : c * p ∈ Set.Icc x (x + 1)) : |x / c - p| ≤ 1 / c ∧ |(x + 1) / c - p| ≤ 1 / c := by
  have key (y : ℝ) (hy : |y - c * p| ≤ 1) : |y / c - p| ≤ 1 / c := by
    rw [show y / c - p = (y - c * p) / c by field_simp, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right hy hc.le
  exact ⟨key x (abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩),
    key (x + 1) (abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩)⟩

section StepCode

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

/-- Discretized excess-increment code of a finite sequence `s : Fin k → K` relative to step `a` and
mesh size `σ`. -/
private noncomputable def stepCode {k : ℕ} (a σ : K) (s : Fin k → K) : Fin k → ℕ :=
  let q (i : Fin k) : ℕ :=
    ⌊(s i - s ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - (i.val : K) * a) / σ⌋₊
  fun i ↦ if h : 0 < i.val then q i - q ⟨i.val - 1, by omega⟩ else 0

private theorem stepCode_lt {k : ℕ} {a b σ : K} (hσ : 0 < σ) {s : Fin k → K}
    (hup : ∀ i : Fin k, ∀ h : i.val + 1 < k, s ⟨i.val + 1, h⟩ ≤ s i + a + b) (i : Fin k) :
    stepCode a σ s i < ⌊b / σ⌋₊ + 2 := by
  unfold stepCode
  dsimp only
  split_ifs with h
  · let j : Fin k := ⟨i.val - 1, by omega⟩
    have hj1 : j.val + 1 < k := by dsimp [j]; omega
    have hij : (⟨j.val + 1, hj1⟩ : Fin k) = i := by ext; dsimp [j]; omega
    have hstep := hup j hj1
    rw [hij] at hstep
    have hcast : (i.val : K) = (j.val : K) + 1 := by
      exact_mod_cast (show i.val = j.val + 1 by dsimp [j]; omega)
    have hdiv : (s i - s ⟨0, Nat.zero_lt_of_lt i.isLt⟩ - (i.val : K) * a) / σ ≤
        (s j - s ⟨0, Nat.zero_lt_of_lt j.isLt⟩ - (j.val : K) * a) / σ + b / σ := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hσ.le
      rw [hcast]
      linarith
    have hfl := (Nat.floor_mono hdiv).trans (Nat.floor_add_le_floor_add_floor_add_one _ _)
    dsimp only [j] at hfl
    omega
  · omega

private theorem abs_sub_lt_of_stepCode_eq {k : ℕ} {a σ : K} (hσ : 0 < σ) {s s' : Fin k → K}
    (h0 : ∀ i : Fin k, i.val = 0 → s i = s' i)
    (hlo : ∀ i : Fin k, ∀ h : i.val + 1 < k, s i + a ≤ s ⟨i.val + 1, h⟩)
    (hlo' : ∀ i : Fin k, ∀ h : i.val + 1 < k, s' i + a ≤ s' ⟨i.val + 1, h⟩)
    (heq : stepCode a σ s = stepCode a σ s') (i : Fin k) :
    |s i - s' i| < σ := by
  let d (t : Fin k → K) (j : Fin k) : K :=
    t j - t ⟨0, Nat.zero_lt_of_lt j.isLt⟩ - (j.val : K) * a
  have hmono {t : Fin k → K}
      (ht : ∀ j : Fin k, ∀ h : j.val + 1 < k, t j + a ≤ t ⟨j.val + 1, h⟩) :
      Monotone (d t) :=
    Fin.monotone_iff_le_mk_add_one.2 fun j hj ↦ by
      dsimp only [d]; push_cast; linarith [ht j hj]
  have hnonneg {t : Fin k → K}
      (ht : ∀ j : Fin k, ∀ h : j.val + 1 < k, t j + a ≤ t ⟨j.val + 1, h⟩) (j : Fin k) :
      0 ≤ d t j := by
    have hbase : d t ⟨0, Nat.zero_lt_of_lt j.isLt⟩ = 0 := by simp [d]
    exact hbase ▸ hmono ht (Nat.zero_le j.val)
  have hqeq (m : Fin k) : ⌊d s m / σ⌋₊ = ⌊d s' m / σ⌋₊ := by
    induction hn : m.val generalizing m with
    | zero =>
      rw [show m = ⟨0, Nat.zero_lt_of_lt m.isLt⟩ from Fin.ext hn]
      simp [d]
    | succ r ih =>
      let j : Fin k := ⟨r, by omega⟩
      have hpos : 0 < m.val := by omega
      have hcode := congrFun heq m
      simp only [stepCode, hpos, ↓reduceDIte,
        show m.val - 1 = j.val by dsimp [j]; omega, Fin.eta] at hcode
      have hle₁ : ⌊d s j / σ⌋₊ ≤ ⌊d s m / σ⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right
          (hmono hlo (show j ≤ m by exact Nat.le_of_lt (by dsimp [j]; omega))) hσ.le)
      have hle₂ : ⌊d s' j / σ⌋₊ ≤ ⌊d s' m / σ⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right
          (hmono hlo' (show j ≤ m by exact Nat.le_of_lt (by dsimp [j]; omega))) hσ.le)
      have hj := ih j rfl
      dsimp only [d] at hj hle₁ hle₂ ⊢
      omega
  have hlt := TauCeti.abs_sub_lt_one_div_of_natFloor_mul_eq (inv_pos.2 hσ)
    (hnonneg hlo i) (hnonneg hlo' i) (by simpa only [div_eq_mul_inv] using hqeq i)
  rw [one_div, inv_inv] at hlt
  have hsub : d s i - d s' i = s i - s' i := by
    dsimp only [d]
    rw [h0 ⟨0, Nat.zero_lt_of_lt i.isLt⟩ rfl]
    ring
  rwa [hsub] at hlt

/-- **Finite-mesh coding for sequences with bounded increments.** Given a mesh size `σ > 0`
and increment bounds `a` and `a + b`, sequences `s : Fin k → K` can be coded into `Fin k → ℕ`
so that:
* whenever `s (i + 1) ≤ s i + a + b` at every step, every code entry is less than `⌊b / σ⌋₊ + 2`;
* whenever two sequences with the same initial value and lower step bound `s i + a ≤ s (i + 1)`
  receive the same code, they agree within `σ` at every coordinate. -/
theorem exists_code_abs_sub_lt {k : ℕ} (a b : K) {σ : K} (hσ : 0 < σ) :
    ∃ code : (Fin k → K) → Fin k → ℕ,
      (∀ s : Fin k → K,
        (∀ i : Fin k, ∀ h : i.val + 1 < k, s ⟨i.val + 1, h⟩ ≤ s i + a + b) →
        ∀ i, code s i < ⌊b / σ⌋₊ + 2) ∧
      (∀ s s' : Fin k → K,
        (∀ i : Fin k, i.val = 0 → s i = s' i) →
        (∀ i : Fin k, ∀ h : i.val + 1 < k, s i + a ≤ s ⟨i.val + 1, h⟩) →
        (∀ i : Fin k, ∀ h : i.val + 1 < k, s' i + a ≤ s' ⟨i.val + 1, h⟩) →
        code s = code s' → ∀ i, |s i - s' i| < σ) :=
  ⟨stepCode a σ, fun _ hup ↦ stepCode_lt hσ hup,
    fun _ _ h0 hlo hlo' heq ↦ abs_sub_lt_of_stepCode_eq hσ h0 hlo hlo' heq⟩

end StepCode

end TauCeti
