/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.CurveAction.Basic
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.Algebra.Order.Interval.Set.Ring
import TauCeti.Analysis.SpecialFunctions.Hat

/-!
# Polygonal interpolation on a uniform grid and its action

Given points `x 0, x 1, …, x N` of a real vector space and the uniform grid `t_k = a + k * h`
with step `h > 0`, the *polygonal interpolation* `TauCeti.polygonalInterpolation a h N x` is the
curve that passes through `x k` at time `t_k` and is affine on each cell `[t_k, t_(k+1)]`. It is
written as the sum `∑ k ≤ N, φ ((t - t_k) / h) • x k` against the hat function
`φ s = max 0 (1 - |s|)`. It depends continuously on the points and on the time jointly when
addition and real scalar multiplication are continuous.

In a real seminormed space, on the cell `[t_k, t_(k+1)]` the curve moves at the constant speed
`‖x (k + 1) - x k‖ / h`, so its `p`-action over `[a, a + N * h]`, for every real `p`, is the
discrete action

`∑ k < N, edist (x k) (x (k + 1)) ^ p * ENNReal.ofReal h ^ (1 - p)`

of the points, with powers in `ℝ≥0∞`. For `1 ≤ p`, Hölder's inequality on each cell bounds the
discrete action of the samples of an absolutely continuous curve at the grid times by the action
of the curve (`TauCeti.sum_edist_rpow_mul_rpow_one_sub_le_curveAction`). The facts
about the interpolation are stated for every curve agreeing with the interpolation on
`[a, a + N * h]`, such as its restriction to that interval extended by constants. Interpolating
the points of a law on sequences turns it into a law on paths whose expected action is the
expected discrete action; this is how laws of random curves are built from couplings at finitely
many times, in the superposition principle for absolutely continuous curves of probability
measures.

## Main definitions

* `TauCeti.polygonalInterpolation a h N x`: the polygonal interpolation of `x 0, …, x N` on the
  grid `a + k * h`.

## Main results

* `TauCeti.exists_lt_mem_Icc_add_natCast_mul`: the cells `[a + k * h, a + (k + 1) * h]`, `k < N`,
  cover `[a, a + N * h]`.
* `TauCeti.polygonalInterpolation_eq_of_mem_Icc`: the affine formula on each cell, and
  `TauCeti.polygonalInterpolation_eq_of_le`, `TauCeti.polygonalInterpolation_eq_of_add_mul_le`:
  before `a` and after `a + N * h` only the hat function of `x 0`, respectively `x N`, remains.
* `TauCeti.polygonalInterpolation_apply_grid`: the interpolation passes through `x k` at time
  `a + k * h`.
* `TauCeti.map_polygonalInterpolation`, `TauCeti.polygonalInterpolation_zero`,
  `TauCeti.polygonalInterpolation_add`, `TauCeti.polygonalInterpolation_neg`,
  `TauCeti.polygonalInterpolation_sub`, `TauCeti.polygonalInterpolation_smul`: linearity in the
  points.
* `TauCeti.continuous_polygonalInterpolation`: joint continuity in the points and the time.
* `TauCeti.norm_max_zero_one_sub_abs_div_smul_le`: the hat weights do not increase norms.
* `TauCeti.norm_polygonalInterpolation_le`, `TauCeti.norm_polygonalInterpolation_sub_le`: a bound
  on the points bounds the interpolation everywhere, and a bound `L` on consecutive differences
  makes it Lipschitz with constant `L / h` on `[a, a + N * h]`.
* `TauCeti.exists_continuousMap_IccExtend_eqOn_polygonalInterpolation`: the polygonal paths
  through sequences are the values of a continuous map into `C(Icc a b, E)`.
* `TauCeti.isPolygonalOnInterval_of_eqOn_polygonalInterpolation`: the interpolation is polygonal
  on `[a, a + N * h]`, hence absolutely continuous in a normed space.
* `TauCeti.curveAction_eq_sum_edist_rpow_mul_rpow_one_sub_of_eqOn_polygonalInterpolation`: its
  `p`-action is the discrete action of the points.

## References

* S. Lisini, *Characterization of absolutely continuous curves in Wasserstein spaces*, Calc. Var.
  Partial Differential Equations 28 (2007), 85--120, proof of Theorem 5.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

namespace TauCeti

variable {E : Type*} {a h t : ℝ} {N k : ℕ}

section Module

variable [AddCommGroup E] [Module ℝ E] {x : ℕ → E}

/-- The *polygonal interpolation* of the points `x 0, …, x N` on the uniform grid `a + k * h`,
defined for every real `h` as the sum of the `x k` against the hat functions
`max 0 (1 - |t - (a + k * h)| / h)`. For a step `h > 0`, it is the curve taking the value `x k` at
time `a + k * h` and affine between consecutive grid times, and outside `[a, a + N * h]` it decays
to `0` within one step. -/
def polygonalInterpolation (a h : ℝ) (N : ℕ) (x : ℕ → E) (t : ℝ) : E :=
  ∑ k ∈ Finset.range (N + 1), max 0 (1 - |t - (a + k * h)| / h) • x k

/-- The defining formula of the polygonal interpolation, as a sum against hat functions. -/
theorem polygonalInterpolation_def (a h : ℝ) (N : ℕ) (x : ℕ → E) (t : ℝ) :
    polygonalInterpolation a h N x t =
      ∑ k ∈ Finset.range (N + 1), max 0 (1 - |t - (a + k * h)| / h) • x k :=
  (rfl)

/-- The polygonal interpolation commutes with linear maps applied to the points. -/
@[simp]
theorem map_polygonalInterpolation {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (a h : ℝ) (N : ℕ) (x : ℕ → E) (t : ℝ) :
    L (polygonalInterpolation a h N x t) = polygonalInterpolation a h N (fun k ↦ L (x k)) t := by
  simp only [polygonalInterpolation_def, map_sum, map_smul]

/-- The polygonal interpolation of a difference of point sequences is the difference of their
interpolations. -/
@[simp]
theorem polygonalInterpolation_sub (a h : ℝ) (N : ℕ) (x y : ℕ → E) (t : ℝ) :
    polygonalInterpolation a h N (x - y) t =
      polygonalInterpolation a h N x t - polygonalInterpolation a h N y t := by
  simp only [polygonalInterpolation_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

/-- The polygonal interpolation of the zero sequence is zero. -/
@[simp]
theorem polygonalInterpolation_zero (a h : ℝ) (N : ℕ) (t : ℝ) :
    polygonalInterpolation a h N (0 : ℕ → E) t = 0 := by
  simp only [polygonalInterpolation_def, Pi.zero_apply, smul_zero, Finset.sum_const_zero]

/-- The polygonal interpolation of a sum of point sequences is the sum of their
interpolations. -/
@[simp]
theorem polygonalInterpolation_add (a h : ℝ) (N : ℕ) (x y : ℕ → E) (t : ℝ) :
    polygonalInterpolation a h N (x + y) t =
      polygonalInterpolation a h N x t + polygonalInterpolation a h N y t := by
  simp only [polygonalInterpolation_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The polygonal interpolation of the negated points is the negated interpolation. -/
@[simp]
theorem polygonalInterpolation_neg (a h : ℝ) (N : ℕ) (x : ℕ → E) (t : ℝ) :
    polygonalInterpolation a h N (-x) t = -polygonalInterpolation a h N x t := by
  simp only [polygonalInterpolation_def, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

/-- The polygonal interpolation of the points scaled by `c` is the interpolation scaled by
`c`. -/
@[simp]
theorem polygonalInterpolation_smul (a h : ℝ) (N : ℕ) (c : ℝ) (x : ℕ → E) (t : ℝ) :
    polygonalInterpolation a h N (c • x) t = c • polygonalInterpolation a h N x t := by
  simp only [polygonalInterpolation_def, Pi.smul_apply, Finset.smul_sum, smul_comm c]

/-- **The affine formula on a cell.** On `[a + k * h, a + (k + 1) * h]`, for `k < N`, the
polygonal interpolation is the affine segment from `x k` to `x (k + 1)`. -/
theorem polygonalInterpolation_eq_of_mem_Icc (x : ℕ → E) (hh : 0 < h) (hk : k < N)
    (ht : t ∈ Icc (a + k * h) (a + (k + 1) * h)) :
    polygonalInterpolation a h N x t = x k + ((t - (a + k * h)) / h) • (x (k + 1) - x k) := by
  obtain ⟨ht₁, ht₂⟩ := ht
  rw [polygonalInterpolation_def, Finset.sum_eq_add k (k + 1) (by omega) ?_
    (fun h' ↦ absurd (Finset.mem_range.2 (by omega)) h')
    (fun h' ↦ absurd (Finset.mem_range.2 (by omega)) h')]
  · -- The two hat functions of the cell are the barycentric coordinates of `t`.
    have hk : max 0 (1 - |t - (a + k * h)| / h) = 1 - (t - (a + k * h)) / h := by
      rw [abs_of_nonneg (by linarith), max_eq_right]
      rw [sub_nonneg, div_le_one hh]
      linarith
    have hk' : max 0 (1 - |t - (a + ↑(k + 1) * h)| / h) = (t - (a + k * h)) / h := by
      push_cast
      rw [abs_of_nonpos (by linarith), max_eq_right]
      · field_simp
        ring
      · rw [sub_nonneg, div_le_one hh]
        linarith
    rw [hk, hk', sub_smul, one_smul, smul_sub]
    abel
  · -- Every other hat function vanishes on the cell.
    intro j _ hj
    rw [max_zero_one_sub_abs_div_eq_zero_of_le hh, zero_smul]
    rcases lt_or_gt_of_ne hj.1 with hjk | hjk
    · have hcast : ((j : ℝ) + 1) * h ≤ k * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hh.le
      exact le_abs.2 (Or.inl (by linarith))
    · have hkj : k + 2 ≤ j := by omega
      have hcast : ((k : ℝ) + 2) * h ≤ j * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hkj) hh.le
      exact le_abs.2 (Or.inr (by linarith))

/-- **The interpolation passes through the points.** At the grid time `a + k * h`, for `k ≤ N`,
the polygonal interpolation takes the value `x k`. -/
@[simp]
theorem polygonalInterpolation_apply_grid (x : ℕ → E) (hh : 0 < h) (hk : k ≤ N) :
    polygonalInterpolation a h N x (a + k * h) = x k := by
  rw [polygonalInterpolation_def, Finset.sum_eq_single k
    (fun j _ hj ↦ ?_) (fun h' ↦ absurd (Finset.mem_range.2 (by omega)) h')]
  · simp
  · rw [max_zero_one_sub_abs_div_eq_zero_of_le hh, zero_smul]
    have hkj : 1 ≤ |(k : ℝ) - j| := by
      rcases lt_or_gt_of_ne hj with hjk | hjk
      · rw [abs_of_nonneg (by simp [hjk.le])]
        have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
        linarith
      · rw [abs_of_nonpos (by simp [hjk.le])]
        have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
        linarith
    have hdiff : a + k * h - (a + j * h) = (k - j) * h := by ring
    calc h = 1 * h := (one_mul h).symm
      _ ≤ |(k : ℝ) - j| * h := mul_le_mul_of_nonneg_right hkj hh.le
      _ = |a + k * h - (a + j * h)| := by rw [hdiff, abs_mul, abs_of_pos hh]

/-- The polygonal interpolation is jointly continuous in the points and the time. -/
@[fun_prop]
theorem continuous_polygonalInterpolation [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] (a h : ℝ) (N : ℕ) :
    Continuous fun q : (ℕ → E) × ℝ ↦ polygonalInterpolation a h N q.1 q.2 := by
  simp_rw [polygonalInterpolation_def]
  fun_prop

/-- **The interpolation is polygonal.** For `N ≠ 0` and `h > 0`, a curve that agrees with a
polygonal interpolation on `[a, a + N * h]` is polygonal there, with vertices at the grid times.
In a normed space this also implies absolute continuity. -/
theorem isPolygonalOnInterval_of_eqOn_polygonalInterpolation {f : ℝ → E} (hN : N ≠ 0)
    (hh : 0 < h) (hf : EqOn f (polygonalInterpolation a h N x) (Icc a (a + N * h))) :
    IsPolygonalOnInterval f a (a + N * h) := by
  have hgrid {k : ℕ} (hk : k ≤ N) : f (a + k * h) = x k := by
    rw [hf (add_natCast_mul_mem_Icc a hh.le hk), polygonalInterpolation_apply_grid x hh hk]
  refine ⟨N, Nat.pos_of_ne_zero hN, fun i ↦ a + (i : ℕ) * h, fun i j hij ↦ ?_, by simp, by simp,
    fun i t ht ↦ ?_⟩
  · have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right this hh) a
  · simp only [Fin.val_castSucc, Fin.val_succ] at ht ⊢
    push_cast at ht
    have hi : (i : ℕ) < N := i.isLt
    rw [hgrid hi.le, hgrid hi, hf (Icc_add_mul_subset_Icc_add_mul hi ht),
      polygonalInterpolation_eq_of_mem_Icc x hh hi ht]
    push_cast
    congr 2
    ring

/-- The polygonal paths through sequences of points, defined on `[a, b]` where
`a + N * h = b`, depend continuously on the sequence: they are the values of a continuous map
`C(ℕ → E, C(Icc a b, E))`. -/
theorem exists_continuousMap_IccExtend_eqOn_polygonalInterpolation [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {b : ℝ} (hab : a ≤ b) (N : ℕ) (hNh : a + N * h = b) :
    ∃ Φ : C(ℕ → E, C(Icc a b, E)),
      ∀ x : ℕ → E, EqOn (IccExtend hab (Φ x)) (polygonalInterpolation a h N x)
        (Icc a (a + N * h)) := by
  have hc : Continuous fun q : (ℕ → E) × Icc a b ↦ polygonalInterpolation a h N q.1 q.2 := by
    fun_prop
  refine ⟨ContinuousMap.curry ⟨_, hc⟩, fun x t ht ↦ ?_⟩
  rw [hNh] at ht
  rw [IccExtend_of_mem hab _ ht, ContinuousMap.curry_apply, ContinuousMap.coe_mk]

/-- **The cells cover the interval.** For `N ≠ 0`, every time of `[a, a + N * h]` lies in one of
the `N` cells `[a + k * h, a + (k + 1) * h]`, `k < N`. For `h < 0` the interval is empty, and for
`h = 0` it is the single cell `{a}`. -/
theorem exists_lt_mem_Icc_add_natCast_mul (hN : N ≠ 0) (ht : t ∈ Icc a (a + N * h)) :
    ∃ k < N, t ∈ Icc (a + k * h) (a + (k + 1) * h) := by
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

/-- **Before the first grid time.** For `t ≤ a` only the hat function of the first point is
nonzero: the interpolation is `x 0` scaled by `max 0 (1 - |t - a| / h)`, which decreases from `1`
at `a` to `0` at `a - h`. -/
theorem polygonalInterpolation_eq_of_le (x : ℕ → E) (hh : 0 < h) (ht : t ≤ a) :
    polygonalInterpolation a h N x t = max 0 (1 - |t - a| / h) • x 0 := by
  rw [polygonalInterpolation_def, Finset.sum_eq_single 0 (fun k _ hk ↦ ?_) (by simp)]
  · simp
  · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    rw [max_zero_one_sub_abs_div_eq_zero_of_le hh (le_abs.2 (Or.inr (by nlinarith))), zero_smul]

/-- **After the last grid time.** For `t ≥ a + N * h` only the hat function of the last point is
nonzero: the interpolation is `x N` scaled by `max 0 (1 - |t - (a + N * h)| / h)`, which decreases
from `1` at `a + N * h` to `0` at `a + (N + 1) * h`. -/
theorem polygonalInterpolation_eq_of_add_mul_le (x : ℕ → E) (hh : 0 < h)
    (ht : a + N * h ≤ t) :
    polygonalInterpolation a h N x t = max 0 (1 - |t - (a + N * h)| / h) • x N := by
  rw [polygonalInterpolation_def, Finset.sum_eq_single N (fun k hk hkN ↦ ?_) (by simp)]
  have : (k : ℝ) + 1 ≤ N := by
    exact_mod_cast (by have := Finset.mem_range.1 hk; omega : k + 1 ≤ N)
  rw [max_zero_one_sub_abs_div_eq_zero_of_le hh (le_abs.2 (Or.inl (by nlinarith))), zero_smul]

end Module

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : ℕ → E} {s C L : ℝ}

/-- **Hat weights do not increase norms.** For `h ≥ 0` the hat weight `max 0 (1 - |s| / h)` of
the interpolation lies in `[0, 1]`, so scaling by it does not increase the norm. -/
theorem norm_max_zero_one_sub_abs_div_smul_le (hh : 0 ≤ h) (s : ℝ) (y : E) :
    ‖max 0 (1 - |s| / h) • y‖ ≤ ‖y‖ := by
  rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
  exact mul_le_of_le_one_left (norm_nonneg y)
    (max_le zero_le_one (by linarith [div_nonneg (abs_nonneg s) hh]))

/-- **A bound on the points bounds the interpolation.** For a step `h > 0`, the polygonal
interpolation is at every time a combination of the points with nonnegative weights of sum at
most one, so a bound on `‖x k‖` for `k ≤ N` bounds it everywhere. -/
theorem norm_polygonalInterpolation_le (hh : 0 < h) (hx : ∀ k ≤ N, ‖x k‖ ≤ C) (t : ℝ) :
    ‖polygonalInterpolation a h N x t‖ ≤ C := by
  rcases lt_or_ge t a with hta | hta
  · rw [polygonalInterpolation_eq_of_le x hh hta.le]
    exact (norm_max_zero_one_sub_abs_div_smul_le hh.le _ _).trans (hx 0 N.zero_le)
  rcases le_or_gt (a + N * h) t with htb | htb
  · rw [polygonalInterpolation_eq_of_add_mul_le x hh htb]
    exact (norm_max_zero_one_sub_abs_div_smul_le hh.le _ _).trans (hx N le_rfl)
  obtain ⟨k, hk, hkt⟩ := exists_lt_mem_Icc_add_natCast_mul (by rintro rfl; simp at htb; linarith)
    ⟨hta, htb.le⟩
  have hθ : 0 ≤ (t - (a + k * h)) / h := div_nonneg (by linarith [hkt.1]) hh.le
  have hθ' : (t - (a + k * h)) / h ≤ 1 := (div_le_one hh).2 (by linarith [hkt.2])
  have hconv (u v : E) (θ : ℝ) : u + θ • (v - u) = (1 - θ) • u + θ • v := by module
  rw [polygonalInterpolation_eq_of_mem_Icc x hh hk hkt, hconv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ]
  nlinarith [mul_le_mul_of_nonneg_left (hx k hk.le) (by linarith : (0 : ℝ) ≤ 1 - _),
    mul_le_mul_of_nonneg_left (hx (k + 1) hk) hθ]

/-- On a single cell the interpolation is affine with slope `(x (k + 1) - x k) / h`. -/
private lemma norm_polygonalInterpolation_sub_le_of_mem_Icc (hh : 0 < h) (hk : k < N)
    (hL : ‖x (k + 1) - x k‖ ≤ L) (hs : s ∈ Icc (a + k * h) (a + (k + 1) * h))
    (ht : t ∈ Icc (a + k * h) (a + (k + 1) * h)) :
    ‖polygonalInterpolation a h N x t - polygonalInterpolation a h N x s‖ ≤ L / h * |t - s| := by
  have hdiff : x k + ((t - (a + k * h)) / h) • (x (k + 1) - x k) -
      (x k + ((s - (a + k * h)) / h) • (x (k + 1) - x k)) = ((t - s) / h) • (x (k + 1) - x k) := by
    module
  rw [polygonalInterpolation_eq_of_mem_Icc x hh hk ht,
    polygonalInterpolation_eq_of_mem_Icc x hh hk hs, hdiff, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos hh, div_mul_comm]
  gcongr

/-- The Lipschitz bound between a time of the cell `k` and a later time of the cell `k + d`, by
induction on `d` through the grid times in between. -/
private lemma norm_polygonalInterpolation_sub_le_of_le (hh : 0 < h)
    (hx : ∀ k < N, ‖x (k + 1) - x k‖ ≤ L) (d : ℕ) :
    ∀ k, k + d < N → ∀ s ∈ Icc (a + k * h) (a + (k + 1) * h),
      ∀ t ∈ Icc (a + (k + d : ℕ) * h) (a + ((k + d : ℕ) + 1) * h),
      ‖polygonalInterpolation a h N x t - polygonalInterpolation a h N x s‖ ≤ L / h * |t - s| := by
  induction d with
  | zero => exact fun k hk s hs t ht ↦
      norm_polygonalInterpolation_sub_le_of_mem_Icc hh (by omega) (hx k (by omega)) hs ht
  | succ d ih =>
    intro k hk s hs t ht
    have hp : a + ((k + 1 : ℕ) : ℝ) * h ∈
        Icc (a + ((k + 1 : ℕ) : ℝ) * h) (a + ((k + 1 : ℕ) + 1) * h) :=
      ⟨le_rfl, by linarith⟩
    have hidx : k + 1 + d = k + (d + 1) := by omega
    have h1 := ih (k + 1) (by omega) _ hp t (by rwa [hidx])
    have h2 := norm_polygonalInterpolation_sub_le_of_mem_Icc (N := N) hh (by omega)
      (hx k (by omega)) hs
      (t := a + ((k + 1 : ℕ) : ℝ) * h) ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hkd : ((k + 1 : ℕ) : ℝ) ≤ (k + (d + 1) : ℕ) := by exact_mod_cast (by omega : k + 1 ≤ _)
    have hps : s ≤ a + ((k + 1 : ℕ) : ℝ) * h := by push_cast; linarith [hs.2]
    have hpt : a + ((k + 1 : ℕ) : ℝ) * h ≤ t := by nlinarith [ht.1]
    rw [abs_of_nonneg (by linarith)] at h1 h2 ⊢
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (polygonalInterpolation a h N x
          (a + ((k + 1 : ℕ) : ℝ) * h)) _
      _ ≤ _ := add_le_add h1 h2
      _ = L / h * (t - s) := by ring

/-- **Lipschitz bound.** If consecutive points differ by at most `L`, then on `[a, a + N * h]`
the polygonal interpolation is Lipschitz with constant `L / h`. -/
theorem norm_polygonalInterpolation_sub_le (hx : ∀ k < N, ‖x (k + 1) - x k‖ ≤ L) {s : ℝ}
    (hs : s ∈ Icc a (a + N * h)) (ht : t ∈ Icc a (a + N * h)) :
    ‖polygonalInterpolation a h N x t - polygonalInterpolation a h N x s‖ ≤ L / h * |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · rw [norm_sub_rev, abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  rcases le_or_gt h 0 with hh | hh
  · have : s = t := by nlinarith [hs.1, hs.2, ht.1, ht.2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    simp [this]
  rcases eq_or_ne N 0 with rfl | hN
  · simp only [CharP.cast_eq_zero, zero_mul, add_zero, Icc_self, mem_singleton_iff] at hs ht
    simp [hs, ht]
  obtain ⟨k, -, hks⟩ := exists_lt_mem_Icc_add_natCast_mul hN hs
  obtain ⟨k', hk', hkt⟩ := exists_lt_mem_Icc_add_natCast_mul hN ht
  rcases lt_or_ge k' k with hlt | hle
  · have : ((k' : ℝ) + 1) ≤ k := by exact_mod_cast hlt
    have : s = t := by nlinarith [hks.1, hkt.2]
    simp [this]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact norm_polygonalInterpolation_sub_le_of_le hh hx d k hk' s hks t (by exact_mod_cast hkt)

/-- On the interior of a cell, a curve agreeing with a polygonal interpolation moves at the
constant speed `‖x (k + 1) - x k‖ / h`. -/
private lemma metricDerivative_of_eqOn_polygonalInterpolation {f : ℝ → E} (hh : 0 < h)
    (hf : EqOn f (polygonalInterpolation a h N x) (Icc a (a + N * h))) (hk : k < N)
    (ht : t ∈ Ioo (a + k * h) (a + (k + 1) * h)) :
    metricDerivative f t = ‖h⁻¹ • (x (k + 1) - x k)‖ₑ := by
  have hcell := Icc_add_mul_subset_Icc_add_mul (a := a) (h := h) hk
  -- Near `t`, the curve is the affine segment of the cell.
  have heq : (fun s ↦ x k + ((s - (a + k * h)) / h) • (x (k + 1) - x k)) =ᶠ[𝓝 t] f := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [hf (hcell hs), polygonalInterpolation_eq_of_mem_Icc x hh hk hs]
  have hft : f t = x k + ((t - (a + k * h)) / h) • (x (k + 1) - x k) := heq.eq_of_nhds.symm
  -- Difference quotients are constant near `t`, even when the seminorm does not separate points.
  refine metricDerivative_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [nhdsWithin_le_nhds heq, self_mem_nhdsWithin] with s hs hst
  have hdiff : f s - f t = (s - t) • h⁻¹ • (x (k + 1) - x k) := by
    rw [← hs, hft, add_sub_add_left_eq_sub, ← sub_smul, smul_smul, div_sub_div_same,
      sub_sub_sub_cancel_right, div_eq_mul_inv]
  rw [eDist_eq_eNorm_sub (f s), hdiff, eNorm_smul (s - t), ← eDist_eq_eNorm_sub s t,
    ENNReal.div_eq_inv_mul, ENNReal.inv_mul_cancel_left (by simpa using hst) (edist_ne_top s t)]

/-- **The action of a polygonal interpolation is the discrete action.** For every real `p`, the
`p`-action over `[a, a + N * h]` of a curve agreeing there with the polygonal interpolation of
`x 0, …, x N` is `∑ k < N, d(x k, x (k + 1)) ^ p * h ^ (1 - p)`, with powers in `ℝ≥0∞`.
For negative `p`, a zero-length edge contributes `∞`. -/
theorem curveAction_eq_sum_edist_rpow_mul_rpow_one_sub_of_eqOn_polygonalInterpolation {f : ℝ → E}
    {p : ℝ} (hh : 0 < h)
    (hf : EqOn f (polygonalInterpolation a h N x) (Icc a (a + N * h))) :
    curveAction p f a (a + N * h) =
      ∑ k ∈ Finset.range N, edist (x k) (x (k + 1)) ^ p * ENNReal.ofReal h ^ (1 - p) := by
  rw [curveAction_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk := Finset.mem_range.1 hk
  have hc0 : ENNReal.ofReal h ≠ 0 := by simpa using hh
  have hlen : a + (k + 1) * h - (a + k * h) = h := by ring
  -- The constant speed of the cell, as an extended real.
  have hspeed : ‖h⁻¹ • (x (k + 1) - x k)‖ₑ = (ENNReal.ofReal h)⁻¹ * edist (x k) (x (k + 1)) := by
    rw [eNorm_smul, eNorm_inv hh.ne', Real.eNorm_of_nonneg hh.le, edist_comm, eDist_eq_eNorm_sub]
  calc curveAction p f (a + k * h) (a + (k + 1) * h)
      = ∫⁻ _ in Ioo (a + k * h) (a + (k + 1) * h), ‖h⁻¹ • (x (k + 1) - x k)‖ₑ ^ p := by
        rw [curveAction_def, uIoc_of_le (by nlinarith), ← setLIntegral_congr Ioo_ae_eq_Ioc]
        exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          rw [metricDerivative_of_eqOn_polygonalInterpolation hh hf hk ht]
    _ = (ENNReal.ofReal h)⁻¹ ^ p * edist (x k) (x (k + 1)) ^ p * ENNReal.ofReal h := by
        rw [setLIntegral_const, Real.volume_Ioo, hlen, hspeed,
          ENNReal.mul_rpow_of_ne_top (ENNReal.inv_ne_top.2 hc0) (edist_ne_top _ _) p]
    _ = edist (x k) (x (k + 1)) ^ p * ENNReal.ofReal h ^ (1 - p) := by
        rw [ENNReal.rpow_sub _ _ hc0 ENNReal.ofReal_ne_top, ENNReal.rpow_one, ENNReal.inv_rpow,
          ENNReal.div_eq_inv_mul]
        ac_rfl

end Seminormed

end TauCeti
