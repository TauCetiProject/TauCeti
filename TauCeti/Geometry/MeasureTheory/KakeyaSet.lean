/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant.Basic
import TauCeti.Geometry.Euclidean.PlaneProjection.Volume
import TauCeti.MeasureTheory.Measure.SecondMoment

/-!
# The area of neighbourhoods of plane Kakeya sets

A set `K` in the Euclidean plane that contains a unit segment in every direction (a Kakeya set) can
have zero area (`TauCeti.exists_isCompact_volume_eq_zero_segment`). Its neighbourhoods cannot be
very small: the area of the open `ε`-neighbourhood of `K` is at least of the order `1 / log (1 / ε)`
as `ε → 0`. No measurability of `K` is assumed.

## Main results

* `TauCeti.ofReal_one_div_one_add_mul_log_le_volume_thickening`: for `0 < ε ≤ 1` the area is at
  least `1 / (1 + (8 / π) log (4 / (π ε)))`.
* `TauCeti.ofReal_one_div_eight_mul_log_le_volume_thickening`: for `0 < ε ≤ 1 / 2` the area is at
  least `1 / (8 log (1 / ε))`.

## The argument

Let `n = ⌊1 / ε⌋` and take unit segments in `K` in the directions of angle `π i / n`, `0 ≤ i < n`.
Around each of them lies a rectangle with sides `1` and `2 ε` in the `ε`-neighbourhood of `K`; the
areas of the rectangles add up to at least `1`. Two of them lie in strips of width `2 ε` meeting at
the angle `π (i - j) / n`, so they overlap in an area of at most `4 ε ^ 2 / |sin (π (i - j) / n)|`,
and the sum of these over all pairs is of order `log n`. By the second-moment inequality of Chung
and Erdős the union of the rectangles has area at least of order `1 / log n`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 9.1.3, which states the bound `1 / log (1 / ε)` for all sufficiently small `ε`. The
  argument is the one given there, with the constants worked out.
* A. Córdoba, *The Kakeya maximal function and the spherical summation multipliers*,
  Amer. J. Math. 99 (1977), 1–22, the origin of the estimate by overlaps.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal Real

namespace TauCeti

/-- The rectangle with one side of length `1` starting at `p` in the direction `θ`, extended by
`ε` to both sides of it. -/
private noncomputable def tube (p : EuclideanSpace ℝ (Fin 2)) (θ ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  planeLineProj θ ⁻¹' Icc (planeLineProj θ p) (planeLineProj θ p + 1) ∩
    planeLineProj (θ + π / 2) ⁻¹'
      Ioo (planeLineProj (θ + π / 2) p - ε) (planeLineProj (θ + π / 2) p + ε)

private theorem measurableSet_tube (p : EuclideanSpace ℝ (Fin 2)) (θ ε : ℝ) :
    MeasurableSet (tube p θ ε) :=
  ((planeLineProj θ).continuous.measurable measurableSet_Icc).inter
    ((planeLineProj _).continuous.measurable measurableSet_Ioo)

private theorem volume_tube (p : EuclideanSpace ℝ (Fin 2)) (θ ε : ℝ) :
    volume (tube p θ ε) = ENNReal.ofReal (2 * ε) := by
  have h : Real.sin (θ + π / 2 - θ) = 1 := by rw [add_sub_cancel_left, Real.sin_pi_div_two]
  rw [tube, volume_preimage_planeLineProj_inter (by simp), h, Real.volume_Icc, Real.volume_Ioo]
  simp [two_mul]

private theorem tube_subset_thickening (p : EuclideanSpace ℝ (Fin 2)) (θ ε : ℝ) :
    tube p θ ε ⊆ thickening ε (segment ℝ p (p + !₂[Real.cos θ, Real.sin θ])) := by
  rintro x ⟨hx, hx'⟩
  simp only [mem_preimage, planeLineProj_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    mem_Icc, mem_Ioo] at hx hx'
  -- `t` and `s` are the coordinates of `x - p` along the segment and across it.
  set t := Real.cos θ * (x 0 - p 0) + Real.sin θ * (x 1 - p 1) with ht
  set s := -Real.sin θ * (x 0 - p 0) + Real.cos θ * (x 1 - p 1) with hs
  refine mem_thickening_iff.2 ⟨p + t • !₂[Real.cos θ, Real.sin θ], ?_, ?_⟩
  · rw [segment_eq_image']
    exact ⟨t, ⟨by linarith, by linarith⟩, by simp⟩
  · have hsq : (x 0 - (p 0 + t * Real.cos θ)) ^ 2 + (x 1 - (p 1 + t * Real.sin θ)) ^ 2 = s ^ 2 := by
      rw [ht, hs]
      linear_combination ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 -
        (Real.cos θ * (x 0 - p 0) + Real.sin θ * (x 1 - p 1)) ^ 2) * -Real.sin_sq_add_cos_sq θ
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    rw [hsq, Real.sqrt_sq_eq_abs, abs_lt]
    constructor <;> linarith

private theorem volume_tube_inter_le {θ φ : ℝ} (h : Real.sin (φ - θ) ≠ 0)
    (p q : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    volume (tube p θ ε ∩ tube q φ ε) ≤ ENNReal.ofReal (4 * ε ^ 2 * |Real.sin (φ - θ)|⁻¹) := by
  have h' : φ + π / 2 - (θ + π / 2) = φ - θ := by ring
  calc volume (tube p θ ε ∩ tube q φ ε)
    _ ≤ volume (planeLineProj (θ + π / 2) ⁻¹' Ioo (planeLineProj (θ + π / 2) p - ε)
            (planeLineProj (θ + π / 2) p + ε) ∩
          planeLineProj (φ + π / 2) ⁻¹' Ioo (planeLineProj (φ + π / 2) q - ε)
            (planeLineProj (φ + π / 2) q + ε)) :=
        measure_mono (inter_subset_inter inter_subset_right inter_subset_right)
    _ = ENNReal.ofReal (4 * ε ^ 2 * |Real.sin (φ - θ)|⁻¹) := by
        rw [volume_preimage_planeLineProj_inter (by rwa [h']), h', Real.volume_Ioo,
          Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- Distinct directions among the `π j / n`, `0 ≤ j < n`, are not parallel. -/
private theorem sin_sub_ne_zero {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    Real.sin (π * j / n - π * i / n) ≠ 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hi.pos
  have hbound {k : ℕ} (hk : k < n) : 0 ≤ π * k / n ∧ π * k / n < π :=
    ⟨by positivity, (div_lt_iff₀ hn).2 (by gcongr)⟩
  rw [Ne, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(hbound hi).2, (hbound hj).1])
    (by linarith [(hbound hi).1, (hbound hj).2]), sub_eq_zero, div_left_inj₀ hn.ne',
    mul_right_inj' Real.pi_ne_zero, Nat.cast_inj]
  exact hij.symm

/-- The overlaps of one of `n` tubes in the directions `π j / n` with all of them. -/
private theorem sum_volume_tube_inter_le {n i : ℕ} (hi : i < n) {ε : ℝ} (hε : 0 ≤ ε)
    (p : ℕ → EuclideanSpace ℝ (Fin 2)) :
    ∑ j ∈ Finset.range n, volume (tube (p i) (π * i / n) ε ∩ tube (p j) (π * j / n) ε) ≤
      ENNReal.ofReal (2 * ε + 4 * ε ^ 2 * (2 * n / π * Real.log (4 * n / π))) := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      volume (tube (p i) (π * i / n) ε ∩ tube (p j) (π * j / n) ε) ≤
        ENNReal.ofReal ((if i = j then 2 * ε else 0) +
          4 * ε ^ 2 * |Real.sin (π * j / n - π * i / n)|⁻¹) := by
    split_ifs with hij
    · subst hij
      rw [inter_self, volume_tube]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
    · rw [zero_add]
      exact volume_tube_inter_le (sin_sub_ne_zero hi (Finset.mem_range.1 hj) hij) _ _ hε
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ add_nonneg (by positivity) (by positivity),
    Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hi),
    ← Finset.mul_sum]
  gcongr
  exact (Real.sum_range_inv_abs_sin_sub_lt hi.pos i).le

private theorem one_div_one_add_le {v m c : ℝ} (hc : 0 ≤ c) (hm : 1 ≤ m)
    (h : m ^ 2 ≤ v * (m + c)) : 1 / (1 + c) ≤ v := by
  have hv : 0 < v := pos_of_mul_pos_left ((by positivity : 0 < m ^ 2).trans_le h) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have : m * m ≤ v * (1 + c) * m := by nlinarith [mul_nonneg hv.le hc]
  exact hm.trans (le_of_mul_le_mul_right this (by positivity))

/-- **The area of neighbourhoods of plane Kakeya sets.** If `K` contains a unit segment in every
direction, then for `0 < ε ≤ 1` its open `ε`-neighbourhood has area at least
`1 / (1 + (8 / π) log (4 / (π ε)))`. The set `K` need not be measurable, and it can have zero
area (`TauCeti.exists_isCompact_volume_eq_zero_segment`). -/
theorem ofReal_one_div_one_add_mul_log_le_volume_thickening {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∃ p, segment ℝ p (p + e) ⊆ K) {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε ≤ 1) :
    ENNReal.ofReal (1 / (1 + 8 / π * Real.log (4 / (π * ε)))) ≤ volume (thickening ε K) := by
  -- The number `n` of directions, with `1 ≤ 2 n ε ≤ 2`.
  set n : ℕ := ⌊ε⁻¹⌋₊
  have hn : 0 < n := Nat.floor_pos.2 ((one_le_inv₀ hε₀).2 hε)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : n * ε ≤ 1 := (le_div_iff₀ hε₀).1 ((Nat.floor_le (by positivity)).trans_eq (by simp))
  have hnε' : 1 ≤ 2 * n * ε := by
    have : 1 < (n + 1) * ε := (inv_lt_iff_one_lt_mul₀ hε₀).1 (Nat.lt_floor_add_one ε⁻¹)
    nlinarith
  -- A tube around a segment of `K` in each direction `π i / n`.
  have hp (i : ℕ) : ∃ p, segment ℝ p (p + !₂[Real.cos (π * i / n), Real.sin (π * i / n)]) ⊆ K :=
    hK _ (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two])
  choose p hp using hp
  have hsub : ⋃ i ∈ Finset.range n, tube (p i) (π * i / n) ε ⊆ thickening ε K :=
    iUnion₂_subset fun i _ ↦
      (tube_subset_thickening _ _ _).trans (thickening_subset_of_subset _ (hp i))
  rcases eq_or_ne (volume (thickening ε K)) ⊤ with htop | htop
  · simp [htop]
  -- The second-moment inequality for the tubes.
  have hmoment := (Measure.sq_sum_measure_le_measure_biUnion_mul volume (Finset.range n)
    (fun i ↦ tube (p i) (π * i / n) ε) fun _ _ ↦ measurableSet_tube _ _ _).trans
      (mul_le_mul' (measure_mono hsub) (Finset.sum_le_sum fun i hi ↦
        sum_volume_tube_inter_le (Finset.mem_range.1 hi) hε₀.le p))
  have hlog : 0 ≤ Real.log (4 * n / π) :=
    Real.log_nonneg ((one_le_div Real.pi_pos).2 (by linarith [Real.pi_le_four]))
  simp only [volume_tube, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hmoment
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmoment
  -- Compare the logarithms, using `n ≤ 1 / ε`.
  have hlog' : Real.log (4 * n / π) ≤ Real.log (4 / (π * ε)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ Real.pi_pos (by positivity)]
    nlinarith [Real.pi_pos]
  have hoverlap : n * (4 * ε ^ 2 * (2 * n / π * Real.log (4 * n / π))) ≤
      8 / π * Real.log (4 / (π * ε)) :=
    calc n * (4 * ε ^ 2 * (2 * n / π * Real.log (4 * n / π)))
      _ = (n * ε) ^ 2 * (8 / π * Real.log (4 * n / π)) := by ring
      _ ≤ 1 * (8 / π * Real.log (4 / (π * ε))) := by
          gcongr
          exact pow_le_one₀ (by positivity) hnε
      _ = _ := one_mul _
  refine ENNReal.ofReal_le_of_le_toReal
    (one_div_one_add_le (mul_nonneg (by positivity) (hlog.trans hlog')) hnε' ?_)
  calc (2 * n * ε) ^ 2
    _ = (n * (2 * ε)) ^ 2 := by ring
    _ ≤ _ := hmoment
    _ ≤ _ := by
        gcongr
        linarith

/-- **The Minkowski form of the plane Kakeya bound.** If `K` contains a unit segment in every
direction, then for `0 < ε ≤ 1 / 2` its open `ε`-neighbourhood has area at least
`1 / (8 log (1 / ε))`. The set `K` need not be measurable. -/
theorem ofReal_one_div_eight_mul_log_le_volume_thickening {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 → ∃ p, segment ℝ p (p + e) ⊆ K) {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal (1 / (8 * Real.log ε⁻¹)) ≤ volume (thickening ε K) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ofReal_one_div_one_add_mul_log_le_volume_thickening hK hε₀ (by linarith))
  have hL : 0.69 ≤ Real.log ε⁻¹ := by
    have : Real.log 2 ≤ Real.log ε⁻¹ :=
      Real.log_le_log two_pos ((le_inv_comm₀ two_pos hε₀).2 (by linarith))
    linarith [Real.log_two_gt_d9]
  have hsplit : Real.log (4 / (π * ε)) = Real.log (4 / π) + Real.log ε⁻¹ := by
    rw [← Real.log_mul (by positivity) (by positivity), div_mul_eq_div_div, ← div_eq_mul_inv]
  have hπ : 8 / π ≤ 2.55 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d2]
  have hc₀ : 0 ≤ Real.log (4 / π) :=
    Real.log_nonneg ((one_le_div Real.pi_pos).2 Real.pi_le_four)
  have hc : Real.log (4 / π) ≤ 0.275 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 4 / π by positivity)
    have : 4 / π = 8 / π / 2 := by ring
    linarith
  rw [hsplit]
  have : 0 ≤ 8 / π * (Real.log (4 / π) + Real.log ε⁻¹) := by positivity
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith [mul_le_mul_of_nonneg_right hπ (add_nonneg hc₀ (by linarith : 0 ≤ Real.log ε⁻¹))]

end TauCeti
