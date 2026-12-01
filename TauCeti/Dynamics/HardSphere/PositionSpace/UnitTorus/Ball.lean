/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.UnitTorus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The ball of radius one half is not a fundamental domain of `ℤ^d`

The covering map `ℝ^d → 𝕋^d` of the unit flat torus is injective on the open ball `B(0, 1/2)`
(`TauCeti.HardSphere.UnitFlatTorus.injOn_mk_ball_half`), but for `d ≥ 2` this ball is not a
fundamental domain of the integer lattice
(`TauCeti.HardSphere.UnitFlatTorus.not_isAddFundamentalDomain_ball_half`): no integer translate
of a point near `(1/2, 1/2, 0, …, 0)` lies in the ball, since such a point is at distance at least
`√2 · 2/5 > 1/2` from every point of `ℤ^d`. So the image of Lebesgue measure restricted to the
ball is not the torus measure for `d ≥ 2`
(`TauCeti.HardSphere.UnitFlatTorus.map_restrict_ball_half_ne_volume`): its total mass is the
volume of the ball (`TauCeti.HardSphere.UnitFlatTorus.map_restrict_ball_half_univ`), which is `π/4`
in dimension two, and it gives no mass to the class of a small ball about
`(1/2, 1/2, 0, …, 0)`. By contrast the image of
Lebesgue measure restricted to any fundamental domain is the torus measure
(`TauCeti.HardSphere.LatticeTorus.map_restrict_eq_volume`).
-/

public noncomputable section

open Metric Module Set MeasureTheory
open scoped ENNReal Real

namespace TauCeti.HardSphere

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ}

namespace UnitFlatTorus

/-- The covering map of the unit flat torus is injective on the ball `B(0, 1/2)`. -/
theorem injOn_mk_ball_half :
    InjOn (LatticeTorus.mk (FlatTorus.lattice d)) (ball (0 : E[d]) (1 / 2)) := by
  refine LatticeTorus.injOn_mk_ball _ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [(LatticeTorus.injectivityRadius_eq_top_iff _).2 rfl]
    exact le_top
  · rw [← LatticeTorus.radius_eq, radius_eq hd]

/-- An integer translate of a real number within `1/10` of `1/2` has absolute value at least
`2/5`. -/
private theorem le_abs_intCast_add {y : ℝ} (hy : |y - 1 / 2| < 1 / 10) (k : ℤ) :
    2 / 5 ≤ |(k : ℝ) + y| := by
  rw [abs_lt] at hy
  rcases le_or_gt 0 k with hk | hk
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    rw [abs_of_neg (by linarith)]
    linarith

/-- For `d ≥ 2` there is a ball of radius `1/10` none of whose integer translates meets the ball
`B(0, 1/2)`: the ball about `(1/2, 1/2, 0, …, 0)`. -/
private theorem exists_add_notMem_ball_half (hd : 2 ≤ d) :
    ∃ c : E[d], ∀ x ∈ ball c (1 / 10), ∀ g ∈ FlatTorus.lattice d,
      g + x ∉ ball (0 : E[d]) (1 / 2) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let c : E[d] := EuclideanSpace.single i₀ (1 / 2) + EuclideanSpace.single i₁ (1 / 2)
  have hc₀ : c i₀ = 1 / 2 := by simp [c, hi.symm]
  have hc₁ : c i₁ = 1 / 2 := by simp [c, hi]
  refine ⟨c, fun x hx g hgL hg ↦ ?_⟩
  obtain ⟨k, hk⟩ := Classical.axiomOfChoice (FlatTorus.mem_lattice_iff.1 hgL)
  rw [mem_ball_zero_iff] at hg
  have hcoord {i : Fin d} (hci : c i = 1 / 2) : (2 / 5) ^ 2 ≤ (g + x) i ^ 2 := by
    have hxi : |x i - 1 / 2| < 1 / 10 := by
      rw [← hci]
      calc |x i - c i| = ‖(x - c) i‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖x - c‖ := PiLp.norm_apply_le _ i
        _ < 1 / 10 := by rwa [← dist_eq_norm, ← mem_ball]
    rw [← sq_abs ((g + x) i)]
    have := le_abs_intCast_add hxi (k i)
    simp only [PiLp.add_apply, hk i] at this ⊢
    nlinarith
  have hsq : (g + x) i₀ ^ 2 + (g + x) i₁ ^ 2 ≤ ‖g + x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (Finset.sum_pair hi).symm.le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
  nlinarith [norm_nonneg (g + x), hcoord hc₀, hcoord hc₁]

/-- For `d ≥ 2` the ball `B(0, 1/2)` is not a fundamental domain of the integer lattice `ℤ^d`:
the integer translates of the points within `1/10` of `(1/2, 1/2, 0, …, 0)`, a set of positive
measure, all miss the ball. -/
theorem not_isAddFundamentalDomain_ball_half (hd : 2 ≤ d) :
    ¬IsAddFundamentalDomain (FlatTorus.lattice d).toAddSubgroup (ball (0 : E[d]) (1 / 2))
      volume := by
  intro h
  obtain ⟨c, hc⟩ := exists_add_notMem_ball_half hd
  have hsub : ball c (1 / 10) ⊆
      {x | ¬∃ g : (FlatTorus.lattice d).toAddSubgroup, g +ᵥ x ∈ ball (0 : E[d]) (1 / 2)} := by
    rintro x hx ⟨g, hg⟩
    rw [AddSubgroup.vadd_def, vadd_eq_add] at hg
    exact hc x hx g g.property hg
  exact (measure_ball_pos volume c (by norm_num : (0 : ℝ) < 1 / 10)).ne'
    (measure_mono_null hsub h.ae_covers)

/-- The image of Lebesgue measure restricted to the ball `B(0, 1/2)` under the covering map of the
unit flat torus has total mass the volume of the ball. -/
theorem map_restrict_ball_half_univ :
    (volume.restrict (ball (0 : E[d]) (1 / 2))).map (LatticeTorus.mk (FlatTorus.lattice d))
      univ = volume (ball (0 : E[d]) (1 / 2)) := by
  rw [Measure.map_apply (LatticeTorus.continuous_mk _).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

/-- In dimension two the image of Lebesgue measure restricted to the ball `B(0, 1/2)` under the
covering map of the unit flat torus has total mass `π/4`. -/
theorem map_restrict_ball_half_univ_two :
    (volume.restrict (ball (0 : E[2]) (1 / 2))).map (LatticeTorus.mk (FlatTorus.lattice 2))
      univ = ENNReal.ofReal (π / 4) := by
  rw [map_restrict_ball_half_univ, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- For `d ≥ 2` the image of Lebesgue measure restricted to the ball `B(0, 1/2)` is not the
measure of the unit flat torus: it gives no mass to the class of the ball of radius `1/10` about
`(1/2, 1/2, 0, …, 0)`, an open set of positive torus measure. -/
theorem map_restrict_ball_half_ne_volume (hd : 2 ≤ d) :
    (volume.restrict (ball (0 : E[d]) (1 / 2))).map (LatticeTorus.mk (FlatTorus.lattice d)) ≠
      volume := by
  intro h
  have := FlatPositionSpace.isAddHaarMeasure_volume (d := d) (X := UnitFlatTorus d)
  obtain ⟨c, hc⟩ := exists_add_notMem_ball_half hd
  have hopen : IsOpen (LatticeTorus.mk (FlatTorus.lattice d) '' ball c (1 / 10)) := by
    rw [LatticeTorus.coe_mk]
    exact QuotientAddGroup.isOpenMap_coe _ isOpen_ball
  have hempty : LatticeTorus.mk (FlatTorus.lattice d) ⁻¹'
      (LatticeTorus.mk (FlatTorus.lattice d) '' ball c (1 / 10)) ∩ ball 0 (1 / 2) = ∅ := by
    refine eq_empty_of_forall_notMem fun y ⟨⟨x, hx, hxy⟩, hy⟩ ↦ ?_
    rw [LatticeTorus.mk_eq_mk_iff] at hxy
    exact hc x hx (y - x) (by simpa using neg_mem hxy) (by rwa [sub_add_cancel])
  have hpos := hopen.measure_pos volume ((nonempty_ball.2 (by norm_num)).image _)
  rw [← h, Measure.map_apply (LatticeTorus.continuous_mk _).measurable hopen.measurableSet,
    Measure.restrict_apply' measurableSet_ball, hempty, measure_empty] at hpos
  exact lt_irrefl _ hpos

end UnitFlatTorus

end TauCeti.HardSphere
