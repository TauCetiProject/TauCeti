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
ball is not the torus measure: in dimension two it has total mass `π/4`, not `1`
(`TauCeti.HardSphere.UnitFlatTorus.map_restrict_ball_half_ne_volume`), while the image of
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
  refine (LatticeTorus.injOn_mk (FlatTorus.lattice d)).mono fun a ha ↦ ?_
  have ha' : ENNReal.ofReal ‖a‖ < ENNReal.ofReal (1 / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (mem_ball_zero_iff.1 ha)
  rw [mem_ofPred_eq]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [(LatticeTorus.injectivityRadius_eq_top_iff _).2 rfl]
    exact ENNReal.ofReal_lt_top
  · rwa [← LatticeTorus.radius_eq, radius_eq hd]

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

/-- For `d ≥ 2` the ball `B(0, 1/2)` is not a fundamental domain of the integer lattice `ℤ^d`:
the integer translates of the points within `1/10` of `(1/2, 1/2, 0, …, 0)`, a set of positive
measure, all miss the ball. -/
theorem not_isAddFundamentalDomain_ball_half (hd : 2 ≤ d) :
    ¬IsAddFundamentalDomain (FlatTorus.lattice d).toAddSubgroup (ball (0 : E[d]) (1 / 2))
      volume := by
  intro h
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let c : E[d] := EuclideanSpace.single i₀ (1 / 2) + EuclideanSpace.single i₁ (1 / 2)
  have hc₀ : c i₀ = 1 / 2 := by simp [c, hi.symm]
  have hc₁ : c i₁ = 1 / 2 := by simp [c, hi]
  have hsub : ball c (1 / 10) ⊆
      {x | ¬∃ g : (FlatTorus.lattice d).toAddSubgroup, g +ᵥ x ∈ ball (0 : E[d]) (1 / 2)} := by
    intro x hx ⟨g, hg⟩
    obtain ⟨k, hk⟩ := Classical.axiomOfChoice (FlatTorus.mem_lattice_iff.1 g.property)
    rw [mem_ball_zero_iff] at hg
    have hcoord {i : Fin d} (hci : c i = 1 / 2) : 2 / 5 ≤ |((g : E[d]) + x) i| := by
      have hxi : |x i - 1 / 2| < 1 / 10 := by
        rw [← hci]
        calc |x i - c i| = ‖(x - c) i‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖x - c‖ := PiLp.norm_apply_le _ i
          _ < 1 / 10 := by rwa [← dist_eq_norm, ← mem_ball]
      simpa [hk i] using le_abs_intCast_add hxi (k i)
    have h₀ := hcoord hc₀
    have h₁ := hcoord hc₁
    have hsq : ((g : E[d]) + x) i₀ ^ 2 + ((g : E[d]) + x) i₁ ^ 2 ≤ ‖(g : E[d]) + x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (Finset.sum_pair hi).symm.le.trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
    have hv : g +ᵥ x = (g : E[d]) + x := rfl
    rw [hv] at hg
    have h₀' : (2 / 5) ^ 2 ≤ ((g : E[d]) + x) i₀ ^ 2 := by
      rw [← sq_abs (((g : E[d]) + x) i₀)]
      nlinarith
    have h₁' : (2 / 5) ^ 2 ≤ ((g : E[d]) + x) i₁ ^ 2 := by
      rw [← sq_abs (((g : E[d]) + x) i₁)]
      nlinarith
    nlinarith [norm_nonneg ((g : E[d]) + x)]
  exact (measure_ball_pos volume c (by norm_num : (0 : ℝ) < 1 / 10)).ne'
    (measure_mono_null hsub h.ae_covers)

/-- In dimension two the image of Lebesgue measure restricted to the ball `B(0, 1/2)` has total
mass `π/4`. -/
theorem map_restrict_ball_half_univ :
    (volume.restrict (ball (0 : E[2]) (1 / 2))).map (LatticeTorus.mk (FlatTorus.lattice 2))
      univ = ENNReal.ofReal (π / 4) := by
  have hc : Continuous (LatticeTorus.mk (FlatTorus.lattice 2)) := by
    rw [LatticeTorus.coe_mk]
    exact continuous_quotient_mk'
  rw [Measure.map_apply_of_aemeasurable hc.measurable.aemeasurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- In dimension two the image of Lebesgue measure restricted to the ball `B(0, 1/2)` is not the
measure of the unit flat torus: it has total mass `π/4`, not `1`. -/
theorem map_restrict_ball_half_ne_volume :
    (volume.restrict (ball (0 : E[2]) (1 / 2))).map (LatticeTorus.mk (FlatTorus.lattice 2)) ≠
      volume := by
  intro h
  have h₁ := map_restrict_ball_half_univ
  rw [h, volume_univ, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff zero_le_one (by positivity)] at h₁
  linarith [Real.pi_lt_four]

end UnitFlatTorus

end TauCeti.HardSphere
