/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.NormSq
public import TauCeti.Analysis.Optimization.Online.MirrorDescent
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Mirror descent with the `ℓᵖ` norm on a square

On the square `[-1, 1] ^ 2` with the `ℓᵖ` norm for `p = 3 / 2` and the mirror map `‖·‖ ^ 2 / 2`,
which is `(p - 1)`-strongly convex for this norm:

* from the origin, for every step and all linear losses, mirror descent has exactly one sequence of
  iterates;
* its regret after `T` rounds is at most `2 ^ (1 / 3) / η + η * ∑ t < T, ‖g t‖ ^ 2`, where `‖g t‖`
  is the dual norm. The first term is the largest Bregman divergence from a point of the square to
  the origin, divided by `η`;
* for the loss `y ↦ -(y 0 + y 1)` and the step `1`, the first iterate is `2 ^ (-1 / 3) • (1, 1)`,
  in the interior of the square. For the Euclidean norm it would be the corner `(1, 1)`.
-/

public section

open TauCeti.OnlineConvexOptimization Set Finset
open scoped ENNReal

namespace TauCeti.Examples.PNormMirrorDescent

private lemma one_lt_three_halves : (1 : ℝ≥0∞) < 3 / 2 := by
  rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)]
  norm_num

local instance instFactOneLeThreeHalves : Fact ((1 : ℝ≥0∞) ≤ 3 / 2) := ⟨one_lt_three_halves.le⟩

/-- The plane with the `ℓᵖ` norm for `p = 3 / 2`. -/
abbrev Plane : Type := PiLp (3 / 2) fun _ : Fin 2 ↦ ℝ

/-- The square `[-1, 1] ^ 2`. -/
abbrev square : Set Plane := WithLp.ofLp ⁻¹' Icc (-1) 1

private lemma norm_plane (x : Plane) :
    ‖x‖ = (|x 0| ^ (3 / 2 : ℝ) + |x 1| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  simp [PiLp.norm_eq_sum (p := 3 / 2) (by simp)]

/-- Half the squared `ℓᵖ` norm is `1 / 2`-strongly convex on the square for `p = 3 / 2`. -/
theorem strongConvexOn_square : StrongConvexOn square (1 / 2) fun x ↦ ‖x‖ ^ 2 / 2 := by
  have h := PiLp.strongConvexOn_norm_sq_div_two (p := 3 / 2) (E := fun _ : Fin 2 ↦ ℝ)
    (ENNReal.div_le_of_le_mul (by norm_num))
    ((convex_Icc (-1) 1).linear_preimage (WithLp.linearEquiv _ ℝ (Fin 2 → ℝ)).toLinearMap)
  norm_num at h ⊢
  exact h

/-- From the origin, mirror descent on the square has exactly one sequence of iterates. -/
theorem existsUnique_iterates (η : ℝ) (g : ℕ → StrongDual ℝ Plane) :
    ∃! x, x 0 = 0 ∧ IsMirrorDescent square (fun x ↦ ‖x‖ ^ 2 / 2) η g x :=
  existsUnique_isMirrorDescent strongConvexOn_square (by norm_num)
    (Continuous.continuousOn (by fun_prop)).lowerSemicontinuousOn
    (isClosed_Icc.preimage (PiLp.continuous_ofLp _ _)).isComplete η g (by simp)

/-- The regret bound of mirror descent on the square from the origin, for losses `f t` with
subgradients `g t` at the iterates. -/
theorem regret_le {η : ℝ} (hη : 0 < η) {g : ℕ → StrongDual ℝ Plane} {x : ℕ → Plane}
    (hx : IsMirrorDescent square (fun x ↦ ‖x‖ ^ 2 / 2) η g x) (hx0 : x 0 = 0)
    (f : ℕ → Plane → ℝ) {T : ℕ} {u : Plane} (hu : u ∈ square)
    (hf : ∀ t < T, f t (x t) + g t (u - x t) ≤ f t u) :
    regret f x T u ≤ 2 ^ (1 / 3 : ℝ) / η + η * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  have hd : Differentiable ℝ fun x : Plane ↦ ‖x‖ ^ 2 :=
    PiLp.differentiable_norm_sq one_lt_three_halves (by simp)
  have h := regret_le_of_isMirrorDescent strongConvexOn_square (by norm_num) hη hx f
    (fun t _ ↦ by simpa only [div_eq_mul_inv] using (hd _).mul_const 2⁻¹) hu hf
  rw [hx0, bregmanDiv_norm_sq_div_two_zero, show η / (2 * (1 / 2)) = η by ring] at h
  refine h.trans ?_
  gcongr
  -- On the square, `‖u‖ ≤ 2 ^ (2 / 3)`.
  have hi (i : Fin 2) : |u i| ^ (3 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) (abs_le.2 ⟨hu.1 i, hu.2 i⟩) (by norm_num)
  have hn : ‖u‖ ≤ 2 ^ (2 / 3 : ℝ) := by
    rw [norm_plane]
    gcongr
    linarith [hi 0, hi 1]
  calc ‖u‖ ^ 2 / 2 ≤ (2 ^ (2 / 3 : ℝ)) ^ 2 / 2 := by gcongr
    _ = 2 ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_sub_one two_ne_zero]
      norm_num

/-- For the loss `y ↦ -(y 0 + y 1)` and the step `1`, mirror descent moves from the origin to
`2 ^ (-1 / 3) • (1, 1)`. -/
theorem iterate_one_eq {g : ℕ → StrongDual ℝ Plane} (hg : ∀ y, g 0 y = -(y 0 + y 1))
    {x : ℕ → Plane} (hx : IsMirrorDescent square (fun x ↦ ‖x‖ ^ 2 / 2) 1 g x) (hx0 : x 0 = 0) :
    x 1 = WithLp.toLp _ fun _ ↦ 2 ^ (-1 / 3 : ℝ) := by
  set a : ℝ := 2 ^ (1 / 3 : ℝ)
  set s : ℝ := 2 ^ (-1 / 3 : ℝ)
  have hs₀ : 0 < s := Real.rpow_pos_of_pos two_pos _
  have hs₁ : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
  have ha : a ^ 2 = 2 * s := by
    rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_one_add' zero_le_two (by norm_num)]
    norm_num
  have hz : (WithLp.toLp _ fun _ ↦ s : Plane) ∈ square :=
    ⟨fun _ ↦ by simpa using by linarith, fun _ ↦ hs₁⟩
  -- The first iterate minimizes `φ y = g 0 y + ‖y‖ ^ 2 / 2`, which is strictly convex.
  have hmin := hx.isMinOn 0
  simp only [hx0, bregmanDiv_norm_sq_div_two_zero, one_mul] at hmin
  have hconv : StrictConvexOn ℝ square fun y ↦ g 0 y + ‖y‖ ^ 2 / 2 := by
    rw [show (fun y ↦ g 0 y + ‖y‖ ^ 2 / 2) =
      (fun y ↦ ‖y‖ ^ 2 / 2) + ⇑(g 0) from add_comm _ _]
    exact (strongConvexOn_square.add_convexOn
      ((g 0).toLinearMap.convexOn strongConvexOn_square.1)).strictConvexOn (by norm_num)
  refine hconv.eq_of_isMinOn hmin (isMinOn_iff.2 fun y _ ↦ ?_) (hx.mem 1) hz
  -- By Hölder's inequality `φ y ≥ ‖y‖ ^ 2 / 2 - a * ‖y‖ ≥ -a ^ 2 / 2`, which is the value of
  -- `φ` at the claimed minimizer.
  have hy : y 0 + y 1 ≤ a * ‖y‖ := by
    have h := PiLp.sum_norm_le_card_rpow_mul_norm y univ
    norm_num [Fin.sum_univ_two] at h
    linarith [le_abs_self (y 0), le_abs_self (y 1)]
  have hzn : ‖(WithLp.toLp _ fun _ ↦ s : Plane)‖ = a := by
    have h32 : a = (2 * s ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      simp only [a, s]
      rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul (by positivity),
        show (3 / 2 * (2 / 3) : ℝ) = 1 by norm_num, Real.rpow_one, ← Real.rpow_add two_pos]
      norm_num
    rw [norm_plane, h32]
    simp [abs_of_pos hs₀, two_mul]
  rw [hg, hg, hzn]
  simp only
  nlinarith [sq_nonneg (‖y‖ - a)]

end TauCeti.Examples.PNormMirrorDescent
