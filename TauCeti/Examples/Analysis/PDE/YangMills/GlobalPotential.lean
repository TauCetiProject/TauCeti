/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.GlobalPotential.Bounds

/-!
# Covers of a ball by unit balls, and their Lebesgue numbers

The bound
`TauCeti.CompactMatrixStructureGroup.RoughConnection.exists_forall_isEquivalent_ofPotential_le` for
global potentials on `B(0, R)` is for covers with a Lebesgue number `ℓ`: every `B(x, ℓ) ∩ B(0, R)`
lies in one member of the cover. The constant depends on `ℓ`. Here the covers are by unit balls.

* A lower bound for the distances between the centres does not give a lower bound for `ℓ`. In `ℝ⁴`,
  let `a = 1 - ε` with `0 < ε < 1/2`. The eight unit balls with centres `± a e_j` cover `B(0, 1)`,
  and their centres have mutual distances at least `√2 a ≥ √2/2`. But `B(0, ℓ)` lies in one of them
  only for `ℓ ≤ ε`.
* For `R = 1` and the cover by the single ball `B(0, 1)`, `ℓ = 1` is a Lebesgue number, and the
  local potential is a global potential.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3.
-/

public section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Examples.GlobalPotential

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-- The centre `a e_j` of one of the eight balls, or `-a e_j`, for the sign `s`. -/
noncomputable def crossCenter (a : ℝ) (i : Fin 4 × ℤˣ) : ℝ⁴ :=
  EuclideanSpace.single i.1 ((i.2 : ℤ) * a : ℝ)

theorem crossCenter_def (a : ℝ) (i : Fin 4 × ℤˣ) :
    crossCenter a i = EuclideanSpace.single i.1 ((i.2 : ℤ) * a : ℝ) := by
  rw [crossCenter]

private theorem sign_sq (s : ℤˣ) : ((s : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

/-- The centres `± a e_j` have distance `|a|` from the origin. -/
theorem norm_crossCenter (a : ℝ) (i : Fin 4 × ℤˣ) : ‖crossCenter a i‖ = |a| := by
  rw [crossCenter, PiLp.norm_single, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases Int.units_eq_one_or i.2 with h | h <;> simp [h]

private theorem dist_crossCenter_sq (x : ℝ⁴) (a : ℝ) (i : Fin 4 × ℤˣ) :
    dist x (crossCenter a i) ^ 2 = ‖x‖ ^ 2 - 2 * ((i.2 : ℤ) * a * x i.1) + a ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_crossCenter, sq_abs, crossCenter,
    EuclideanSpace.inner_single_right]
  simp

/-- The eight unit balls with centres `± a e_j` cover the unit ball of `ℝ⁴`, for `0 < a < 1`. -/
theorem ball_subset_iUnion_ball_crossCenter {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    ball (0 : ℝ⁴) 1 ⊆ ⋃ i, ball (crossCenter a i) 1 := by
  intro x hx
  have hx₁ : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  -- The largest coordinate has size at least `‖x‖ / 2`.
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => |x j|
  have hj' : ‖x‖ ≤ 2 * |x j| := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, sq_abs]
    calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin 4, x j ^ 2 :=
          Finset.sum_le_sum fun i _ => sq_le_sq.2 (hj i)
      _ = 2 ^ 2 * x j ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, ((s : ℤ) : ℝ) * x j = |x j| := by
    rcases le_total 0 (x j) with h | h
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_nonpos h]⟩
  refine mem_iUnion.2 ⟨(j, s), mem_ball.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_)⟩
  rw [dist_crossCenter_sq]
  have h : ((s : ℤ) : ℝ) * a * x j = a * |x j| := by rw [← hs]; ring
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_left hj' ha₀.le, norm_nonneg x,
    mul_nonneg (norm_nonneg x) (sub_nonneg.2 hx₁.le), mul_pos ha₀ (sub_pos.2 ha₁)]

/-- The centres `± a e_j` have mutual distances at least `√2 a`. -/
theorem sqrt_two_mul_le_dist_crossCenter {a : ℝ} (ha : 0 ≤ a) {i k : Fin 4 × ℤˣ} (hik : i ≠ k) :
    √2 * a ≤ dist (crossCenter a i) (crossCenter a k) := by
  refine (sq_le_sq₀ (by positivity) dist_nonneg).1 ?_
  rw [dist_crossCenter_sq, mul_pow, Real.sq_sqrt zero_le_two, norm_crossCenter, sq_abs,
    crossCenter]
  obtain ⟨j, s⟩ := i
  obtain ⟨l, t⟩ := k
  rcases eq_or_ne l j with rfl | hlj
  · have hst : t = -s := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
        <;> simp_all
    subst hst
    have := sign_sq s
    simp only [PiLp.single_eq_same, Units.val_neg, Int.cast_neg]
    nlinarith [sq_nonneg a]
  · simp [hlj]
    linarith

/-- The ball `B(0, ℓ)` lies in the unit ball with centre `± a e_j` only for `ℓ ≤ 1 - a`. So for
`a` close to `1`, the cover of `B(0, 1)` by the eight balls with centres `± a e_j` has only small
Lebesgue numbers. -/
theorem ball_subset_ball_crossCenter_iff {a ℓ : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (i : Fin 4 × ℤˣ) :
    ball (0 : ℝ⁴) ℓ ⊆ ball (crossCenter a i) 1 ↔ ℓ ≤ 1 - a := by
  have hn : dist 0 (crossCenter a i) = a := by
    rw [dist_zero_left, norm_crossCenter, abs_of_nonneg ha]
  refine ⟨fun h => ?_, fun h => ball_subset_ball' (by rw [hn]; linarith)⟩
  by_contra! hℓ
  -- The point at distance `1 - a` from `0` opposite to the centre is not in the unit ball.
  have hx := h (show crossCenter (-(1 - a)) i ∈ ball (0 : ℝ⁴) ℓ by
    rwa [mem_ball_zero_iff, norm_crossCenter, abs_neg, abs_of_pos (sub_pos.2 ha₁)])
  have hd := dist_crossCenter_sq (crossCenter (-(1 - a)) i) a i
  rw [norm_crossCenter, sq_abs] at hd
  have hs := sign_sq i.2
  have : dist (crossCenter (-(1 - a)) i) (crossCenter a i) ^ 2 = 1 := by
    rw [hd]
    simp only [crossCenter, PiLp.single_eq_same]
    linear_combination 2 * a * (1 - a) * hs
  have h₁ := mem_ball.1 hx
  nlinarith [dist_nonneg (x := crossCenter (-(1 - a)) i) (y := crossCenter a i)]

open CompactMatrixStructureGroup in
/-- **A cover by a single ball.** If some member of the cover of a rough connection on the unit ball
is the unit ball, then `1` is a Lebesgue number of the cover, and the local potential on that member
is a global potential of the connection. -/
example {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] (hd : 3 ≤ finrank ℝ E)
    (D : RoughConnection S ⟨ball 0 1, isOpen_ball⟩ μ) (i : D.bundle.ι)
    (hi : D.bundle.cover i = ⟨ball 0 1, isOpen_ball⟩) :
    (∀ x ∈ ball (0 : E) 1, ball x 1 ∩ ball 0 1 ⊆ D.bundle.cover i) ∧
      D.IsEquivalent (RoughConnection.ofPotential (hi ▸ D.connection.isRoughPotential i)) :=
  ⟨fun _ _ => by rw [hi]; exact inter_subset_right, D.isEquivalent_ofPotential_of_cover_eq hd hi⟩

end TauCeti.Examples.GlobalPotential
