/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.WeightedSequence
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Checks for the real interpolation of weighted sequence spaces

The weighted sequence spaces `ℓ^q_s`, normed by `‖(2 ^ (s j) a j)_j‖_{ℓ^q}`, are the discrete model
of the Besov spaces `B^s_{p,q}`: the dyadic blocks of a distribution form a sequence whose weighted
`ℓ^q` norm is its Besov norm. These checks test the conventions of the couple
`TauCeti.CompatibleCouple.weightedLp` and of its interpolation formula
`(ℓ^{q₀}_{s₀}, ℓ^{q₁}_{s₁})_{θ,q} = ℓ^q_{s_θ}`, `s_θ = (1 - θ) s₀ + θ s₁`, on real sequences.

* **A single dyadic block.** The sequence with the single coefficient `1` at `j` has norm
  `2 ^ (s j)` in `ℓ^q_s`. In the interpolation space with `q = ∞`, where the constant
  `c_{θ,∞}` is `1`, its norm is exactly `2 ^ (s_θ j)` (`kMethodENorm_top_of_eq_single`). At `j = 2`
  the order `0` gives `1` and the order `1` gives `4`, both in the endpoints and in the
  interpolation spaces of the couples `(ℓ_{-1}, ℓ_1)` and `(ℓ_0, ℓ_2)` at `θ = 1 / 2`.
* **The interpolated order.** For `s₀ = 0`, `s₁ = 2` and `θ = 1 / 4` the interpolated order is
  `(1 - θ) s₀ + θ s₁ = 1 / 2`, not `3 / 2`, which the weights of the endpoints exchanged would give.
  The block at `j = 2` has interpolation norm `2 = 2 ^ (2 / 2)`, not `8 = 2 ^ (2 · 3 / 2)`, and the
  sequence `2 ^ (-j / 2)` lies in the interpolation space with `q = ∞`, although its weighted
  sequence `2 ^ j` of order `3 / 2` is unbounded (`exists_mem_kMethod_and_not_memℓp`).
* **The index `q` is not interchangeable.** The sequence of `N` unit weighted coefficients
  (`unitBlocks`) has weighted `ℓ¹` norm `N` (`eLpNorm_rpow_mul_unitBlocks_one`) and weighted `ℓ^∞`
  norm `1` (`eLpNorm_rpow_mul_unitBlocks_top`). So the two-sided bounds of the interpolation
  formula, applied with `q = 1` and with `q = ∞`, give interpolation norms growing like `N` and
  bounded, and no constant bounds the norm with `q = 1` by the norm with `q = ∞`
  (`not_exists_kMethodENorm_one_le_mul_kMethodENorm_top`). The Besov bounds must keep their own
  index `q`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.WeightedSequenceExample

open CompatibleCouple

variable {q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] {s₀ s₁ θ : ℝ}

/-- Over `𝕜 = ℝ` the weights of `weightedLp`, which act on `A` as scalars cast from `ℝ` to `𝕜`, act
on a real sequence by multiplication. -/
private theorem ofReal_smul_eq_mul (w a : ℕ → ℝ) :
    (fun j ↦ (RCLike.ofReal (w j) : ℝ) • a j) = fun j ↦ w j * a j :=
  rfl

/-! ### A single dyadic block -/

/-- In `ℓ^q_s`, the sequence with the single coefficient `1` at `j` has norm `2 ^ (s j)`: it is the
element `lp.single q j (2 ^ (s j))` of the first endpoint of a weighted couple. -/
theorem embed₀_single_and_norm_single (j : ℕ) :
    (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).embed₀ (lp.single (E := fun _ : ℕ ↦ ℝ) q₀ j ((2 : ℝ) ^ (s₀ * j))) =
        Pi.single j 1 ∧
      ‖lp.single (E := fun _ : ℕ ↦ ℝ) q₀ j ((2 : ℝ) ^ (s₀ * j))‖ = 2 ^ (s₀ * j) := by
  constructor
  · simpa using weightedLp_embed₀_single (𝕜 := ℝ) (q₀ := q₀) (q₁ := q₁) (s₀ := s₀) (s₁ := s₁) j
      (1 : ℝ)
  · rw [lp.norm_single (zero_lt_one.trans_le Fact.out), Real.norm_of_nonneg (by positivity)]

/-- At `j = 2`, the unit block has norm `1` in `ℓ^q_0` and `4` in `ℓ^q_1`. -/
example : ‖lp.single (E := fun _ : ℕ ↦ ℝ) q₀ 2 ((2 : ℝ) ^ ((0 : ℝ) * (2 : ℕ)))‖ = 1 ∧
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) q₀ 2 ((2 : ℝ) ^ ((1 : ℝ) * (2 : ℕ)))‖ = 4 := by
  rw [(embed₀_single_and_norm_single (q₁ := q₁) (s₁ := 0) 2).2,
    (embed₀_single_and_norm_single (q₁ := q₁) (s₁ := 0) 2).2]
  norm_num

/-- With `q = ∞` the interpolation norm of the unit block at `j` is `2 ^ (s_θ j)`, for every
`0 ≤ θ ≤ 1`: the constant `c_{θ,∞}` is `1`. -/
theorem kMethodENorm_top_of_eq_single (hθ : θ ∈ Icc 0 1)
    {u : (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).SumSpace} {j : ℕ}
    (hu : (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).sumSpaceEmbed u = Pi.single j 1) :
    (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).kMethodENorm θ ∞ u =
      ENNReal.ofReal (2 ^ (((1 - θ) * s₀ + θ * s₁) * j)) := by
  rw [kMethodENorm_weightedLp_of_sumSpaceEmbed_eq_single hu, kMethodConst_top hθ, norm_one,
    mul_one, mul_one]

/-- At `j = 2` the unit block has interpolation norm `1` at the order `0`, in
`(ℓ_{-1}, ℓ_1)_{1/2,∞}`, and `4` at the order `1`, in `(ℓ_0, ℓ_2)_{1/2,∞}`. -/
example {u : (weightedLp ℝ ℝ q₀ q₁ (-1) 1).SumSpace}
    (hu : (weightedLp ℝ ℝ q₀ q₁ (-1) 1).sumSpaceEmbed u = Pi.single 2 1)
    {u' : (weightedLp ℝ ℝ q₀ q₁ 0 2).SumSpace}
    (hu' : (weightedLp ℝ ℝ q₀ q₁ 0 2).sumSpaceEmbed u' = Pi.single 2 1) :
    (weightedLp ℝ ℝ q₀ q₁ (-1) 1).kMethodENorm (1 / 2) ∞ u = 1 ∧
      (weightedLp ℝ ℝ q₀ q₁ 0 2).kMethodENorm (1 / 2) ∞ u' = 4 := by
  have hθ : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  rw [kMethodENorm_top_of_eq_single hθ hu, kMethodENorm_top_of_eq_single hθ hu']
  norm_num

/-! ### The interpolated order -/

/-- For `s₀ = 0`, `s₁ = 2` and `θ = 1 / 4` the interpolated order `(1 - θ) s₀ + θ s₁` is `1 / 2`,
not `3 / 2`. -/
example : (1 - 1 / 4 : ℝ) * 0 + 1 / 4 * 2 = 1 / 2 ∧ (1 - 1 / 4 : ℝ) * 0 + 1 / 4 * 2 ≠ 3 / 2 := by
  norm_num

/-- In `(ℓ_0, ℓ_2)_{1/4,∞}` the unit block at `j = 2` has norm `2 = 2 ^ (2 / 2)` of the order
`1 / 2`, not `8 = 2 ^ (2 · 3 / 2)` of the order `3 / 2`. -/
example {u : (weightedLp ℝ ℝ q₀ q₁ 0 2).SumSpace}
    (hu : (weightedLp ℝ ℝ q₀ q₁ 0 2).sumSpaceEmbed u = Pi.single 2 1) :
    (weightedLp ℝ ℝ q₀ q₁ 0 2).kMethodENorm (1 / 4) ∞ u = 2 ∧
      (weightedLp ℝ ℝ q₀ q₁ 0 2).kMethodENorm (1 / 4) ∞ u ≠ 8 := by
  rw [kMethodENorm_top_of_eq_single (by norm_num) hu]
  norm_num

/-- The sequence `2 ^ (-j / 2)` lies in the interpolation space `(ℓ^{q₀}_0, ℓ^{q₁}_2)_{1/4,∞}`,
whose weighted sequence `2 ^ (j / 2) 2 ^ (-j / 2) = 1` is bounded, but its weighted sequence
`2 ^ (3 j / 2) 2 ^ (-j / 2) = 2 ^ j` of the order `3 / 2` is unbounded. So the interpolation space
is `ℓ^∞_{1/2}` and not `ℓ^∞_{3/2}`. -/
theorem exists_mem_kMethod_and_not_memℓp :
    ∃ u : (weightedLp ℝ ℝ q₀ q₁ 0 2).SumSpace,
      (weightedLp ℝ ℝ q₀ q₁ 0 2).sumSpaceEmbed u = (fun j : ℕ ↦ (2 : ℝ) ^ (-(1 / 2 * j : ℝ))) ∧
      u ∈ (weightedLp ℝ ℝ q₀ q₁ 0 2).kMethod (1 / 4) ∞ ∧
      ¬Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (3 / 2 * j : ℝ) *
        (weightedLp ℝ ℝ q₀ q₁ 0 2).sumSpaceEmbed u j) ∞ := by
  have hθ : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hs : (0 : ℝ) ≠ 2 := by norm_num
  -- the weighted sequence of the order `1 / 2` is constant
  have hw : (fun j : ℕ ↦ (2 : ℝ) ^ (((1 - 1 / 4 : ℝ) * 0 + 1 / 4 * 2) * j) *
      (2 : ℝ) ^ (-(1 / 2 * j : ℝ))) = fun _ ↦ 1 := by
    funext j
    rw [← Real.rpow_add two_pos]
    norm_num
  obtain ⟨u, hu⟩ := mem_range_sumSpaceEmbed_weightedLp (𝕜 := ℝ) (q₀ := q₀) (q₁ := q₁) hs hθ
    ENNReal.top_ne_zero (a := fun j : ℕ ↦ (2 : ℝ) ^ (-(1 / 2 * j : ℝ))) (by
      rw [ofReal_smul_eq_mul, hw, eLpNorm_count_top]
      simp)
  refine ⟨u, hu, ?_, ?_⟩
  · rw [mem_kMethod_weightedLp_iff hs hθ le_top, hu]
    rw [ofReal_smul_eq_mul, hw, memℓp_infty_iff]
    exact ⟨1, by rintro _ ⟨j, rfl⟩; simp⟩
  · rw [hu, memℓp_infty_iff, not_bddAbove_iff]
    intro M
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt M one_lt_two
    refine ⟨_, ⟨j, rfl⟩, hj.trans_le (le_of_eq ?_)⟩
    dsimp only
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_add two_pos, ← Real.rpow_natCast]
    ring_nf

/-! ### The index `q` is not interchangeable -/

/-- The sequence whose weighted coefficients `2 ^ (s j) a j` are `1` for `j < N` and `0` for
`j ≥ N`. -/
noncomputable def unitBlocks (s : ℝ) (N j : ℕ) : ℝ :=
  if j < N then (2 : ℝ) ^ (-(s * j)) else 0

/-- The weighted coefficients of `unitBlocks s N` form the indicator of `{j | j < N}`. -/
theorem rpow_mul_unitBlocks (s : ℝ) (N : ℕ) :
    (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * unitBlocks s N j) = (Iio N).indicator fun _ ↦ 1 := by
  funext j
  by_cases hj : j < N
  · simp [unitBlocks, hj, ← Real.rpow_add two_pos]
  · simp [unitBlocks, hj]

/-- The `N` unit weighted coefficients have weighted `ℓ¹` norm `N`. -/
theorem eLpNorm_rpow_mul_unitBlocks_one (s : ℝ) (N : ℕ) :
    eLpNorm (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * unitBlocks s N j) 1 Measure.count = N := by
  rw [rpow_mul_unitBlocks, eLpNorm_indicator_const (measurableSet_Iio).nullMeasurableSet
    one_ne_zero ENNReal.one_ne_top, show (Iio N : Set ℕ) = ↑(Finset.range N) by ext; simp,
    Measure.count_apply_finset]
  simp

/-- For `N ≠ 0`, the `N` unit weighted coefficients have weighted `ℓ^∞` norm `1`. -/
theorem eLpNorm_rpow_mul_unitBlocks_top (s : ℝ) {N : ℕ} (hN : N ≠ 0) :
    eLpNorm (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * unitBlocks s N j) ∞ Measure.count = 1 := by
  rw [rpow_mul_unitBlocks, eLpNorm_indicator_const' (measurableSet_Iio).nullMeasurableSet
    (by simpa using hN) ENNReal.top_ne_zero]
  simp

/-- **The interpolation norms with `q = 1` and `q = ∞` are not equivalent.** For distinct weights
`s₀ ≠ s₁` and `0 < θ < 1` no finite constant `C` satisfies `‖u‖_{θ,1} ≤ C ‖u‖_{θ,∞}` on the sum
space of `(ℓ^{q₀}_{s₀}, ℓ^{q₁}_{s₁})`: on the `N` unit weighted coefficients of the order `s_θ` the
left side is at least a fixed multiple of `N`, the right side at most a fixed constant. -/
theorem not_exists_kMethodENorm_one_le_mul_kMethodENorm_top (hs : s₀ ≠ s₁) (hθ : θ ∈ Ioo 0 1) :
    ¬∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).SumSpace,
      (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).kMethodENorm θ 1 u ≤
        C * (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).kMethodENorm θ ∞ u := by
  rintro ⟨C, hC, hle⟩
  -- the constants of the lower bound with `q = 1` and of the upper bound with `q = ∞`, taken from
  -- `ofReal_mul_eLpNorm_le_kMethodENorm_weightedLp` and `kMethodENorm_weightedLp_le`
  obtain ⟨c, hc, hlow⟩ : ∃ c ≠ 0, ∀ u : (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).SumSpace,
      c * eLpNorm (fun j : ℕ ↦ (2 : ℝ) ^ (((1 - θ) * s₀ + θ * s₁) * j) *
        (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).sumSpaceEmbed u j) 1 Measure.count ≤
        (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).kMethodENorm θ 1 u := by
    refine ⟨_, ?_, fun u ↦ by simpa only [ofReal_smul_eq_mul] using
      ofReal_mul_eLpNorm_le_kMethodENorm_weightedLp (q := 1) hs hθ.1.le u⟩
    exact (ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos (mul_pos
      (abs_pos.2 (sub_ne_zero.2 hs.symm)) (Real.log_pos one_lt_two)) _) (by positivity))).ne'
  obtain ⟨B, hB, hup⟩ : ∃ B ≠ ∞, ∀ u : (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).SumSpace,
      (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).kMethodENorm θ ∞ u ≤
        B * eLpNorm (fun j : ℕ ↦ (2 : ℝ) ^ (((1 - θ) * s₀ + θ * s₁) * j) *
          (weightedLp ℝ ℝ q₀ q₁ s₀ s₁).sumSpaceEmbed u j) ∞ Measure.count := by
    refine ⟨_, ?_, fun u ↦ by simpa only [ofReal_smul_eq_mul] using
      kMethodENorm_weightedLp_le hs hθ le_top u⟩
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by simp) ENNReal.ofReal_ne_top)
      (kMethodConst_lt_top hθ 1).ne
  -- every `N ≠ 0` satisfies `c N ≤ C B`
  have key (N : ℕ) (hN : N ≠ 0) : c * N ≤ C * B := by
    obtain ⟨u, hu⟩ := mem_range_sumSpaceEmbed_weightedLp (𝕜 := ℝ) (q₀ := q₀) (q₁ := q₁) hs hθ
      ENNReal.top_ne_zero (a := unitBlocks ((1 - θ) * s₀ + θ * s₁) N) (by
        rw [ofReal_smul_eq_mul, eLpNorm_rpow_mul_unitBlocks_top _ hN]
        exact ENNReal.one_lt_top)
    have hlow := hlow u
    have hup := hup u
    rw [hu, eLpNorm_rpow_mul_unitBlocks_one] at hlow
    rw [hu, eLpNorm_rpow_mul_unitBlocks_top _ hN, mul_one] at hup
    exact hlow.trans ((hle u).trans (by gcongr))
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (ENNReal.mul_ne_top hC hB) hc)
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  rw [ENNReal.div_lt_iff (Or.inl hc) (Or.inr (ENNReal.mul_ne_top hC hB))] at hN
  exact absurd hN (not_lt.2 (by rw [mul_comm]; exact key N hN0))

end TauCeti.WeightedSequenceExample
