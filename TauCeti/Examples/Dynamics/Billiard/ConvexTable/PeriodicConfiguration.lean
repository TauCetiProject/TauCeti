/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.MaximalOrbit
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Periodic configurations of the circle: checks

Checks for `TauCeti.ConvexTable.IsPeriodicConfiguration` and
`TauCeti.ConvexTable.configurationPerimeter` on the circle `TauCeti.ConvexTable.circle R` of radius
`R`, for `0 < p < q`:

* the periodic configurations of type `(p, q)` are exactly the configurations with equal gaps
  `2πRp/q`, a circle of configurations modulo translation;
* these have perimeter `2Rq sin(πp/q)`, which is the maximum of the perimeter over all
  configurations of type `(p, q)`. On the unit circle it is `4` for `(1, 2)` (the diameters), `3√3`
  for `(1, 3)` and `(2, 3)` (the two orientations of the equilateral triangles), `4√2` for `(1, 4)`
  (the squares) and `8` for `(2, 4)` (the doubled diameters);
* the triangle with vertices at `0`, `π/2`, `π` is not a periodic configuration of the unit circle.

The requirement that the gaps lie in the open interval `(0, ℓ)`, which excludes collapsed chords,
and the condition `q ≥ 1` are not consequences of the other conditions: the collapsed sequence of
type `(1, 3)` with `s₀ = s₁ = s₂ = 0`, whose gaps are `0`, `0`, `ℓ`, satisfies the reflection law,
since all its chords vanish, and so does the sequence `s_j = jπ√2` of the unit circle, with
`p = q = 0`.
-/

public section

noncomputable section

open Set TauCeti ConvexTable
open scoped RealInnerProductSpace

namespace TauCeti.Examples.ConvexTablePeriodicConfiguration

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)] {p q : ℕ} {s : ℤ → ℝ}

/-- The two tangential components of a chord of the circle with gap `2Rδ` are both `cos δ`. -/
theorem inner_deriv_chordDir_circle {s t : ℝ} (ht : t ∈ Ioo s (s + 2 * Real.pi * R)) :
    ⟪deriv (circle R) s, (circle R).chordDir s t⟫ = Real.cos ((t - s) / (2 * R)) ∧
      ⟪deriv (circle R) t, (circle R).chordDir s t⟫ = Real.cos ((t - s) / (2 * R)) := by
  have hR : 0 < R := Real.pos_of_fact_two_pi_mul_pos
  have hδ : (t - s) / (2 * R) ∈ Ioo 0 Real.pi := by
    refine ⟨div_pos (sub_pos.2 ht.1) (by positivity), ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    linarith [ht.2]
  have hF := billiardLift_circle R s hδ
  rw [mul_div_cancel₀ _ (by positivity : (2 * R) ≠ 0), add_sub_cancel] at hF
  have h₁ := (circle R).hasDerivAt_chordLength_left (s := s) hδ
  have h₂ := (circle R).hasDerivAt_chordLength_right (s := s) hδ
  rw [hF] at h₁ h₂
  exact ⟨neg_injective (((circle R).hasDerivAt_chordLength_left_of_mem_Ioo ht).unique h₁),
    ((circle R).hasDerivAt_chordLength_right_of_mem_Ioo ht).unique h₂⟩

/-- **The periodic configurations of the circle** of type `(p, q)`, `0 < p < q`, are exactly the
configurations with equal gaps. -/
theorem isPeriodicConfiguration_circle_iff (hp : 0 < p) (hpq : p < q) :
    (circle R).IsPeriodicConfiguration p q s ↔
      ∃ c, s = equalGapConfiguration (2 * Real.pi * R) p q c := by
  have hR : 0 < R := Real.pos_of_fact_two_pi_mul_pos
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (hp.trans hpq).ne'
  constructor
  · intro h
    have hgap (j : ℤ) : s (j + 1) - s j = s j - s (j - 1) := by
      have h₁ := h.apply_add_one_mem_Ioo (j - 1)
      have h₂ := h.apply_add_one_mem_Ioo j
      rw [sub_add_cancel] at h₁
      have hr := h.inner_deriv_chordDir_eq j
      rw [(inner_deriv_chordDir_circle R h₁).2, (inner_deriv_chordDir_circle R h₂).1] at hr
      have hmem {a b : ℝ} (hb : b ∈ Ioo a (a + 2 * Real.pi * R)) :
          (b - a) / (2 * R) ∈ Icc 0 Real.pi := by
        refine ⟨div_nonneg (sub_nonneg.2 hb.1.le) (by positivity), ?_⟩
        rw [div_le_iff₀ (by positivity)]
        linarith [hb.2]
      exact ((div_left_inj₀ (by positivity)).1 (Real.injOn_cos (hmem h₁) (hmem h₂) hr)).symm
    have hconst (j : ℤ) : s (j + 1) - s j = s 1 - s 0 := by
      induction j using Int.induction_on with
      | zero => rw [zero_add]
      | succ j ih => rw [hgap, add_sub_cancel_right, ih]
      | pred j ih => rw [← ih, hgap (-j), sub_add_cancel]
    have hlin (j : ℤ) : s j = s 0 + j * (s 1 - s 0) := by
      induction j using Int.induction_on with
      | zero => simp
      | succ j ih =>
        push_cast at ih ⊢
        linarith [hconst j]
      | pred j ih =>
        have := hconst (-j - 1)
        rw [sub_add_cancel] at this
        push_cast at ih ⊢
        linarith
    refine ⟨s 0, funext fun j => ?_⟩
    have h₀ := h.apply_add_natCast 0
    rw [zero_add, hlin q, add_right_inj, Int.cast_natCast] at h₀
    rw [hlin, equalGapConfiguration_apply, ← h₀, mul_div_cancel_left₀ _ hq]
  · rintro ⟨c, rfl⟩
    have hD := equalGapConfiguration_mem (Fact.out : 0 < 2 * Real.pi * R) hp hpq c
    refine isPeriodicConfiguration_iff.2 ⟨hp.trans hpq, hD, fun j => ?_⟩
    replace hD := (mem_birkhoffConfigurations.1 hD).2
    have h₁ := hD (j - 1)
    rw [sub_add_cancel] at h₁
    rw [(inner_deriv_chordDir_circle R h₁).2, (inner_deriv_chordDir_circle R (hD j)).1]
    simp only [equalGapConfiguration_apply]
    push_cast
    congr 2
    ring

/-- **The maximal perimeter on the circle**: every configuration of type `(p, q)` has perimeter at
most `2Rq sin(πp/q)`. -/
theorem configurationPerimeter_circle_le (hq : 0 < q)
    (hs : s ∈ closedBirkhoffConfigurations (2 * Real.pi * R) p q) :
    (circle R).configurationPerimeter q s ≤ 2 * R * q * Real.sin (Real.pi * p / q) := by
  have hR : 0 < R := Real.pos_of_fact_two_pi_mul_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hs₁, hs₂⟩ := mem_closedBirkhoffConfigurations.1 hs
  have hmem (j : ℤ) : (s (j + 1) - s j) / (2 * R) ∈ Icc 0 Real.pi := by
    refine ⟨div_nonneg (sub_nonneg.2 (hs₂ j).1) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith [(hs₂ j).2]
  have hW : (circle R).configurationPerimeter q s =
      ∑ j ∈ Finset.range q, 2 * R * Real.sin ((s (j + 1) - s j) / (2 * R)) := by
    rw [configurationPerimeter_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hn := StrictConvexBilliardTable.norm_circle_sub (hR := hR) (s j) (s (j + 1))
    rw [StrictConvexBilliardTable.circle_apply, StrictConvexBilliardTable.circle_apply] at hn
    rw [chordLength_def, circle_apply, circle_apply, hn,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hmem j).1 (hmem j).2)]
  have hjensen := strictConcaveOn_sin_Icc.concaveOn.le_map_sum (t := Finset.range q)
    (w := fun _ => (q : ℝ)⁻¹) (p := fun j : ℕ => (s (j + 1) - s j) / (2 * R))
    (fun _ _ => by positivity) (by simp [hq'.ne']) (fun j _ => hmem j)
  have htel : ∑ j ∈ Finset.range q, (s (j + 1) - s j) = p * (2 * Real.pi * R) := by
    have h := Finset.sum_range_sub (fun j : ℕ => s j) q
    push_cast at h
    have h₀ := mem_quasiPeriodicSequences.1 hs₁ 0
    rw [zero_add] at h₀
    rw [h, h₀, add_sub_cancel_left]
  simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, htel] at hjensen
  rw [hW, ← Finset.mul_sum, mul_assoc (2 * R)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inv_mul_le_iff₀ hq'] at hjensen
  convert hjensen using 3
  field_simp

/-- The configurations with equal gaps have perimeter `2Rq sin(πp/q)`, the maximal one. -/
theorem configurationPerimeter_circle_equalGapConfiguration (hp : 0 < p) (hpq : p < q) (c : ℝ) :
    (circle R).configurationPerimeter q (equalGapConfiguration (2 * Real.pi * R) p q c) =
      2 * R * q * Real.sin (Real.pi * p / q) := by
  have hR : 0 < R := Real.pos_of_fact_two_pi_mul_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast hp.trans hpq
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hterm (j : ℕ) : (circle R).chordLength (equalGapConfiguration (2 * Real.pi * R) p q c j)
      (equalGapConfiguration (2 * Real.pi * R) p q c (j + 1)) =
        2 * R * Real.sin (Real.pi * p / q) := by
    have hn := StrictConvexBilliardTable.norm_circle_sub (hR := hR)
      (equalGapConfiguration (2 * Real.pi * R) p q c j)
      (equalGapConfiguration (2 * Real.pi * R) p q c (j + 1))
    rw [StrictConvexBilliardTable.circle_apply, StrictConvexBilliardTable.circle_apply] at hn
    have hg : (equalGapConfiguration (2 * Real.pi * R) p q c (j + 1) -
        equalGapConfiguration (2 * Real.pi * R) p q c j) / (2 * R) = Real.pi * p / q := by
      simp only [equalGapConfiguration_apply]
      push_cast
      field_simp
      ring
    rw [chordLength_def, circle_apply, circle_apply, hn, hg, abs_of_nonneg]
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [div_le_iff₀ hq]
    exact mul_le_mul_of_nonneg_left hpq'.le Real.pi_pos.le
  rw [configurationPerimeter_def, Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

section UnitCircle

/-- The unit circle has positive perimeter. -/
local instance fact_two_pi_mul_one_pos : Fact (0 < 2 * Real.pi * 1) := ⟨by positivity⟩

/-- Type `(1, 2)`: the diameters of the unit circle have perimeter `4`. -/
example (c : ℝ) : (circle 1).configurationPerimeter 2
    (equalGapConfiguration (2 * Real.pi * 1) 1 2 c) = 4 := by
  rw [configurationPerimeter_circle_equalGapConfiguration 1 one_pos one_lt_two]
  norm_num

/-- Type `(1, 3)`: the equilateral triangles have perimeter `3√3`. -/
example (c : ℝ) : (circle 1).configurationPerimeter 3
    (equalGapConfiguration (2 * Real.pi * 1) 1 3 c) = 3 * √3 := by
  rw [configurationPerimeter_circle_equalGapConfiguration 1 one_pos (by norm_num)]
  norm_num
  ring

/-- Type `(2, 3)`: the equilateral triangles traversed backwards have perimeter `3√3`. -/
example (c : ℝ) : (circle 1).configurationPerimeter 3
    (equalGapConfiguration (2 * Real.pi * 1) 2 3 c) = 3 * √3 := by
  rw [configurationPerimeter_circle_equalGapConfiguration 1 two_pos (by norm_num),
    show Real.pi * (2 : ℕ) / (3 : ℕ) = Real.pi - Real.pi / 3 by push_cast; ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast
  ring

/-- Type `(1, 4)`: the squares have perimeter `4√2`, less than the doubled diameters of type
`(2, 4)`. -/
example (c : ℝ) : (circle 1).configurationPerimeter 4
    (equalGapConfiguration (2 * Real.pi * 1) 1 4 c) = 4 * √2 := by
  rw [configurationPerimeter_circle_equalGapConfiguration 1 one_pos (by norm_num)]
  norm_num
  ring

/-- Type `(2, 4)`: the doubled diameters have perimeter `8`. -/
example (c : ℝ) : (circle 1).configurationPerimeter 4
    (equalGapConfiguration (2 * Real.pi * 1) 2 4 c) = 8 := by
  rw [configurationPerimeter_circle_equalGapConfiguration 1 two_pos (by norm_num),
    show Real.pi * (2 : ℕ) / (4 : ℕ) = Real.pi / 2 by push_cast; ring, Real.sin_pi_div_two]
  norm_num

/-- The triangle with vertices at the parameters `0`, `π/2`, `π` of the unit circle is a
configuration of type `(1, 3)`, but not a periodic one: its gaps are `π/2`, `π/2`, `π`. -/
example : ¬(circle 1).IsPeriodicConfiguration 1 3
    (quasiPeriodicExtend (2 * Real.pi * 1) 1 ![0, Real.pi / 2, Real.pi]) := by
  rw [isPeriodicConfiguration_circle_iff 1 one_pos (by norm_num)]
  rintro ⟨c, hc⟩
  have h₀ := congrFun hc ((0 : Fin 3) : ℕ)
  have h₁ := congrFun hc ((1 : Fin 3) : ℕ)
  rw [quasiPeriodicExtend_coe, equalGapConfiguration_apply] at h₀ h₁
  simp at h₀ h₁
  linarith [Real.pi_pos]

/-- The condition `q ≥ 1`: on the unit circle the sequence `s_j = jπ√2` has gaps in `(0, 2π)` and
satisfies the reflection law at every vertex, and `s (j + 0) = s j + 0`, but it is not a periodic
configuration of type `(0, 0)`. -/
example : let s : ℤ → ℝ := fun j => j * (Real.pi * √2)
    s ∈ birkhoffConfigurations (2 * Real.pi * 1) 0 0 ∧
      (∀ j : ℤ, ⟪deriv (circle 1) (s j), (circle 1).chordDir (s (j - 1)) (s j)⟫ =
        ⟪deriv (circle 1) (s j), (circle 1).chordDir (s j) (s (j + 1))⟫) ∧
      ¬(circle 1).IsPeriodicConfiguration 0 0 s := by
  intro s
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  have hgap (j : ℤ) : s (j + 1) ∈ Ioo (s j) (s j + 2 * Real.pi * 1) := by
    simp only [s]
    push_cast
    constructor <;> nlinarith [Real.pi_pos, Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2)]
  refine ⟨mem_birkhoffConfigurations.2 ⟨mem_quasiPeriodicSequences.2 fun j => by simp, hgap⟩,
    fun j => ?_, fun h => h.pos.false⟩
  have h₁ := hgap (j - 1)
  rw [sub_add_cancel] at h₁
  rw [(inner_deriv_chordDir_circle 1 h₁).2, (inner_deriv_chordDir_circle 1 (hgap j)).1]
  simp only [s]
  push_cast
  congr 2
  ring

end UnitCircle

section Table

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- Type `(1, 2)`: the perimeter is `W = 2 L(s₀, s₁)`. -/
example (hs : s ∈ quasiPeriodicSequences ℓ p 2) :
    T.configurationPerimeter 2 s = 2 * T.chordLength (s 0) (s 1) := by
  have h₀ := mem_quasiPeriodicSequences.1 hs 0
  have h := T.chordLength_add_int_mul (s 1) (s 0) 0 p
  rw [Int.cast_natCast, ← h₀, Int.cast_zero, zero_mul, add_zero, zero_add] at h
  rw [configurationPerimeter_def, Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_one,
    Nat.cast_zero, zero_add, one_add_one_eq_two, two_mul]
  exact congrArg _ (h.trans (T.chordLength_comm _ _))

/-- The gap conditions: the collapsed sequence of type `(1, 3)` with `s₀ = s₁ = s₂ = 0`, `s₃ = ℓ`
satisfies the reflection law, because all its chords vanish, but it is not a periodic
configuration. -/
example : let s := quasiPeriodicExtend ℓ 1 (0 : Fin 3 → ℝ)
    s ∈ closedBirkhoffConfigurations ℓ 1 3 ∧
      (∀ j : ℤ, ⟪deriv T (s j), T.chordDir (s (j - 1)) (s j)⟫ =
        ⟪deriv T (s j), T.chordDir (s j) (s (j + 1))⟫) ∧
      ¬T.IsPeriodicConfiguration 1 3 s := by
  intro s
  have hℓ : 0 < ℓ := Fact.out
  have hs (j : ℤ) : s j = (j / 3 : ℤ) * ℓ := by simp [s, quasiPeriodicExtend_apply]
  have hz (i j : ℤ) : T.chordDir (s i) (s j) = 0 := by
    have h := T.chordDir_add_int_mul 0 0 (i / 3) (j / 3)
    rw [zero_add, zero_add] at h
    rw [hs, hs, h, chordDir_eq_inv_norm_smul, sub_self, smul_zero]
  refine ⟨mem_closedBirkhoffConfigurations.2 ⟨quasiPeriodicExtend_mem _, fun j => ?_⟩,
    fun j => by rw [hz, hz], fun h => ?_⟩
  · rw [hs, hs]
    have h : (j + 1) / 3 = j / 3 ∨ (j + 1) / 3 = j / 3 + 1 := by omega
    rcases h with h | h <;> rw [h]
    · exact ⟨le_rfl, by linarith⟩
    · push_cast
      exact ⟨by linarith, by linarith⟩
  · have := (h.apply_add_one_mem_Ioo 0).1
    rw [hs, hs] at this
    norm_num at this

end Table

end TauCeti.Examples.ConvexTablePeriodicConfiguration
