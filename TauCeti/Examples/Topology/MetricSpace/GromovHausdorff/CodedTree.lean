/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Topology.MetricSpace.RealTree.CodedTree
public import TauCeti.Topology.MetricSpace.GromovHausdorff.CodedTree
import TauCeti.Analysis.SpecialFunctions.Integrals.Hat
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter
import TauCeti.Topology.MetricSpace.RealTree.Unimodal
import TauCeti.Topology.UnitInterval.Distance

/-!
# Examples of Gromov–Hausdorff distances between coded trees

* The trees coded by `a` and `b` times the tent of height `1`, for `a, b ≥ 0`, are segments of
  lengths `a` and `b`, at distance `|a - b| / 2`. The formula for multiples of a coded tree fails
  for negative factors.
* Multiplying a nonnegative function by `1 + ε` moves its tree by at most `|ε| ‖g‖`.
* The constant `2` in the bound without roots `d_GH(T_g, T_h) ≤ 2 ‖g - h‖`
  (`TauCeti.ghDist_codedTree_le`) cannot be lowered for arbitrary continuous functions: there is
  equality for `h = 0` and the zigzag function `g` that goes from `1` down to `-1` and back to `1`.
* `L¹` convergence of the coding functions does not suffice for Gromov–Hausdorff convergence of the
  trees: the spikes of height `1` and base `[0, 1/n]`, for `n ≥ 1`, have integral `1/(2n)`, but they
  all code a segment of length `1`, at distance `1/2` from the point coded by `0`.
-/

public section

open GromovHausdorff MeasureTheory Metric Set unitInterval

namespace TauCeti.Examples.CodedTree

/-! ### Multiples of one function -/

/-- For `a, b ≥ 0`, the trees coded by `a` and `b` times the tent are at distance `|a - b| / 2`. -/
theorem ghDist_codedTree_smul_tent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ghDist (CodedTree (a • tent)) (CodedTree (b • tent)) = |a - b| / 2 := by
  rw [tent.ghDist_codedTree_smul_smul ha hb, diam_codedTree_tent, mul_one]

/-- Halving the tent moves its tree by `1 / 4`. -/
example : ghDist (CodedTree ((1 / 2 : ℝ) • tent)) (CodedTree tent) = 1 / 4 := by
  have h := ghDist_codedTree_smul_tent (a := 1 / 2) (b := 1) (by norm_num) zero_le_one
  rw [one_smul] at h
  rw [h]
  norm_num

/-- Multiplying a nonnegative function by `1 + ε`, for `ε` of any sign, moves its tree by at most
`|ε| ‖g‖`. -/
example {g : C(I, ℝ)} (hg : 0 ≤ g) (ε : ℝ) :
    ghDist (CodedTree ((1 + ε) • g)) (CodedTree g) ≤ |ε| * ‖g‖ := by
  have h := ghDist_codedTree_smul_smul_le hg (1 + ε) 1
  rwa [one_smul, add_sub_cancel_left] at h

/-- The factors have to be nonnegative: for the factors `-1` and `0` and the tent, the formula of
`ContinuousMap.ghDist_codedTree_smul_smul` would give `1 / 2`, but the distance is at least `1`. -/
example : |(-1 : ℝ) - 0| * diam (univ : Set (CodedTree tent)) / 2 = 1 / 2 ∧
    1 ≤ ghDist (CodedTree ((-1 : ℝ) • tent)) (CodedTree ((0 : ℝ) • tent)) := by
  refine ⟨by norm_num [diam_codedTree_tent], ?_⟩
  have hmin := ((-1 : ℝ) • tent).sub_two_mul_le_codingDist (s := 0) (t := 1) (r := half)
    (by simp [le_one'])
  have hdist := CodedTree.codingDist_le_diam ((-1 : ℝ) • tent) 0 1
  rw [zero_smul, ghDist_eq_diam_div_two_of_subsingleton]
  norm_num [tent_apply, -neg_smul] at hmin
  linarith

/-- Adding a constant to the coding function does not move the tree. -/
example (g : C(I, ℝ)) (c : ℝ) : ghDist (CodedTree g) (CodedTree (g + .const I c)) = 0 := by
  have h := g.ghDist_codedTree_le_two_mul_norm_add_const_sub (g + .const I c) c
  rw [sub_self, norm_zero, mul_zero] at h
  exact h.antisymm ghDist_nonneg

/-! ### The constant `2` is optimal -/

/-- The zigzag function `s ↦ |4 s - 2| - 1`, with values `1`, `-1`, `1` at `0`, `1/2`, `1` and
linear between these times. -/
noncomputable def zigzag : C(I, ℝ) :=
  ⟨fun s ↦ |4 * (s : ℝ) - 2| - 1, by fun_prop⟩

/-- The values of the zigzag function. -/
theorem zigzag_apply (s : I) : zigzag s = |4 * (s : ℝ) - 2| - 1 :=
  (rfl)

/-- The zigzag function is at most `1` in absolute value. -/
theorem norm_zigzag_le : ‖zigzag‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).2 fun s ↦ by
    have := nonneg s
    have := le_one s
    rw [zigzag_apply, Real.norm_eq_abs, abs_le]
    grind

/-- **The bound without roots is attained**: `d_GH(T_g, T_h) = 2 ‖g - h‖` for the zigzag function
`g` and `h = 0`. The ends of `T_g` are at distance `1 + 1 + 2 = 4`. -/
example : ghDist (CodedTree zigzag) (CodedTree 0) = 2 * ‖zigzag - 0‖ := by
  refine le_antisymm (ghDist_codedTree_le _ _) ?_
  have hmin := zigzag.sub_two_mul_le_codingDist (s := 0) (t := 1) (r := half) (by simp [le_one'])
  have hdist := CodedTree.codingDist_le_diam zigzag 0 1
  rw [ghDist_eq_diam_div_two_of_subsingleton, sub_zero]
  norm_num [zigzag_apply] at hmin
  linarith [norm_zigzag_le]

/-! ### `L¹` convergence of the coding functions does not suffice -/

/-- For `n ≥ 1`, the spike of height `1` and base `[0, 1/n]`: it is linear on `[0, 1/(2n)]` and on
`[1/(2n), 1/n]`, and vanishes on `[1/n, 1]`. For `n = 0` it is `0`. -/
noncomputable def spike (n : ℕ) : C(I, ℝ) :=
  ⟨fun s ↦ hatFunction (2 * n * (s : ℝ) - 1), by fun_prop⟩

/-- The values of the spike. -/
theorem spike_apply (n : ℕ) (s : I) : spike n s = hatFunction (2 * n * (s : ℝ) - 1) :=
  (rfl)

/-- The spike has integral `1 / (2 n)`. For `n = 0` both sides are `0`. -/
theorem integral_spike (n : ℕ) : ∫ s, spike n s = 1 / (2 * n) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [spike_apply, hatFunction_def]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hI : ∫ s, spike n s = ∫ x in (0 : ℝ)..1, hatFunction (2 * n * x - 1) := by
    simp only [intervalIntegral_eq_integral_unitInterval, spike_apply]
  rw [hI, intervalIntegral.integral_comp_mul_sub _ (by positivity),
    integral_hatFunction (by simp) (by linarith), smul_eq_mul, mul_one, one_div]

/-- For `n ≥ 1`, the tree coded by the spike is a segment of length `1`, whatever `n`. -/
theorem nonempty_isometryEquiv_codedTree_spike {n : ℕ} (hn : n ≠ 0) :
    Nonempty (CodedTree (spike n) ≃ᵢ Icc (0 : ℝ) 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hpos : (0 : ℝ) < 2 * n := by positivity
  -- the top of the spike is at the time `1 / (2 n)`
  let m : I := ⟨1 / (2 * n), by positivity, (div_le_one hpos).2 (by linarith)⟩
  have hm : 2 * n * (m : ℝ) = 1 := mul_one_div_cancel hpos.ne'
  have hmono : MonotoneOn (spike n) (Iic m) := fun s _ t ht hst ↦ by
    have h₁ : 2 * n * (s : ℝ) ≤ 2 * n * t := by gcongr
    have h₂ : 2 * n * (t : ℝ) ≤ 1 := hm ▸ by gcongr; exact ht
    rw [spike_apply, spike_apply, hatFunction_def, hatFunction_def]
    grind
  have hanti : AntitoneOn (spike n) (Ici m) := fun s hs t _ hst ↦ by
    have h₁ : 2 * n * (s : ℝ) ≤ 2 * n * t := by gcongr
    have h₂ : 1 ≤ 2 * n * (s : ℝ) := hm ▸ by gcongr; exact hs
    rw [spike_apply, spike_apply, hatFunction_def, hatFunction_def]
    grind
  obtain ⟨e, -⟩ := hmono.exists_isometryEquiv_codedTree_Icc_of_antitoneOn hanti
  have h0 : spike n 0 = 0 := by simp [spike_apply, hatFunction_def]
  have h1 : spike n 1 = 0 := by
    rw [spike_apply, hatFunction_eq_zero_iff, Icc.coe_one, mul_one]
    exact le_trans (by linarith) (le_abs_self _)
  have htop : spike n m = 1 := by rw [spike_apply, hm, sub_self, hatFunction_zero]
  rw [h0, h1, htop, min_self] at e
  exact ⟨e⟩

/-- The spikes tend to `0` in mean, but for `n ≥ 1` the trees they code stay at distance `1 / 2`
from the point coded by `0`. -/
example : Filter.Tendsto (fun n ↦ ∫ s, |spike n s|) Filter.atTop (nhds 0) ∧
    ∀ n ≠ 0, ghDist (CodedTree (spike n)) (CodedTree 0) = 1 / 2 := by
  constructor
  · have habs (n : ℕ) (s : I) : |spike n s| = spike n s := by
      rw [spike_apply, abs_of_nonneg (hatFunction_nonneg _)]
    simp only [habs, integral_spike, ← one_div_mul_one_div]
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  · intro n hn
    obtain ⟨e⟩ := nonempty_isometryEquiv_codedTree_spike hn
    rw [ghDist_eq_diam_div_two_of_subsingleton, e.diam_univ, unitInterval.diam_univ]

end TauCeti.Examples.CodedTree
