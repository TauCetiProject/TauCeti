/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import TauCeti.Analysis.ODE.Gluing

/-!
# The parameter field of a continuation of `δ cos (2 (θ - r))` on the circle

On the circle with angle `θ`, the functions `f_r(θ) = δ cos (2 (θ - r))` have, for `δ > 0`,
maxima at `r + j π` and minima at `r + π / 2 + j π`, and their negative gradient for the metric
`dθ²` is `2 δ sin (2 (θ - r)) ∂_θ`. A path `t ↦ r(t)` of rotations gives the continuation family
`f_{r(t)}`, and its positive parameter field on the cylinder `(θ, t)`, `0 < t < 1`, is

`W = 2 δ sin (2 (θ - r(t))) ∂_θ + t (1 - t²) ∂_t`

(`TauCeti.circleContinuationField`). Its zeros at `t = 0` and `t = 1` are the critical points of
the end functions, and the counts of its trajectories between them define the continuation map.
This family is the source of the circle continuation counterexamples of Morse homology: tracking
critical points along a path need not agree with the continuation map, and a path all of whose
slices are Morse–Smale need not give a transverse parameter field.

Since `t` increases along `W`, its trajectories in `0 < t < 1` are graphs of functions `Θ` of `t`
solving `Θ' = 2 δ sin (2 (Θ - r t)) / (t (1 - t²))` (`TauCeti.circleContinuationSlope`). This
file works with these graphs, and `TauCeti.hasDerivAt_circleContinuationField` turns such a graph
back into a trajectory of `W`. It proves the three dynamical facts about this equation used by the
counterexamples.

* **Drift bound.** Along any trajectory, between the levels `a` and `b` of `t` the angle moves by
  at most `2 |δ| ∫_a^b (t (1 - t²))⁻¹ dt`, whatever the path `r`
  (`TauCeti.abs_sub_le_integral_of_hasDerivWithinAt_circleContinuationSlope`). On the window
  `1/6 ≤ t ≤ 5/6` containing all variation of the paths, this makes the transition map move every
  lifted angle by less than `π / 12` once `2 δ T < π / 12`.
* **Trapping.** For `r = π ρ` with `ρ` nondecreasing, the relative angle `ψ = θ - π ρ(t)` solves
  `ψ' = 2 δ sin (2 ψ) / (t (1 - t²)) - π ρ'(t)`. When `2 δ > π ρ'(t) t (1 - t²)`, the strip
  `π / 4 ≤ ψ ≤ π / 2` is invariant (`TauCeti.mem_Icc_of_hasDerivWithinAt_circleContinuationSlope`).
  Its lower edge is a barrier for every slope `w (θ - r t) / (t (1 - t²))`: the relative angle
  cannot cross a level `c` downwards while `r'(t) t (1 - t²) < w c`
  (`TauCeti.le_sub_of_hasDerivWithinAt_div_mul_one_sub_sq`).
* **A non-transverse connection.** For the half-turn `r = π ρ`, where `ρ` is `C¹`,
  nondecreasing, `0` for `t ≤ 1/3` and `1` for `t ≥ 2/3`, some `δ > 0` gives a trajectory of `W`
  from the minimum `(π / 2, 0)` of the source function to the maximum `(π, 1)` of the target
  function (`TauCeti.exists_circleContinuationField_connection`). For `δ = 0` the trajectory
  leaving the source minimum ends at angle `π / 2`, while for large `δ` the trapping keeps its
  relative angle at least `π / 4`, so it ends above `π`; the angle at `t = 5/6` depends
  continuously on `δ`
  (`TauCeti.abs_sub_le_gronwallBound_of_hasDerivWithinAt_circleContinuationSlope`, from Grönwall's
  estimate for every slope `w (θ - r t) / (t (1 - t²))`,
  `TauCeti.abs_sub_le_gronwallBound_of_hasDerivWithinAt_div_mul_one_sub_sq`), and the
  intermediate value theorem gives an exact hit. Both ends are zeros of `W` with a
  one-dimensional unstable manifold: the linearization of `W` is `diag(-4 δ, 1)` at the source
  minimum and `diag(4 δ, -2)` at the target maximum
  (`TauCeti.hasFDerivAt_circleContinuationField_pi_div_two_zero`,
  `TauCeti.hasFDerivAt_circleContinuationField_pi_one`). A connection between two zeros of the
  same index has expected dimension `-1`, so `W` is not transverse, although every slice
  `f_{r(t)}` is a Morse function whose gradient flow on the circle is Morse–Smale.

On a window `[a, b] ⊆ (0, 1)` the slope is Lipschitz in the angle, uniformly in `t`, so solutions
through a given point are unique (`TauCeti.eqOn_of_hasDerivWithinAt_circleContinuationSlope`) and,
for a path continuous on the window, exist
(`TauCeti.exists_eq_forall_mem_Icc_hasDerivWithinAt_circleContinuationSlope`). So two solutions on
`0 < t < 1` agreeing at one parameter agree everywhere
(`TauCeti.eqOn_Ioo_of_hasDerivAt_circleContinuationSlope`), and solutions on the two sides of a
window glue with a solution on the window (`TauCeti.exists_eq_hasDerivAt_of_hasDerivWithinAt_Icc`).
For small `δ`, the trajectories preserving the Morse index of the end functions (from a source
minimum to a target minimum, and from a source maximum to a target maximum, where the index for `W`
drops by one) are classified by the basins of their ends in
`TauCeti.Analysis.Calculus.Morse.CircleContinuation.Basin`, which also excludes the same-index
connection from a source minimum to a target maximum.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1–4.2 (continuation maps).
-/

public section

open Filter Real Set Topology
open scoped NNReal

namespace TauCeti

/-- The angular velocity per unit of the parameter `t` of the parameter field of the continuation
family `δ cos (2 (θ - r t))`: `2 δ sin (2 (θ - r t)) / (t (1 - t²))`. The graph of a solution of
`Θ' = circleContinuationSlope δ r t (Θ t)` is a trajectory of `TauCeti.circleContinuationField`
(`TauCeti.hasDerivAt_circleContinuationField`). -/
noncomputable def circleContinuationSlope (δ : ℝ) (r : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  2 * δ * sin (2 * (θ - r t)) / (t * (1 - t ^ 2))

/-- The positive parameter field `2 δ sin (2 (θ - r t)) ∂_θ + t (1 - t²) ∂_t` of the continuation
family `δ cos (2 (θ - r t))` on the circle, in the coordinates `(θ, t)` with lifted angle `θ`. -/
noncomputable def circleContinuationField (δ : ℝ) (r : ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (2 * δ * sin (2 * (x.1 - r x.2)), x.2 * (1 - x.2 ^ 2))

theorem circleContinuationSlope_def (δ : ℝ) (r : ℝ → ℝ) (t θ : ℝ) :
    circleContinuationSlope δ r t θ = 2 * δ * sin (2 * (θ - r t)) / (t * (1 - t ^ 2)) := (rfl)

@[simp]
theorem circleContinuationField_apply (δ : ℝ) (r : ℝ → ℝ) (θ t : ℝ) :
    circleContinuationField δ r (θ, t) = (2 * δ * sin (2 * (θ - r t)), t * (1 - t ^ 2)) := (rfl)

/-- The coefficient `t (1 - t²)` of `∂_t` is positive for `0 < t < 1`. -/
private theorem baseSpeed_pos {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) : 0 < t * (1 - t ^ 2) := by
  have : t ^ 2 < 1 := by nlinarith
  positivity

/-- On the window `1/3 ≤ t ≤ 5/6` the coefficient `t (1 - t²)` stays above `1/4`. -/
private theorem quarter_le_baseSpeed {t : ℝ} (h₀ : 1 / 3 ≤ t) (h₁ : t ≤ 5 / 6) :
    1 / 4 ≤ t * (1 - t ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h₀) (sub_nonneg.2 h₁)]

/-- The graph of a solution of `Θ' = circleContinuationSlope δ r t (Θ t)`, followed along a
solution of `t' = t (1 - t²)` in `0 < t < 1`, is a trajectory of the parameter field. -/
theorem hasDerivAt_circleContinuationField {δ : ℝ} {r Θ τ : ℝ → ℝ} {s : ℝ}
    (hτ : HasDerivAt τ (τ s * (1 - τ s ^ 2)) s) (hτ₀ : 0 < τ s) (hτ₁ : τ s < 1)
    (hΘ : HasDerivAt Θ (circleContinuationSlope δ r (τ s) (Θ (τ s))) (τ s)) :
    HasDerivAt (fun s ↦ (Θ (τ s), τ s))
      (circleContinuationField δ r (Θ (τ s), τ s)) s := by
  have hm := (baseSpeed_pos hτ₀ hτ₁).ne'
  have hv : circleContinuationField δ r (Θ (τ s), τ s) =
      (circleContinuationSlope δ r (τ s) (Θ (τ s)) * (τ s * (1 - τ s ^ 2)),
        τ s * (1 - τ s ^ 2)) := by
    rw [circleContinuationField_apply, circleContinuationSlope_def, div_mul_cancel₀ _ hm]
  rw [hv]
  exact (hΘ.comp s hτ).prodMk hτ

/-- The slope is bounded by `2 |δ| / (t (1 - t²))`. -/
theorem abs_circleContinuationSlope_le (δ : ℝ) (r : ℝ → ℝ) {t : ℝ} (h₀ : 0 < t)
    (h₁ : t < 1) (θ : ℝ) :
    |circleContinuationSlope δ r t θ| ≤ 2 * |δ| * (t * (1 - t ^ 2))⁻¹ := by
  have hm := baseSpeed_pos h₀ h₁
  rw [circleContinuationSlope_def, abs_div, abs_of_pos hm, div_eq_mul_inv]
  gcongr
  rw [abs_mul, abs_mul, abs_two]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

/-- **Drift bound for the continuation trajectories.** Along a solution of
`Θ' = circleContinuationSlope δ r t (Θ t)` on `[a, b] ⊆ (0, 1)`, the angle moves by at most
`2 |δ| ∫_a^b (t (1 - t²))⁻¹ dt`, for every path `r`. -/
theorem abs_sub_le_integral_of_hasDerivWithinAt_circleContinuationSlope {δ : ℝ} {r Θ : ℝ → ℝ}
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hΘ : ∀ t ∈ Icc a b, HasDerivWithinAt Θ (circleContinuationSlope δ r t (Θ t)) (Icc a b) t) :
    |Θ b - Θ a| ≤ 2 * |δ| * ∫ t in a..b, (t * (1 - t ^ 2))⁻¹ := by
  have hmem : ∀ t ∈ Icc a b, 0 < t ∧ t < 1 := fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hd : ∀ t ∈ Ioo a b, HasDerivAt Θ (circleContinuationSlope δ r t (Θ t)) t := fun t ht ↦
    (hΘ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hB : ContinuousOn (fun t : ℝ ↦ (t * (1 - t ^ 2))⁻¹) (Icc a b) := fun t ht ↦ by
    have hc : ContinuousAt (fun t : ℝ ↦ t * (1 - t ^ 2)) t := by fun_prop
    exact (hc.inv₀ (baseSpeed_pos (hmem t ht).1 (hmem t ht).2).ne').continuousWithinAt
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine norm_sub_le_integral_of_norm_deriv_le_of_le hab (fun t ht ↦ (hΘ t ht).continuousWithinAt)
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall fun t ht ↦ ?_) ((continuousOn_const.mul hB).intervalIntegrable_of_Icc hab)
  rw [(hd t ht).deriv, Real.norm_eq_abs]
  exact abs_circleContinuationSlope_le δ r (hmem t (Ioo_subset_Icc_self ht)).1
    (hmem t (Ioo_subset_Icc_self ht)).2 _

/-- Along a solution of `Θ' = circleContinuationSlope δ (π ρ) t (Θ t)` on `[a, b] ⊆ (0, 1)`, the
relative angle `ψ = Θ - π ρ` has right derivative `2 δ sin (2 ψ) / (t (1 - t²)) - π ρ'`. -/
private theorem hasDerivWithinAt_sub_of_hasDerivWithinAt_circleContinuationSlope {δ : ℝ}
    {ρ ρ' Θ : ℝ → ℝ} {a b : ℝ} (hρ : ∀ t ∈ Icc a b, HasDerivAt ρ (ρ' t) t)
    (hΘ : ∀ t ∈ Icc a b,
      HasDerivWithinAt Θ (circleContinuationSlope δ (fun t ↦ π * ρ t) t (Θ t)) (Icc a b) t) :
    ∀ t ∈ Ico a b, HasDerivWithinAt (fun t ↦ Θ t - π * ρ t)
      (2 * δ * sin (2 * (Θ t - π * ρ t)) / (t * (1 - t ^ 2)) - π * ρ' t) (Ici t) t := by
  intro t ht
  have h := ((hΘ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)).sub
    (((hρ t (Ico_subset_Icc_self ht)).const_mul π).hasDerivWithinAt (s := Ici t))
  exact h.congr_deriv (by simp [circleContinuationSlope_def])

/-- **A barrier for the relative angle.** Let `Θ` solve `Θ' = w (Θ - r t) / (t (1 - t²))` on
`[a, b] ⊆ (0, 1)`, where `r` has derivative `r'`. If `r'(t) t (1 - t²) < w c` on `[a, b]`, then at
the level `c` the relative angle `Θ - r` increases, so it cannot cross `c` downwards: if it starts
at least `c`, it stays at least `c`. -/
theorem le_sub_of_hasDerivWithinAt_div_mul_one_sub_sq {w r r' Θ : ℝ → ℝ} {a b c : ℝ}
    (ha : 0 < a) (hb : b < 1) (hr : ∀ t ∈ Icc a b, HasDerivAt r (r' t) t)
    (hw : ∀ t ∈ Icc a b, r' t * (t * (1 - t ^ 2)) < w c)
    (hΘ : ∀ t ∈ Icc a b, HasDerivWithinAt Θ (w (Θ t - r t) / (t * (1 - t ^ 2))) (Icc a b) t)
    (h₀ : c ≤ Θ a - r a) :
    ∀ t ∈ Icc a b, c ≤ Θ t - r t := by
  have hψ (t : ℝ) (ht : t ∈ Ico a b) : HasDerivWithinAt (fun t ↦ -(Θ t - r t))
      (-(w (Θ t - r t) / (t * (1 - t ^ 2)) - r' t)) (Ici t) t :=
    (((hΘ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)).sub
      (hr t (Ico_subset_Icc_self ht)).hasDerivWithinAt).neg
  have hψc : ContinuousOn (fun t ↦ -(Θ t - r t)) (Icc a b) := fun t ht ↦
    ((hΘ t ht).continuousWithinAt.sub (hr t ht).continuousAt.continuousWithinAt).neg
  intro t ht
  -- Compare `-(Θ - r)` with the constant barrier `-c`, which it can only reach going down.
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun t ↦ -(Θ t - r t))
    (B := fun _ ↦ -c) (B' := fun _ ↦ 0) hψc hψ (neg_le_neg h₀) continuousOn_const
    (fun t _ ↦ hasDerivWithinAt_const _ _ _) (fun s hs hseq ↦ ?_) ht
  · linarith [key]
  · have hs' := Ico_subset_Icc_self hs
    have hm := baseSpeed_pos (ha.trans_le hs'.1) (hs'.2.trans_lt hb)
    rw [show Θ s - r s = c by linarith [hseq], neg_lt_zero, sub_pos, lt_div_iff₀ hm]
    exact hw s hs'

/-- The upper edge of the trapping strip: at `ψ = π / 2` we have `sin (2 ψ) = 0`, so the relative
angle cannot increase. The edge is pushed out by a linearly growing `ε (s - a + 1)`, beyond which
`sin (2 ψ) < 0` makes the crossing strict, and then `ε` tends to `0`. -/
private theorem sub_le_pi_div_two_of_hasDerivWithinAt_circleContinuationSlope {δ : ℝ}
    {ρ ρ' Θ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hδ : 0 ≤ δ)
    (hρ : ∀ t ∈ Icc a b, HasDerivAt ρ (ρ' t) t) (hρ' : ∀ t ∈ Icc a b, 0 ≤ ρ' t)
    (hΘ : ∀ t ∈ Icc a b,
      HasDerivWithinAt Θ (circleContinuationSlope δ (fun t ↦ π * ρ t) t (Θ t)) (Icc a b) t)
    (h₀ : Θ a - π * ρ a ≤ π / 2) :
    ∀ t ∈ Icc a b, Θ t - π * ρ t ≤ π / 2 := by
  have hψ := hasDerivWithinAt_sub_of_hasDerivWithinAt_circleContinuationSlope hρ hΘ
  have hψc : ContinuousOn (fun t ↦ Θ t - π * ρ t) (Icc a b) := fun t ht ↦
    (hΘ t ht).continuousWithinAt.sub ((hρ t ht).continuousAt.continuousWithinAt.const_mul π)
  intro t ht
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hba : 0 < b - a + 1 := by linarith [ht.1.trans ht.2]
  set ε := min η (π / 4) / (b - a + 1)
  have hε0 : 0 < ε := div_pos (lt_min hη (by positivity)) hba
  have hεb : ε * (b - a + 1) = min η (π / 4) := div_mul_cancel₀ _ hba.ne'
  have hB : ∀ s, HasDerivAt (fun s ↦ π / 2 + ε * (s - a + 1)) ε s := fun s ↦ by
    simpa using ((((hasDerivAt_id s).sub_const a).add_const 1).const_mul ε).const_add (π / 2)
  have key := image_le_of_deriv_right_lt_deriv_boundary' (B := fun s ↦ π / 2 + ε * (s - a + 1))
    (B' := fun _ ↦ ε) hψc hψ (by simp only [sub_self, zero_add, mul_one]; linarith)
    (fun s _ ↦ (hB s).continuousAt.continuousWithinAt) (fun s _ ↦ (hB s).hasDerivWithinAt)
    (fun s hs hseq ↦ ?_) ht
  · have : ε * (t - a + 1) ≤ η := by
      calc ε * (t - a + 1) ≤ ε * (b - a + 1) := by gcongr; exact ht.2
        _ ≤ η := hεb ▸ min_le_left _ _
    linarith
  · have hs' := Ico_subset_Icc_self hs
    have hm := baseSpeed_pos (ha.trans_le hs'.1) (hs'.2.trans_lt hb)
    have hlo : 0 < ε * (s - a + 1) := mul_pos hε0 (by linarith [hs.1])
    have hhi : ε * (s - a + 1) ≤ π / 4 := by
      calc ε * (s - a + 1) ≤ ε * (b - a + 1) := by gcongr; exact hs.2.le
        _ ≤ π / 4 := hεb ▸ min_le_right _ _
    have hsin : sin (2 * (Θ s - π * ρ s)) < 0 := by
      rw [← sin_sub_two_pi]
      refine sin_neg_of_neg_of_neg_pi_lt ?_ ?_ <;> nlinarith [pi_pos]
    have h1 : 2 * δ * sin (2 * (Θ s - π * ρ s)) / (s * (1 - s ^ 2)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsin.le) hm.le
    linarith [mul_nonneg pi_pos.le (hρ' s hs')]

/-- **Trapping in the strip `π / 4 ≤ θ - π ρ(t) ≤ π / 2`.** Let `ρ` be nondecreasing with
derivative `ρ'` on `[a, b] ⊆ (0, 1)`, and let `2 δ > π ρ'(t) t (1 - t²)` there. A solution of
`Θ' = circleContinuationSlope δ (π ρ) t (Θ t)` whose relative angle `Θ - π ρ` starts in
`[π / 4, π / 2]` keeps it there. At the lower edge `sin (2 ψ) = 1` and the hypothesis makes the
relative angle increase; at the upper edge `sin (2 ψ) = 0` and it cannot increase. -/
theorem mem_Icc_of_hasDerivWithinAt_circleContinuationSlope {δ : ℝ} {ρ ρ' Θ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) (hρ : ∀ t ∈ Icc a b, HasDerivAt ρ (ρ' t) t)
    (hρ' : ∀ t ∈ Icc a b, 0 ≤ ρ' t) (hδ : ∀ t ∈ Icc a b, π * ρ' t * (t * (1 - t ^ 2)) < 2 * δ)
    (hΘ : ∀ t ∈ Icc a b,
      HasDerivWithinAt Θ (circleContinuationSlope δ (fun t ↦ π * ρ t) t (Θ t)) (Icc a b) t)
    (h₀ : Θ a - π * ρ a ∈ Icc (π / 4) (π / 2)) :
    ∀ t ∈ Icc a b, Θ t - π * ρ t ∈ Icc (π / 4) (π / 2) := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hδ0 : 0 ≤ δ := by
    have h := hδ a (left_mem_Icc.2 hab)
    have : 0 ≤ π * ρ' a * (a * (1 - a ^ 2)) := mul_nonneg
      (mul_nonneg pi_pos.le (hρ' a (left_mem_Icc.2 hab))) (baseSpeed_pos ha (hab.trans_lt hb)).le
    linarith
  -- At the lower edge `ψ = π / 4` of the strip, the slope is `2 δ sin (π / 2) = 2 δ`.
  have hlo := le_sub_of_hasDerivWithinAt_div_mul_one_sub_sq (w := fun ψ ↦ 2 * δ * sin (2 * ψ))
    (r := fun t ↦ π * ρ t) (r' := fun t ↦ π * ρ' t) ha hb (fun t ht ↦ (hρ t ht).const_mul π)
    (fun t ht ↦ by
      simpa only [show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two, mul_one] using hδ t ht)
    (fun t ht ↦ by simpa only [circleContinuationSlope_def] using hΘ t ht) h₀.1
  exact ⟨hlo t ht,
    sub_le_pi_div_two_of_hasDerivWithinAt_circleContinuationSlope ha hb hδ0 hρ hρ' hΘ h₀.2 t ht⟩

/-- The slope is `4 |δ| / (t (1 - t²))`-Lipschitz in the angle. -/
theorem dist_circleContinuationSlope_le (δ : ℝ) (r : ℝ → ℝ) {t : ℝ} (h₀ : 0 < t)
    (h₁ : t < 1) (θ θ' : ℝ) :
    dist (circleContinuationSlope δ r t θ) (circleContinuationSlope δ r t θ') ≤
      4 * |δ| * (t * (1 - t ^ 2))⁻¹ * dist θ θ' := by
  have hm := baseSpeed_pos h₀ h₁
  rw [dist_eq_norm, Real.norm_eq_abs, circleContinuationSlope_def, circleContinuationSlope_def,
    ← sub_div, ← mul_sub, abs_div, abs_of_pos hm, abs_mul, abs_mul, abs_two, Real.dist_eq]
  have hs := abs_sin_sub_sin_le (2 * (θ - r t)) (2 * (θ' - r t))
  rw [show 2 * (θ - r t) - 2 * (θ' - r t) = 2 * (θ - θ') by ring, abs_mul, abs_two] at hs
  rw [div_eq_mul_inv]
  calc _ ≤ 2 * |δ| * (2 * |θ - θ'|) * (t * (1 - t ^ 2))⁻¹ := by gcongr
    _ = _ := by ring

/-- Changing `δ` changes the slope by at most `2 |δ - δ'| / (t (1 - t²))`. -/
theorem dist_circleContinuationSlope_sub_le (δ δ' : ℝ) (r : ℝ → ℝ) {t : ℝ} (h₀ : 0 < t)
    (h₁ : t < 1) (θ : ℝ) :
    dist (circleContinuationSlope δ r t θ) (circleContinuationSlope δ' r t θ) ≤
      2 * |δ - δ'| * (t * (1 - t ^ 2))⁻¹ := by
  have h := abs_circleContinuationSlope_le (δ - δ') r h₀ h₁ θ
  rw [Real.dist_eq]
  convert h using 2
  simp only [circleContinuationSlope_def]
  ring

/-- If `m₀ > 0` bounds `t (1 - t²)` below, the slope at time `t` is `4 |δ| / m₀`-Lipschitz in the
angle. -/
private theorem lipschitzWith_circleContinuationSlope {δ m₀ t : ℝ} (r : ℝ → ℝ) (hm₀ : 0 < m₀)
    (h₀ : 0 < t) (h₁ : t < 1) (hm : m₀ ≤ t * (1 - t ^ 2)) :
    LipschitzWith ⟨4 * |δ| / m₀, div_nonneg (by positivity) hm₀.le⟩
      (circleContinuationSlope δ r t) := by
  refine LipschitzWith.of_dist_le_mul fun θ θ' ↦ ?_
  refine (dist_circleContinuationSlope_le δ r h₀ h₁ θ θ').trans ?_
  -- Unfold the coercion of the `ℝ≥0` Lipschitz constant.
  change _ ≤ (4 * |δ| / m₀) * dist θ θ'
  rw [div_eq_mul_inv]
  gcongr

/-- **Grönwall's estimate for the slopes `w (θ - r t) / (t (1 - t²))`.** Let `m₀ > 0` bound
`t (1 - t²)` below on `[a, b]`, let `w₂` be `K`-Lipschitz and let `w₁` differ from `w₂` by at most
`ε`. Two solutions `Θ₁`, `Θ₂` of `Θ' = wᵢ (Θ - r t) / (t (1 - t²))` on `[a, b]` stay within the
Grönwall bound with Lipschitz constant `K / m₀` and error `ε / m₀`: the trajectories depend
continuously on the field `w` and on the initial angle. -/
theorem abs_sub_le_gronwallBound_of_hasDerivWithinAt_div_mul_one_sub_sq
    {w₁ w₂ r Θ₁ Θ₂ : ℝ → ℝ} {K : ℝ≥0} {ε m₀ a b : ℝ} (hm₀ : 0 < m₀)
    (hm : ∀ t ∈ Icc a b, m₀ ≤ t * (1 - t ^ 2)) (hK : LipschitzWith K w₂)
    (hε : ∀ θ, |w₁ θ - w₂ θ| ≤ ε)
    (hΘ₁ : ∀ t ∈ Icc a b,
      HasDerivWithinAt Θ₁ (w₁ (Θ₁ t - r t) / (t * (1 - t ^ 2))) (Icc a b) t)
    (hΘ₂ : ∀ t ∈ Icc a b,
      HasDerivWithinAt Θ₂ (w₂ (Θ₂ t - r t) / (t * (1 - t ^ 2))) (Icc a b) t) :
    ∀ t ∈ Icc a b, |Θ₁ t - Θ₂ t| ≤
      gronwallBound |Θ₁ a - Θ₂ a| (K / m₀) (ε / m₀) (t - a) := by
  have hpos (t : ℝ) (ht : t ∈ Ico a b) : 0 < t * (1 - t ^ 2) :=
    hm₀.trans_le (hm t (Ico_subset_Icc_self ht))
  -- At the time `t` the field is `w₂` shifted by `r t` and scaled by at most `1 / m₀`.
  have hK' (t : ℝ) (ht : t ∈ Ico a b) : LipschitzOnWith ⟨K / m₀, div_nonneg K.coe_nonneg hm₀.le⟩
      (fun θ ↦ w₂ (θ - r t) / (t * (1 - t ^ 2))) univ := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    -- Unfold the coercion of the `ℝ≥0` Lipschitz constant.
    change _ ≤ K / m₀ * dist x y
    have h := hK.dist_le_mul (x - r t) (y - r t)
    rw [dist_sub_right] at h
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hpos t ht), div_le_iff₀ (hpos t ht),
      ← Real.dist_eq]
    calc dist (w₂ (x - r t)) (w₂ (y - r t)) ≤ K * dist x y := h
      _ = K / m₀ * dist x y * m₀ := by field_simp
      _ ≤ K / m₀ * dist x y * (t * (1 - t ^ 2)) := by
        gcongr
        exact hm t (Ico_subset_Icc_self ht)
  have hbound (t : ℝ) (ht : t ∈ Ico a b) : dist (w₁ (Θ₁ t - r t) / (t * (1 - t ^ 2)))
      (w₂ (Θ₁ t - r t) / (t * (1 - t ^ 2))) ≤ ε / m₀ := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hpos t ht)]
    exact div_le_div₀ ((abs_nonneg _).trans (hε 0)) (hε _) hm₀ (hm t (Ico_subset_Icc_self ht))
  have key := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun t θ ↦ w₂ (θ - r t) / (t * (1 - t ^ 2))) (s := fun _ ↦ univ) (εg := 0) hK'
    (fun t ht ↦ (hΘ₁ t ht).continuousWithinAt)
    (fun t ht ↦ (hΘ₁ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    hbound (fun _ _ ↦ mem_univ _)
    (fun t ht ↦ (hΘ₂ t ht).continuousWithinAt)
    (fun t ht ↦ (hΘ₂ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t _ ↦ by simp) (fun _ _ ↦ mem_univ _) (le_of_eq (Real.dist_eq _ _))
  intro t ht
  have h := key t ht
  rw [Real.dist_eq, add_zero] at h
  exact h

/-- **Continuous dependence on `δ`.** Let `m₀ > 0` bound `t (1 - t²)` below on `[a, b]`.
Two solutions `Θ₁`, `Θ₂` of `Θ' = circleContinuationSlope δᵢ r t (Θ t)` on `[a, b]` stay within the
Grönwall bound with Lipschitz constant `4 |δ₂| / m₀` and error `2 |δ₁ - δ₂| / m₀`: the trajectories
depend continuously on the amplitude `δ` and on the initial angle. -/
theorem abs_sub_le_gronwallBound_of_hasDerivWithinAt_circleContinuationSlope
    {δ₁ δ₂ m₀ : ℝ} {r Θ₁ Θ₂ : ℝ → ℝ} {a b : ℝ} (hm₀ : 0 < m₀)
    (hm : ∀ t ∈ Icc a b, m₀ ≤ t * (1 - t ^ 2))
    (hΘ₁ : ∀ t ∈ Icc a b,
      HasDerivWithinAt Θ₁ (circleContinuationSlope δ₁ r t (Θ₁ t)) (Icc a b) t)
    (hΘ₂ : ∀ t ∈ Icc a b,
      HasDerivWithinAt Θ₂ (circleContinuationSlope δ₂ r t (Θ₂ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, |Θ₁ t - Θ₂ t| ≤
      gronwallBound |Θ₁ a - Θ₂ a| (4 * |δ₂| / m₀) (2 * |δ₁ - δ₂| / m₀) (t - a) := by
  -- The slope is `w (θ - r t) / (t (1 - t²))` for `w ψ = 2 δ sin (2 ψ)`.
  have hK : LipschitzWith ⟨4 * |δ₂|, by positivity⟩ fun ψ ↦ 2 * δ₂ * sin (2 * ψ) :=
    LipschitzWith.of_dist_le_mul fun ψ ψ' ↦ by
      -- Unfold the coercion of the `ℝ≥0` Lipschitz constant.
      change _ ≤ 4 * |δ₂| * dist ψ ψ'
      have hs := abs_sin_sub_sin_le (2 * ψ) (2 * ψ')
      rw [← mul_sub, abs_mul, abs_two] at hs
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_mul, abs_two]
      calc 2 * |δ₂| * |sin (2 * ψ) - sin (2 * ψ')| ≤ 2 * |δ₂| * (2 * |ψ - ψ'|) := by gcongr
        _ = 4 * |δ₂| * |ψ - ψ'| := by ring
  refine abs_sub_le_gronwallBound_of_hasDerivWithinAt_div_mul_one_sub_sq
    (w₁ := fun ψ ↦ 2 * δ₁ * sin (2 * ψ)) hm₀ hm hK (fun ψ ↦ ?_)
    (fun t ht ↦ by simpa only [circleContinuationSlope_def] using hΘ₁ t ht)
    (fun t ht ↦ by simpa only [circleContinuationSlope_def] using hΘ₂ t ht)
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_two]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

/-! ### Uniqueness and existence on a window -/

/-- On `[a, b] ⊆ (0, 1)` the speed `t (1 - t²)` is at least `a (1 - b²)`. -/
private theorem mul_one_sub_sq_le {a b t : ℝ} (ha : 0 < a) (hb : b < 1) (ht : t ∈ Icc a b) :
    a * (1 - b ^ 2) ≤ t * (1 - t ^ 2) := by
  have h1 : 0 ≤ t - a := sub_nonneg.2 ht.1
  have h2 : 0 ≤ b - t := sub_nonneg.2 ht.2
  have hb2 : 0 ≤ 1 - b ^ 2 := by nlinarith [ha.trans_le (ht.1.trans ht.2)]
  nlinarith [mul_nonneg h1 hb2,
    mul_nonneg (mul_nonneg (ha.le.trans ht.1) h2) (by linarith [ha.le.trans ht.1] : 0 ≤ b + t)]

private theorem mul_one_sub_sq_pos {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    0 < a * (1 - b ^ 2) :=
  mul_pos ha (by nlinarith)

/-- **Uniqueness of continuation trajectories.** Two solutions of
`Θ' = circleContinuationSlope δ r t (Θ t)` on `[a, b] ⊆ (0, 1)` which agree at one time agree on
`[a, b]`. -/
theorem eqOn_of_hasDerivWithinAt_circleContinuationSlope {δ : ℝ} {r Θ₁ Θ₂ : ℝ → ℝ} {a b t₀ : ℝ}
    (ha : 0 < a) (hb : b < 1)
    (hΘ₁ : ∀ t ∈ Icc a b,
      HasDerivWithinAt Θ₁ (circleContinuationSlope δ r t (Θ₁ t)) (Icc a b) t)
    (hΘ₂ : ∀ t ∈ Icc a b,
      HasDerivWithinAt Θ₂ (circleContinuationSlope δ r t (Θ₂ t)) (Icc a b) t)
    (ht₀ : t₀ ∈ Icc a b) (h : Θ₁ t₀ = Θ₂ t₀) : EqOn Θ₁ Θ₂ (Icc a b) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hK : ∀ t ∈ Icc a b, LipschitzOnWith _ (circleContinuationSlope δ r t) univ :=
    fun t ht ↦ (lipschitzWith_circleContinuationSlope (δ := δ) r (mul_one_sub_sq_pos ha hb hab)
      (ha.trans_le ht.1) (ht.2.trans_lt hb) (mul_one_sub_sq_le ha hb ht)).lipschitzOnWith
  have hsub₁ : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
  have hsub₂ : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
  rw [← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  refine EqOn.union ?_ ?_
  · exact ODE_solution_unique_of_mem_Icc_left (s := fun _ ↦ univ)
      (fun t ht ↦ hK t (hsub₁ (Ioc_subset_Icc_self ht)))
      (fun t ht ↦ (hΘ₁ t (hsub₁ ht)).continuousWithinAt.mono hsub₁)
      (fun t ht ↦ (hΘ₁ t (hsub₁ (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans ht₀.2⟩))
      (fun _ _ ↦ mem_univ _) (fun t ht ↦ (hΘ₂ t (hsub₁ ht)).continuousWithinAt.mono hsub₁)
      (fun t ht ↦ (hΘ₂ t (hsub₁ (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2.trans ht₀.2⟩))
      (fun _ _ ↦ mem_univ _) h
  · exact ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ univ)
      (fun t ht ↦ hK t (hsub₂ (Ico_subset_Icc_self ht)))
      (fun t ht ↦ (hΘ₁ t (hsub₂ ht)).continuousWithinAt.mono hsub₂)
      (fun t ht ↦ (hΘ₁ t (hsub₂ (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans ht.1, ht.2⟩))
      (fun _ _ ↦ mem_univ _) (fun t ht ↦ (hΘ₂ t (hsub₂ ht)).continuousWithinAt.mono hsub₂)
      (fun t ht ↦ (hΘ₂ t (hsub₂ (Ico_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans ht.1, ht.2⟩))
      (fun _ _ ↦ mem_univ _) h

/-- **Existence of continuation trajectories.** If the path `r` is continuous on the window
`[a, b] ⊆ (0, 1)`, then through every point `(t₀, θ₀)` with `t₀ ∈ [a, b]` there is a solution of
`Θ' = circleContinuationSlope δ r t (Θ t)` on `[a, b]`, by Picard–Lindelöf. -/
theorem exists_eq_forall_mem_Icc_hasDerivWithinAt_circleContinuationSlope {δ a b t₀ : ℝ}
    {r : ℝ → ℝ} (θ₀ : ℝ) (ha : 0 < a) (hb : b < 1) (hr : ContinuousOn r (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) :
    ∃ Φ : ℝ → ℝ, Φ t₀ = θ₀ ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt Φ (circleContinuationSlope δ r t (Φ t)) (Icc a b) t := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hm := mul_one_sub_sq_pos ha hb hab
  have hpos : ∀ t ∈ Icc a b, 0 < t * (1 - t ^ 2) := fun t ht ↦
    hm.trans_le (mul_one_sub_sq_le ha hb ht)
  set L : ℝ≥0 := ⟨2 * |δ| / (a * (1 - b ^ 2)), div_nonneg (by positivity) hm.le⟩
  have hPL : IsPicardLindelof (circleContinuationSlope δ r) (tmin := a) (tmax := b) ⟨t₀, ht₀⟩ θ₀
      ⟨2 * |δ| / (a * (1 - b ^ 2)) * (b - a), mul_nonneg L.val_nonneg (sub_nonneg.2 hab)⟩ 0 L
      ⟨4 * |δ| / (a * (1 - b ^ 2)), div_nonneg (by positivity) hm.le⟩ := by
    refine ⟨fun t ht ↦ (lipschitzWith_circleContinuationSlope r hm (ha.trans_le ht.1)
        (ht.2.trans_lt hb) (mul_one_sub_sq_le ha hb ht)).lipschitzOnWith,
      fun θ _ ↦ ?_, fun t ht θ _ ↦ ?_, ?_⟩
    · simp only [circleContinuationSlope_def]
      exact ContinuousOn.div (continuousOn_const.mul (continuous_sin.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.sub hr)))) (by fun_prop)
        fun t ht ↦ (hpos t ht).ne'
    · rw [Real.norm_eq_abs]
      refine (abs_circleContinuationSlope_le δ r (ha.trans_le ht.1) (ht.2.trans_lt hb) θ).trans ?_
      -- Unfold the coercion of the `ℝ≥0` bound.
      change _ ≤ 2 * |δ| / (a * (1 - b ^ 2))
      rw [div_eq_mul_inv]
      gcongr _ * ?_⁻¹
      exact mul_one_sub_sq_le ha hb ht
    · -- Unfold the coercions of the `ℝ≥0` constants and of the initial time.
      change 2 * |δ| / (a * (1 - b ^ 2)) * max (b - t₀) (t₀ - a) ≤
        2 * |δ| / (a * (1 - b ^ 2)) * (b - a) - 0
      rw [sub_zero]
      gcongr
      exact max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- **Uniqueness of trajectories on `0 < t < 1`.** Two solutions of
`Θ' = circleContinuationSlope δ r t (Θ t)` on `0 < t < 1` that agree at one parameter agree
everywhere on `0 < t < 1`: a trajectory of the parameter field is determined by one of its
points. -/
theorem eqOn_Ioo_of_hasDerivAt_circleContinuationSlope {δ : ℝ} {r Θ₁ Θ₂ : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo 0 1)
    (h₁ : ∀ t ∈ Ioo 0 1, HasDerivAt Θ₁ (circleContinuationSlope δ r t (Θ₁ t)) t)
    (h₂ : ∀ t ∈ Ioo 0 1, HasDerivAt Θ₂ (circleContinuationSlope δ r t (Θ₂ t)) t)
    (h : Θ₁ t₀ = Θ₂ t₀) : EqOn Θ₁ Θ₂ (Ioo 0 1) := by
  intro t ht
  have hs : Icc (min t t₀) (max t t₀) ⊆ Ioo 0 1 := fun s hs ↦
    ⟨(lt_min ht.1 ht₀.1).trans_le hs.1, hs.2.trans_lt (max_lt ht.2 ht₀.2)⟩
  exact eqOn_of_hasDerivWithinAt_circleContinuationSlope (lt_min ht.1 ht₀.1) (max_lt ht.2 ht₀.2)
    (fun s hs' ↦ (h₁ s (hs hs')).hasDerivWithinAt) (fun s hs' ↦ (h₂ s (hs hs')).hasDerivWithinAt)
    ⟨min_le_right _ _, le_max_right _ _⟩ h ⟨min_le_left _ _, le_max_left _ _⟩


/-- The angular velocity vanishes where `sin (2 (θ - r t)) = 0`. -/
theorem circleContinuationSlope_eq_zero {δ : ℝ} {r : ℝ → ℝ} {t θ : ℝ}
    (h : sin (2 * (θ - r t)) = 0) : circleContinuationSlope δ r t θ = 0 := by
  simp [circleContinuationSlope_def, h]

/-- The slope is `π`-periodic in the angle, so translating a solution by a multiple of `π` gives
a solution: in particular, the equation descends to the circle. -/
theorem circleContinuationSlope_add_int_mul_pi (δ : ℝ) (r : ℝ → ℝ) (t θ : ℝ) (m : ℤ) :
    circleContinuationSlope δ r t (θ + m * π) = circleContinuationSlope δ r t θ := by
  rw [circleContinuationSlope_def, circleContinuationSlope_def,
    show 2 * (θ + m * π - r t) = 2 * (θ - r t) + m * (2 * π) by ring, sin_add_int_mul_two_pi]

/-- The constant angle `m` solves the slope equation at the parameters where
`sin (2 (m - r t)) = 0`. -/
theorem hasDerivAt_const_circleContinuationSlope {δ : ℝ} {r : ℝ → ℝ} {t m : ℝ}
    (h : sin (2 * (m - r t)) = 0) :
    HasDerivAt (fun _ ↦ m) (circleContinuationSlope δ r t m) t := by
  rw [circleContinuationSlope_eq_zero h]
  exact hasDerivAt_const t m

/-- The base trajectory `τ s = (1 + e^{-2 s})^{-1/2}` of `t' = t (1 - t²)`, running from `t = 0`
to `t = 1`. -/
private noncomputable def baseOrbit (s : ℝ) : ℝ := (√(1 + exp (-2 * s)))⁻¹

private theorem one_lt_sqrt_baseOrbit (s : ℝ) : 1 < √(1 + exp (-2 * s)) := by
  rw [lt_sqrt zero_le_one, one_pow]
  linarith [exp_pos (-2 * s)]

private theorem baseOrbit_pos (s : ℝ) : 0 < baseOrbit s :=
  inv_pos.2 (zero_lt_one.trans (one_lt_sqrt_baseOrbit s))

private theorem baseOrbit_lt_one (s : ℝ) : baseOrbit s < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_sqrt_baseOrbit s)

private theorem hasDerivAt_baseOrbit (s : ℝ) :
    HasDerivAt baseOrbit (baseOrbit s * (1 - baseOrbit s ^ 2)) s := by
  have hu : 0 < 1 + exp (-2 * s) := by positivity
  have hq : 0 < √(1 + exp (-2 * s)) := sqrt_pos.2 hu
  have hd : HasDerivAt (fun s ↦ 1 + exp (-2 * s)) (exp (-2 * s) * (-2)) s := by
    simpa using (((hasDerivAt_id s).const_mul (-2)).exp).const_add 1
  have h := (hd.sqrt hu.ne').inv hq.ne'
  unfold baseOrbit
  refine h.congr_deriv ?_
  have hsq : √(1 + exp (-2 * s)) ^ 2 = 1 + exp (-2 * s) := sq_sqrt hu.le
  generalize √(1 + exp (-2 * s)) = q at hq hsq ⊢
  rw [show exp (-2 * s) = q ^ 2 - 1 by linarith]
  field_simp

private theorem tendsto_baseOrbit_atBot : Tendsto baseOrbit atBot (𝓝 0) := by
  have h : Tendsto (fun s : ℝ ↦ 1 + exp (-2 * s)) atBot atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)))
  exact tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp h)

private theorem tendsto_baseOrbit_atTop : Tendsto baseOrbit atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ ↦ 1 + exp (-2 * s)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)))
  have h' := ((continuous_sqrt.tendsto _).comp h).inv₀ (by norm_num)
  unfold baseOrbit
  simpa using h'

/-- For the half-turn path, the amplitude `δ` at which the trajectory leaving the source minimum
reaches angle exactly `π` at `t = 5/6`, with that trajectory on the window `[1/3, 5/6]`. -/
private theorem exists_hasDerivWithinAt_circleContinuationSlope_eq_pi {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hmono : Monotone ρ) (h0 : ∀ t ≤ 1 / 3, ρ t = 0)
    (h1 : ∀ t, 2 / 3 ≤ t → ρ t = 1) :
    ∃ δ > 0, ∃ Θ : ℝ → ℝ, Θ (1 / 3) = π / 2 ∧ Θ (5 / 6) = π ∧ ∀ t ∈ Icc (1 / 3 : ℝ) (5 / 6),
      HasDerivWithinAt Θ (circleContinuationSlope δ (fun t ↦ π * ρ t) t (Θ t))
        (Icc (1 / 3) (5 / 6)) t := by
  have hwin : (1 / 3 : ℝ) ≤ 5 / 6 := by norm_num
  choose Θ hΘ0 hΘ using fun δ ↦ exists_eq_forall_mem_Icc_hasDerivWithinAt_circleContinuationSlope
    (δ := δ) (r := fun t ↦ π * ρ t) (π / 2) (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (5 / 6 : ℝ) < 1) (hρ.continuous.const_mul π).continuousOn (left_mem_Icc.2 hwin)
  -- The angle at `t = 5/6` depends continuously on `δ`, by the Grönwall estimate.
  have hF : Continuous fun δ ↦ Θ δ (5 / 6) := by
    rw [continuous_iff_continuousAt]
    intro δ₀
    set G : ℝ → ℝ := fun δ ↦
      gronwallBound 0 (4 * |δ₀| / (1 / 4)) (2 * |δ - δ₀| / (1 / 4)) (5 / 6 - 1 / 3)
    have hb : ∀ δ, dist (Θ δ (5 / 6)) (Θ δ₀ (5 / 6)) ≤ G δ := fun δ ↦ by
      have h := abs_sub_le_gronwallBound_of_hasDerivWithinAt_circleContinuationSlope
        (by norm_num : (0 : ℝ) < 1 / 4)
        (fun t ht ↦ quarter_le_baseSpeed ht.1 ht.2) (hΘ δ) (hΘ δ₀) (5 / 6) ⟨hwin, le_rfl⟩
      rw [hΘ0, hΘ0, sub_self, abs_zero] at h
      rwa [Real.dist_eq]
    have hG : Tendsto G (𝓝 δ₀) (𝓝 0) := by
      have hc : Continuous G := (gronwallBound_continuous_ε _ _ _).comp (by fun_prop)
      simpa [G, gronwallBound_ε0_δ0] using hc.tendsto δ₀
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) hb hG)
  -- For `δ = 0` the angle does not move.
  have hF0 : Θ 0 (5 / 6) = π / 2 := by
    have h := abs_sub_le_integral_of_hasDerivWithinAt_circleContinuationSlope (by norm_num) hwin
      (by norm_num) (hΘ 0)
    rw [abs_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero, hΘ0] at h
    exact h
  -- For large `δ` the relative angle is trapped above `π / 4`.
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hρ.continuous_deriv le_rfl).continuousOn (s := Icc (1 / 3 : ℝ) (5 / 6))
  set Δ := π * (|C| + 1) / 2 with hΔdef
  have hΔ : ∀ t ∈ Icc (1 / 3 : ℝ) (5 / 6), π * deriv ρ t * (t * (1 - t ^ 2)) < 2 * Δ := by
    intro t ht
    have hm0 : 0 < t * (1 - t ^ 2) := baseSpeed_pos (by linarith [ht.1]) (by linarith [ht.2])
    have hm1 : t * (1 - t ^ 2) ≤ 1 := by nlinarith [ht.1, ht.2]
    have hd : deriv ρ t ≤ |C| := (le_abs_self _).trans ((hC t ht).trans (le_abs_self C))
    calc π * deriv ρ t * (t * (1 - t ^ 2)) ≤ π * |C| * 1 := by gcongr
      _ < 2 * Δ := by rw [hΔdef]; nlinarith [pi_pos]
  have hFΔ : π + π / 4 ≤ Θ Δ (5 / 6) := by
    have h := mem_Icc_of_hasDerivWithinAt_circleContinuationSlope (by norm_num) (by norm_num)
      (fun t _ ↦ ((hρ.differentiable one_ne_zero) t).hasDerivAt) (fun _ _ ↦ hmono.deriv_nonneg) hΔ
      (hΘ Δ) (by rw [hΘ0, h0 _ le_rfl, mul_zero, sub_zero]; constructor <;> linarith [pi_pos])
      (5 / 6) ⟨hwin, le_rfl⟩
    rw [h1 _ (by norm_num), mul_one] at h
    linarith [h.1]
  -- The intermediate value theorem.
  have hπ : π ∈ Icc (Θ 0 (5 / 6)) (Θ Δ (5 / 6)) :=
    ⟨by rw [hF0]; linarith [pi_pos], by linarith [pi_pos]⟩
  obtain ⟨δ, hδmem, hδ⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Δ) hF.continuousOn hπ
  simp only at hδ
  refine ⟨δ, lt_of_le_of_ne hδmem.1 ?_, Θ δ, hΘ0 δ, hδ, hΘ δ⟩
  rintro rfl
  rw [hF0] at hδ
  linarith [pi_pos]

/-- **A slice-wise Morse–Smale continuation whose parameter field is not transverse.** Let `ρ` be
`C¹`, nondecreasing, `0` for `t ≤ 1/3` and `1` for `t ≥ 2/3`, and consider the half-turn path
`r = π ρ`, from `δ cos (2 θ)` to the same function `δ cos (2 (θ - π))`. For some `δ > 0` the
parameter field `TauCeti.circleContinuationField δ (π ρ)` has a trajectory from the minimum
`(π / 2, 0)` of the source function to the maximum `(π, 1)` of the target function. Both are zeros
of the field with a one-dimensional unstable manifold
(`TauCeti.hasFDerivAt_circleContinuationField_pi_div_two_zero`,
`TauCeti.hasFDerivAt_circleContinuationField_pi_one`), so this connection has expected dimension
`0 - 1 = -1`, and the field is not transverse, although every slice is a Morse function whose
gradient flow on the circle is Morse–Smale. -/
theorem exists_circleContinuationField_connection {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hmono : Monotone ρ) (h0 : ∀ t ≤ 1 / 3, ρ t = 0) (h1 : ∀ t, 2 / 3 ≤ t → ρ t = 1) :
    ∃ δ > 0, ∃ γ : ℝ → ℝ × ℝ,
      (∀ s, HasDerivAt γ (circleContinuationField δ (fun t ↦ π * ρ t) (γ s)) s) ∧
      Tendsto γ atBot (𝓝 (π / 2, 0)) ∧ Tendsto γ atTop (𝓝 (π, 1)) := by
  obtain ⟨δ, hδ, Θ, hΘa, hΘb, hΘ⟩ :=
    exists_hasDerivWithinAt_circleContinuationSlope_eq_pi hρ hmono h0 h1
  -- Extend by the constant angles `π / 2` for `t ≤ 1/3` and `π` for `t ≥ 5/6`, zeros of the slope.
  obtain ⟨Θg, hΘg₀, -, hΘg₁, hΘg⟩ := exists_eq_hasDerivAt_of_hasDerivWithinAt_Icc
    (I := univ) (E₀ := fun _ ↦ π / 2) (E₁ := fun _ ↦ π) (by norm_num) hΘa.symm hΘb
    (fun t _ ht ↦ (hasDerivAt_const_circleContinuationSlope (by
      rw [h0 t ht, mul_zero, sub_zero, mul_div_cancel₀ _ two_ne_zero, sin_pi])).hasDerivWithinAt)
    hΘ
    (fun t _ ht ↦ (hasDerivAt_const_circleContinuationSlope (by
      rw [h1 t (by linarith), mul_one, sub_self, mul_zero, sin_zero])).hasDerivWithinAt)
  -- Follow the graph along the base trajectory from `t = 0` to `t = 1`.
  refine ⟨δ, hδ, fun s ↦ (Θg (baseOrbit s), baseOrbit s), fun s ↦ ?_, ?_, ?_⟩
  · exact hasDerivAt_circleContinuationField (hasDerivAt_baseOrbit s) (baseOrbit_pos s)
      (baseOrbit_lt_one s) (hΘg _ (mem_univ _))
  · refine Tendsto.prodMk_nhds (tendsto_const_nhds.congr' ?_) tendsto_baseOrbit_atBot
    filter_upwards [tendsto_baseOrbit_atBot.eventually (Iic_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 3))] with s hs
    exact (hΘg₀ _ hs).symm
  · refine Tendsto.prodMk_nhds (tendsto_const_nhds.congr' ?_) tendsto_baseOrbit_atTop
    filter_upwards [tendsto_baseOrbit_atTop.eventually (Ioi_mem_nhds (by norm_num :
      (5 / 6 : ℝ) < 1))] with s hs
    exact (hΘg₁ _ (le_of_lt hs)).symm

/-- The derivative of the parameter field at `(θ, t)`, for a path `r` with derivative `r'` at `t`:
`(dθ, dt) ↦ (4 δ cos (2 (θ - r t)) (dθ - r' dt), (1 - 3 t²) dt)`. -/
theorem hasFDerivAt_circleContinuationField {δ : ℝ} {r : ℝ → ℝ} {r' θ t : ℝ}
    (hr : HasDerivAt r r' t) :
    HasFDerivAt (circleContinuationField δ r)
      (((4 * δ * cos (2 * (θ - r t))) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ - r' • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        ((1 - 3 * t ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (θ, t) := by
  have hg : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 - r x.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ - r' • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, t) :=
    hasFDerivAt_fst.sub (hr.comp_hasFDerivAt (θ, t) hasFDerivAt_snd)
  have h₁ := ((hasDerivAt_sin _).comp_hasFDerivAt (θ, t) (hg.const_mul 2)).const_mul (2 * δ)
  have hb : HasDerivAt (fun t : ℝ ↦ t * (1 - t ^ 2)) (1 - 3 * t ^ 2) t := by
    have h := (hasDerivAt_id t).sub (hasDerivAt_pow 3 t)
    have hf : (fun x : ℝ ↦ x * (1 - x ^ 2)) = fun x ↦ id x - x ^ 3 := by
      funext x
      simp only [id_eq]
      ring
    rw [hf]
    convert h using 1
  have h₂ := hb.comp_hasFDerivAt (θ, t) (hasFDerivAt_snd (𝕜 := ℝ) (p := (θ, t)))
  refine (h₁.prodMk h₂).congr_fderiv ?_
  ext <;> simp <;> ring

/-- The critical point `π / 2` of the source function `δ cos (2 θ)`, a minimum for `δ > 0`, is a
zero of the parameter field of the half-turn path `π ρ`. -/
theorem circleContinuationField_pi_div_two_zero {δ : ℝ} {ρ : ℝ → ℝ} (h0 : ρ 0 = 0) :
    circleContinuationField δ (fun t ↦ π * ρ t) (π / 2, 0) = 0 := by
  simp [h0, mul_div_cancel₀ _ (two_ne_zero' ℝ)]

/-- The critical point `π` of the target function `δ cos (2 (θ - π))`, a maximum for `δ > 0`, is a
zero of the parameter field of the half-turn path `π ρ`. -/
theorem circleContinuationField_pi_one {δ : ℝ} {ρ : ℝ → ℝ} (h1 : ρ 1 = 1) :
    circleContinuationField δ (fun t ↦ π * ρ t) (π, 1) = 0 := by
  simp [h1]

/-- **For `δ > 0` the source minimum has index one.** If `ρ 0 = 0` and `ρ' 0 = 0`, the
linearization of the parameter field of the half-turn path at the source minimum `(π / 2, 0)` is
`diag(-4 δ, 1)`: for `δ > 0` the angle direction is contracting and the parameter direction
expanding. -/
theorem hasFDerivAt_circleContinuationField_pi_div_two_zero {δ : ℝ} {ρ : ℝ → ℝ}
    (hρ : HasDerivAt ρ 0 0) (h0 : ρ 0 = 0) :
    HasFDerivAt (circleContinuationField δ (fun t ↦ π * ρ t))
      (((-(4 * δ)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (π / 2, 0) := by
  refine (hasFDerivAt_circleContinuationField (hρ.const_mul π)).congr_fderiv ?_
  ext <;> simp [h0, mul_div_cancel₀ _ (two_ne_zero' ℝ)]

/-- **For `δ > 0` the target maximum has index one.** If `ρ 1 = 1` and `ρ' 1 = 0`, the
linearization of the parameter field of the half-turn path at the target maximum `(π, 1)` is
`diag(4 δ, -2)`: for `δ > 0` the angle direction is expanding and the parameter direction
contracting. -/
theorem hasFDerivAt_circleContinuationField_pi_one {δ : ℝ} {ρ : ℝ → ℝ} (hρ : HasDerivAt ρ 0 1)
    (h1 : ρ 1 = 1) :
    HasFDerivAt (circleContinuationField δ (fun t ↦ π * ρ t))
      (((4 * δ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((-2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (π, 1) := by
  refine (hasFDerivAt_circleContinuationField (hρ.const_mul π)).congr_fderiv ?_
  ext <;> simp [h1]
  norm_num

/-- The non-transverse connection of `TauCeti.exists_circleContinuationField_connection` for the
standard smooth step `ρ t = smoothTransition (3 t - 1)`. -/
theorem exists_circleContinuationField_connection_smoothTransition :
    ∃ δ > 0, ∃ γ : ℝ → ℝ × ℝ, (∀ s, HasDerivAt γ
        (circleContinuationField δ (fun t ↦ π * smoothTransition (3 * t - 1)) (γ s)) s) ∧
      Tendsto γ atBot (𝓝 (π / 2, 0)) ∧ Tendsto γ atTop (𝓝 (π, 1)) :=
  exists_circleContinuationField_connection
    (smoothTransition.contDiff.comp (by fun_prop))
    (smoothTransition.monotone.comp fun _ _ h ↦ by linarith)
    (fun t ht ↦ smoothTransition.zero_of_nonpos (by linarith))
    (fun t ht ↦ smoothTransition.one_of_one_le (by linarith))

end TauCeti
