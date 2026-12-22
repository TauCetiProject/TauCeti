/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Curve.Distance
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Order.Interval.Basic

/-!
# Continuous argument lift for a point-avoiding curve

For a curve `γ : ℝ → ℂ` continuous on `[a, b]` and avoiding a point `w`, the function
`t ↦ γ t - w` is nowhere zero there, so on `[a, b]` it admits a real-valued *argument lift* `θ`,
continuous on `[a, b]`, with `γ t - w = ‖γ t - w‖ · exp (i θ t)` for `t ∈ [a, b]`. This is the
geometric heart of the integer-valuedness of the generalized winding number: for a closed
curve the total argument change `θ b - θ a` is an integer multiple of `2π`.

The lift is built on a partition `a = s₀ ≤ ⋯ ≤ s_N = b` fine enough that each segment ratio
`(γ t - w) / (γ (s j) - w)` stays within distance `1/2` of `1`, hence in `Complex.slitPlane`, where
`Complex.log` extracts a single-valued argument; the segment contributions telescope to the global
lift.

Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp` already gives a continuous logarithm (hence
argument) branch for a nowhere-zero continuous function on a simply connected open set. The explicit
partition-and-`segRatio` construction here is retained because the downstream winding-number
integral is evaluated segment by segment, which needs the partition data that the bare-existence
API does not expose.

## Main results

* `TauCeti.Contour.exists_continuousOn_arg_lift_with_partition` — a real argument lift, continuous
  on `[a, b]`, for a curve continuous there and avoiding `w`, plus a monotone partition witness.
* `TauCeti.Contour.exists_continuousOn_eq_norm_mul_exp` and
  `TauCeti.Contour.sub_eq_sub_of_eq_norm_mul_exp` — a curve continuous and nowhere zero on
  `[a, b]` has a continuous argument there, and any two continuous arguments of a nowhere-zero
  function on a preconnected set have the same variation between two of its points.
* `TauCeti.Contour.segRatio` and its evaluation lemmas — the segment-ratio building block used to
  assemble the index integral downstream; `TauCeti.Contour.sum_im_log_segRatio_eq_zero_of_le` and
  `TauCeti.Contour.sum_im_log_segRatio_eq_sum_of_le` evaluate the lift's segment sum before and
  after the partition.
* `TauCeti.Contour.exp_mul_I_congr_angle` — equal real angles have equal unit complex
  exponentials.
* `ContinuousOn.exists_continuousOn_circleMap_comp_eqOn` — a curve in a circle `sphere c r` is
  `circleMap c r` composed with an angle function continuous on `[a, b]`.
* `ContinuousOn.strictMonoOn_and_le_add_two_pi_or_strictAntiOn_and_le_add_two_pi` — an angle
  function of a curve in a circle that is injective on `(a, b)` is strictly monotone or strictly
  antitone on `[a, b]` with total turn at most `2π`.
* `ContinuousOn.monotoneOn_and_eq_add_two_pi_or_antitoneOn_and_eq_add_two_pi` — if moreover
  `a < b` and the curve is closed, the angle function is monotone or antitone with total turn
  exactly `± 2π`.
* `ContinuousOn.apply_eq_apply_of_injOn_Ioo_of_image_eq_sphere` — a continuous parametrization of
  a circle that is injective on `(a, b)` is closed.

* `TauCeti.Contour.sub_eq_sub_add_arg_div_sub_arg_div` compares the variations of two arguments
  when their quotient stays in the slit plane.
* `Complex.arg_div_sub_arg_div_exp_mul_I` and `Complex.arg_div_sub_arg_div_eq_arg_div` describe
  the change of the principal argument when the denominator rotates.

## Provenance

Adapted from `WindingInteger.lean` in the AINTLIB `LeanModularForms` development. Prerequisite for
the integer-valuedness and local constancy of the generalized winding number, hence for the homology
Cauchy theorem (`homologyCauchyTheorem`) and the generalized residue theorem.
-/

public section

noncomputable section

open Set

namespace TauCeti.Contour


/-! ### Partition lemma -/

/-- For a continuous function `γ : ℝ → ℂ` avoiding `w` on a compact interval, there
exists `δ > 0` such that on any sub-interval of length `< δ`, `γ` varies by less than
half the minimum distance to `w`. This gives a partition where each segment of
`γ - w` lies in a ball avoiding `0`. -/
private theorem exists_uniform_modulus_avoiding {γ : ℝ → ℂ} {w : ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (h_avoid : ∀ t ∈ Icc a b, γ t ≠ w) :
    ∃ δ' > 0, ∃ ρ > 0, (∀ t ∈ Icc a b, ρ ≤ ‖γ t - w‖) ∧
      ∀ t s, t ∈ Icc a b → s ∈ Icc a b → |t - s| < δ' →
        ‖γ t - γ s‖ < ρ / 2 := by
  -- Step 1: positive lower bound ρ for ‖γ t - w‖ (distance from `w` to the curve image)
  obtain ⟨ρ, hρ_pos, h_dist_lb⟩ := exists_curve_dist_lower_bound
    (by rw [Set.uIcc_of_le hab]; exact hγ) (by rw [Set.uIcc_of_le hab]; exact h_avoid)
  rw [Set.uIcc_of_le hab] at h_dist_lb
  -- Step 2: by uniform continuity on compact, get δ' for variation < ρ/2
  have h_unif : UniformContinuousOn γ (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ
  rw [Metric.uniformContinuousOn_iff] at h_unif
  obtain ⟨δ', hδ'_pos, h_unif⟩ := h_unif (ρ / 2) (by linarith)
  refine ⟨δ', hδ'_pos, ρ, hρ_pos, h_dist_lb, ?_⟩
  intro t s ht hs h_dist
  rw [← Complex.dist_eq]
  exact h_unif t ht s hs (by rwa [Real.dist_eq])

/-! ### Segment-ratio helpers

The continuous argument lift below is assembled from a partition of `[a, b]`: on each segment the
ratio `(γ t - w) / (γ (s j) - w)` lies within distance `1/2` of `1`, hence in `Complex.slitPlane`
(via Mathlib's `Complex.ball_one_subset_slitPlane`), where `Complex.log` extracts a single-valued
argument; the `Im (log ·)` contributions telescope across the partition. The definitions and lemmas
supporting that construction follow. -/

/-- Helper: clamp `t` to `[s_j, s_{j+1}]`. For partition segment `j`. -/
private def segClamp (s_j s_jp1 t : ℝ) : ℝ := max s_j (min t s_jp1)

@[fun_prop]
private theorem segClamp_continuous (s_j s_jp1 : ℝ) :
    Continuous (segClamp s_j s_jp1) :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem segClamp_mem_Icc (s_j s_jp1 t : ℝ) (h : s_j ≤ s_jp1) :
    segClamp s_j s_jp1 t ∈ Icc s_j s_jp1 := by
  refine ⟨le_max_left _ _, ?_⟩
  unfold segClamp
  rcases le_total t s_jp1 with ht | ht
  · simpa [min_eq_left ht] using max_le h ht
  · rw [min_eq_right ht, max_le_iff]; exact ⟨h, le_rfl⟩

private theorem segClamp_eq_left {s_j s_jp1 t : ℝ} (ht : t ≤ s_j) :
    segClamp s_j s_jp1 t = s_j := by
  rw [segClamp, max_eq_left ((min_le_left t s_jp1).trans ht)]

private theorem segClamp_eq_self {s_j s_jp1 t : ℝ} (ht_lo : s_j ≤ t) (ht_hi : t ≤ s_jp1) :
    segClamp s_j s_jp1 t = t := by
  rw [segClamp, min_eq_left ht_hi, max_eq_right ht_lo]

private theorem segClamp_eq_right {s_j s_jp1 t : ℝ} (h : s_j ≤ s_jp1) (ht : s_jp1 ≤ t) :
    segClamp s_j s_jp1 t = s_jp1 := by
  rw [segClamp, min_eq_right ht, max_eq_right h]

/-- The **segment ratio** `(γ (segClamp s_j s_jp1 t) - w) / (γ s_j - w)`: on the partition segment
`[s_j, s_{j+1}]` it measures `γ t - w` against its value at the left endpoint `s_j`, held constant
in `t` outside the segment. Summing the `Complex.log`s of these ratios over a partition yields a
continuous argument lift of `t ↦ γ t - w`. -/
noncomputable def segRatio (γ : ℝ → ℂ) (w : ℂ) (s_j s_jp1 t : ℝ) : ℂ :=
  (γ (segClamp s_j s_jp1 t) - w) / (γ s_j - w)

/-- Before its segment (`t ≤ s_j`), the segment ratio equals `1`. -/
theorem segRatio_eq_one_of_le {γ : ℝ → ℂ} {w : ℂ} {s_j s_jp1 t : ℝ}
    (ht : t ≤ s_j) (h_ne : γ s_j - w ≠ 0) :
    segRatio γ w s_j s_jp1 t = 1 := by
  rw [segRatio, segClamp_eq_left ht, div_self h_ne]

/-- On its segment (`t ∈ [s_j, s_{j+1}]`), the segment ratio is `(γ t - w) / (γ s_j - w)` — the
primary meaning of `segRatio`. -/
theorem segRatio_eq_div_of_mem_Icc {γ : ℝ → ℂ} {w : ℂ} {s_j s_jp1 t : ℝ}
    (ht : t ∈ Set.Icc s_j s_jp1) :
    segRatio γ w s_j s_jp1 t = (γ t - w) / (γ s_j - w) := by
  rw [segRatio, segClamp_eq_self ht.1 ht.2]

/-- After its segment (`s_{j+1} ≤ t`), the segment ratio equals the full endpoint ratio
`(γ s_{j+1} - w) / (γ s_j - w)`. -/
theorem segRatio_eq_endpoint_div_of_le {γ : ℝ → ℂ} {w : ℂ} {s_j s_jp1 t : ℝ}
    (h : s_j ≤ s_jp1) (ht : s_jp1 ≤ t) :
    segRatio γ w s_j s_jp1 t = (γ s_jp1 - w) / (γ s_j - w) := by
  rw [segRatio, segClamp_eq_right h ht]

/-- Before a monotone partition starts (`t ≤ s 0`), every segment ratio is `1`, so the segment sum
of arguments in the lift of `exists_continuousOn_arg_lift_with_partition` vanishes. -/
theorem sum_im_log_segRatio_eq_zero_of_le {γ : ℝ → ℂ} {w : ℂ} {N : ℕ} {s : ℕ → ℝ} {t : ℝ}
    (hs : Monotone s) (h_ne : ∀ j < N, γ (s j) - w ≠ 0) (ht : t ≤ s 0) :
    ∑ j ∈ Finset.range N, (Complex.log (segRatio γ w (s j) (s (j + 1)) t)).im = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [segRatio_eq_one_of_le (ht.trans (hs (Nat.zero_le j))) (h_ne j (Finset.mem_range.mp hj)),
    Complex.log_one, Complex.zero_im]

/-- After a monotone partition ends (`s N ≤ t`), every segment ratio is its full endpoint ratio,
so the segment sum of arguments in the lift of `exists_continuousOn_arg_lift_with_partition` is the
sum of the arguments of the endpoint ratios. -/
theorem sum_im_log_segRatio_eq_sum_of_le {γ : ℝ → ℂ} {w : ℂ} {N : ℕ} {s : ℕ → ℝ} {t : ℝ}
    (hs : Monotone s) (ht : s N ≤ t) :
    ∑ j ∈ Finset.range N, (Complex.log (segRatio γ w (s j) (s (j + 1)) t)).im =
      ∑ j ∈ Finset.range N, (Complex.log ((γ (s (j + 1)) - w) / (γ (s j) - w))).im := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [segRatio_eq_endpoint_div_of_le (hs (Nat.le_succ j))
    ((hs (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans ht)]

/-- For partition with mesh < δ' and segments [s_j, s_{j+1}] of length ≤ mesh,
on the j-th segment, `γ(clamp t) - γ s_j` is small, so `segRatio j t ∈ ball(1, 1/2)`. -/
private theorem segRatio_mem_ball_one {γ : ℝ → ℂ} {w : ℂ} {a b δ' ρ : ℝ} (hρ_pos : 0 < ρ)
    (h_dist_lb : ∀ t ∈ Icc a b, ρ ≤ ‖γ t - w‖) (h_unif : ∀ t s : ℝ, t ∈ Icc a b → s ∈ Icc a b →
      |t - s| < δ' → ‖γ t - γ s‖ < ρ / 2)
    {s_j s_jp1 : ℝ} (hsj : s_j ∈ Icc a b) (hsjp1 : s_jp1 ∈ Icc a b)
    (h_le : s_j ≤ s_jp1) (h_mesh : s_jp1 - s_j < δ') (t : ℝ) :
    ‖segRatio γ w s_j s_jp1 t - 1‖ < 1 / 2 := by
  have h_clamp_mem : segClamp s_j s_jp1 t ∈ Icc s_j s_jp1 :=
    segClamp_mem_Icc s_j s_jp1 t h_le
  have h_clamp_in : segClamp s_j s_jp1 t ∈ Icc a b :=
    ⟨hsj.1.trans h_clamp_mem.1, h_clamp_mem.2.trans hsjp1.2⟩
  have h_dist : |segClamp s_j s_jp1 t - s_j| < δ' := by
    have h_nn : 0 ≤ segClamp s_j s_jp1 t - s_j := by linarith [h_clamp_mem.1]
    rw [abs_of_nonneg h_nn]; linarith [h_clamp_mem.2]
  have h_lb : ρ ≤ ‖γ s_j - w‖ := h_dist_lb _ hsj
  have h_pos : 0 < ‖γ s_j - w‖ := hρ_pos.trans_le h_lb
  have h_ne : γ s_j - w ≠ 0 := norm_pos_iff.mp h_pos
  unfold segRatio
  have h_rewrite : (γ (segClamp s_j s_jp1 t) - w) / (γ s_j - w) - 1 =
      (γ (segClamp s_j s_jp1 t) - γ s_j) / (γ s_j - w) := by
    rw [div_sub_one h_ne, sub_sub_sub_cancel_right]
  rw [h_rewrite, norm_div, div_lt_iff₀ h_pos]
  calc ‖γ (segClamp s_j s_jp1 t) - γ s_j‖
      < ρ / 2 := h_unif _ _ h_clamp_in hsj h_dist
    _ ≤ ‖γ s_j - w‖ / 2 := by linarith
    _ = 1 / 2 * ‖γ s_j - w‖ := by ring

/-- Continuity of `t ↦ segRatio γ w s_j s_jp1 t` on `Icc a b`. -/
private theorem continuousOn_segRatio {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    {w : ℂ} {s_j s_jp1 : ℝ} (hsj : s_j ∈ Icc a b) (hsjp1 : s_jp1 ∈ Icc a b) (h_le : s_j ≤ s_jp1) :
    ContinuousOn (fun t ↦ segRatio γ w s_j s_jp1 t) (Icc a b) := by
  unfold segRatio
  refine ContinuousOn.div_const ?_ _
  refine ContinuousOn.sub ?_ continuousOn_const
  refine hγ.comp (segClamp_continuous s_j s_jp1).continuousOn ?_
  intro t _
  exact ⟨hsj.1.trans (segClamp_mem_Icc s_j s_jp1 t h_le).1,
    (segClamp_mem_Icc s_j s_jp1 t h_le).2.trans hsjp1.2⟩

/-- Combined: for partition with mesh < δ', `segRatio j t ∈ slitPlane`. -/
private theorem segRatio_mem_slitPlane {γ : ℝ → ℂ} {w : ℂ} {a b δ' ρ : ℝ} (hρ_pos : 0 < ρ)
    (h_dist_lb : ∀ t ∈ Icc a b, ρ ≤ ‖γ t - w‖) (h_unif : ∀ t s : ℝ, t ∈ Icc a b → s ∈ Icc a b →
      |t - s| < δ' → ‖γ t - γ s‖ < ρ / 2)
    {s_j s_jp1 : ℝ} (hsj : s_j ∈ Icc a b) (hsjp1 : s_jp1 ∈ Icc a b)
    (h_le : s_j ≤ s_jp1) (h_mesh : s_jp1 - s_j < δ') (t : ℝ) :
    segRatio γ w s_j s_jp1 t ∈ Complex.slitPlane :=
  Complex.ball_one_subset_slitPlane <| by
    rw [Metric.mem_ball, Complex.dist_eq]
    exact (segRatio_mem_ball_one hρ_pos h_dist_lb h_unif hsj hsjp1 h_le h_mesh t).trans
      (by norm_num)

/-! ### Telescoping product over a partition -/

/-- Telescoping product in `ℂ` over `Finset.range`. For `a : ℕ → ℂ` nonzero on indices `0..k`,
`∏ j ∈ range k, a (j+1)/a j = a k / a 0`. The nonzero-field analogue of the group telescoping lemma
`Finset.prod_range_div`, obtained from it by lifting the nonzero values into `ℂˣ`. -/
private lemma prod_range_div_complex (a : ℕ → ℂ) (k : ℕ) (ha : ∀ j ≤ k, a j ≠ 0) :
    ∏ j ∈ Finset.range k, (a (j + 1) / a j) = a k / a 0 := by
  classical
  set u : ℕ → ℂˣ := fun j ↦ if h : a j = 0 then 1 else Units.mk0 (a j) h with hu_def
  have hu : ∀ j ≤ k, (u j : ℂ) = a j := by
    intro j hj; simp only [hu_def, dite_eq_right (ha j hj), Units.val_mk0]
  have hstep : ∏ j ∈ Finset.range k, (a (j + 1) / a j)
      = ((∏ j ∈ Finset.range k, u (j + 1) / u j : ℂˣ) : ℂ) := by
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Units.val_div_eq_div_val, hu (j + 1) hj, hu j hj.le]
  rw [hstep, Finset.prod_range_div u k, Units.val_div_eq_div_val, hu k le_rfl,
    hu 0 (Nat.zero_le k)]

/-- Telescoping product: for `t ∈ [s_k, s_{k+1}]` along a monotone partition
`s : ℕ → ℝ` with `γ(s_j) ≠ w` for `j < N`, the product
`∏_{j < N} segRatio γ w (s j) (s (j+1)) t` collapses to `(γ t - w) / (γ (s 0) - w)`.

This is the key identity making `Im(log)` of each `segRatio` add up to a
continuous argument lift of `t ↦ γ t - w`. -/
private theorem prod_segRatio_telescope {γ : ℝ → ℂ} {w : ℂ} {N : ℕ} {s : ℕ → ℝ}
    (hs_mono : Monotone s) (h_avoid : ∀ j < N, γ (s j) - w ≠ 0)
    {t : ℝ} {k : ℕ} (hk : k < N) (hk_lo : s k ≤ t) (hk_hi : t ≤ s (k + 1)) :
    ∏ j ∈ Finset.range N, segRatio γ w (s j) (s (j + 1)) t = (γ t - w) / (γ (s 0) - w) := by
  -- Split range N = range (k+1) ∪ Ico (k+1) N
  rw [Finset.range_eq_Ico, ← Finset.prod_Ico_consecutive _ (Nat.zero_le (k + 1)) hk,
      ← Finset.range_eq_Ico]
  -- Tail Ico (k+1) N: each segRatio = 1
  have h_ico_eq_one : ∀ j ∈ Finset.Ico (k + 1) N,
      segRatio γ w (s j) (s (j + 1)) t = 1 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    refine segRatio_eq_one_of_le ?_ (h_avoid j hj.2)
    exact hk_hi.trans (hs_mono hj.1)
  rw [Finset.prod_congr rfl h_ico_eq_one, Finset.prod_const_one, mul_one]
  -- Peel off middle term j = k from range (k+1)
  rw [Finset.prod_range_succ]
  -- Range k: each segRatio = (γ s_{j+1} - w) / (γ s_j - w) (full ratio)
  have h_range_k_eq : ∀ j ∈ Finset.range k,
      segRatio γ w (s j) (s (j + 1)) t = (γ (s (j + 1)) - w) / (γ (s j) - w) := by
    intro j hj
    rw [Finset.mem_range] at hj
    refine segRatio_eq_endpoint_div_of_le (hs_mono (Nat.le_succ _)) ?_
    exact (hs_mono (Nat.succ_le_of_lt hj)).trans hk_lo
  rw [Finset.prod_congr rfl h_range_k_eq]
  -- Middle term: segRatio at index k = (γ t - w) / (γ s_k - w)
  rw [segRatio_eq_div_of_mem_Icc ⟨hk_lo, hk_hi⟩]
  -- Apply telescoping lemma to range k product
  rw [prod_range_div_complex (fun j ↦ γ (s j) - w) k
        (fun j hj ↦ h_avoid j (lt_of_le_of_lt hj hk))]
  -- Cancel γ s_k - w
  rw [div_mul_div_comm, mul_comm (γ (s k) - w) (γ t - w),
      mul_div_mul_right _ _ (h_avoid k hk)]

/-! ### Continuous arg-lift summand (continued) -/

/-- Each summand in the telescoping arg-lift sum is continuous. -/
private theorem continuousOn_im_log_segRatio {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) {w : ℂ} {δ' ρ : ℝ} (hρ_pos : 0 < ρ)
    (h_dist_lb : ∀ t ∈ Icc a b, ρ ≤ ‖γ t - w‖) (h_unif : ∀ t s : ℝ, t ∈ Icc a b → s ∈ Icc a b →
      |t - s| < δ' → ‖γ t - γ s‖ < ρ / 2)
    {s_j s_jp1 : ℝ} (hsj : s_j ∈ Icc a b) (hsjp1 : s_jp1 ∈ Icc a b)
    (h_le : s_j ≤ s_jp1) (h_mesh : s_jp1 - s_j < δ') :
    ContinuousOn (fun t ↦ (Complex.log (segRatio γ w s_j s_jp1 t)).im)
      (Icc a b) := by
  refine Complex.continuous_im.comp_continuousOn ?_
  exact (continuousOn_segRatio hγ hsj hsjp1 h_le).clog
    fun t _ ↦ segRatio_mem_slitPlane hρ_pos h_dist_lb h_unif hsj hsjp1 h_le h_mesh t

/-! ### The unit direction in polar form -/

/-- Two real representatives of the same `Real.Angle` have the same unit complex exponential.
This is the coercion bridge from the quotient-valued angle API to complex polar form. -/
theorem exp_mul_I_congr_angle {x y : ℝ} (h : (x : Real.Angle) = (y : Real.Angle)) :
    Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by
  have hcircle := congrArg (fun z : Circle => (z : ℂ)) (congrArg Real.Angle.toCircle h)
  simpa only [Real.Angle.toCircle_coe, Circle.coe_exp] using hcircle

/-- For a nonzero complex number `z`, `exp(I · Im(log z)) = z / ↑‖z‖`. -/
private lemma exp_I_log_im_eq_div_norm {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Complex.I * ((Complex.log z).im : ℂ)) = z / (‖z‖ : ℂ) := by
  rw [Complex.log_im, mul_comm, Complex.exp_arg_mul_I hz]

/-! ### Polar form of a product -/

/-- If `z = z0 · ∏ zs j` with `z0` and each factor `zs j` nonzero, then
`z = ‖z‖ · exp (I · θ)` with `θ = arg z0 + ∑ Im (log (zs j))`: the arguments of the factors add
and the norms multiply out to `‖z‖`. This packages the argument bookkeeping of the continuous
lift, whose telescoped product `(γ a - w) · ∏ segRatio = γ t - w` has exactly this shape. -/
private lemma polar_form_of_prod {N : ℕ} {z0 : ℂ} {zs : ℕ → ℂ} {z : ℂ}
    (hz0 : z0 ≠ 0) (hzs : ∀ j ∈ Finset.range N, zs j ≠ 0)
    (hprod : z0 * ∏ j ∈ Finset.range N, zs j = z) :
    z = (‖z‖ : ℂ) * Complex.exp (Complex.I *
      ((Complex.arg z0 + ∑ j ∈ Finset.range N, (Complex.log (zs j)).im : ℝ) : ℂ)) := by
  have hz : z ≠ 0 := by
    rw [← hprod]; exact mul_ne_zero hz0 (Finset.prod_ne_zero_iff.mpr hzs)
  have h_theta_cast :
      ((Complex.arg z0 + ∑ j ∈ Finset.range N, (Complex.log (zs j)).im : ℝ) : ℂ) =
      (Complex.arg z0 : ℂ) + ∑ j ∈ Finset.range N, ((Complex.log (zs j)).im : ℂ) := by
    push_cast; rfl
  have h_exp_split :
      Complex.exp (Complex.I *
        ((Complex.arg z0 + ∑ j ∈ Finset.range N, (Complex.log (zs j)).im : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (Complex.arg z0 : ℂ)) *
        ∏ j ∈ Finset.range N, Complex.exp (Complex.I * ((Complex.log (zs j)).im : ℂ)) := by
    rw [h_theta_cast, mul_add, Complex.exp_add, Finset.mul_sum, Complex.exp_sum]
  have h_arg : Complex.exp (Complex.I * (Complex.arg z0 : ℂ)) = z0 / ((‖z0‖ : ℝ) : ℂ) := by
    rw [← Complex.log_im z0]; exact exp_I_log_im_eq_div_norm hz0
  have h_z_eq : ∀ j ∈ Finset.range N,
      Complex.exp (Complex.I * ((Complex.log (zs j)).im : ℂ)) = zs j / ((‖zs j‖ : ℝ) : ℂ) :=
    fun j hj ↦ exp_I_log_im_eq_div_norm (hzs j hj)
  have h_norm_prod_real : (‖z0‖ : ℝ) * (∏ j ∈ Finset.range N, ‖zs j‖) = ‖z‖ := by
    rw [← Complex.norm_prod, ← norm_mul, hprod]
  have h_norm_ne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [h_exp_split, h_arg, Finset.prod_congr rfl h_z_eq, Finset.prod_div_distrib,
      div_mul_div_comm, ← Complex.ofReal_prod, ← Complex.ofReal_mul, h_norm_prod_real, hprod,
      mul_div_cancel₀ _ h_norm_ne]

/-! ### Covering segment -/

/-- On a monotone partition covering `[s 0, s N]`, every point `t` with `s 0 ≤ t ≤ s N` lies in
some segment `[s k, s (k+1)]` with `k < N`. -/
private lemma exists_covering_segment {N : ℕ} (hN : 0 < N) {s : ℕ → ℝ} (hmono : Monotone s)
    {t : ℝ} (h_lo : s 0 ≤ t) (h_hi : t ≤ s N) :
    ∃ k, k < N ∧ s k ≤ t ∧ t ≤ s (k + 1) := by
  classical
  set k := Nat.findGreatest (fun j ↦ s j ≤ t) N with hk_def
  have hk_le : k ≤ N := Nat.findGreatest_le N
  have hk_spec : s k ≤ t := Nat.findGreatest_spec (P := fun j ↦ s j ≤ t) (Nat.zero_le N) h_lo
  rcases lt_or_eq_of_le hk_le with hklt | hkN
  · refine ⟨k, hklt, hk_spec, ?_⟩
    by_contra h_con
    rw [not_le] at h_con
    have h := Nat.le_findGreatest (P := fun j ↦ s j ≤ t) hklt h_con.le
    rw [← hk_def] at h
    omega
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    refine ⟨M, ?_, ?_, h_hi⟩
    · omega
    · have hMk : M ≤ k := by omega
      exact (hmono hMk).trans hk_spec

/-! ### Uniform partition with bounded mesh -/

/-- **Monotone partition with mesh below `δ`.** For `a ≤ b` and `δ > 0`, the interval `[a, b]`
admits a monotone partition `a = s 0 ≤ ⋯ ≤ s N = b` with `N > 0` segments (so `N + 1` nodes), each
node in `[a, b]`, and every gap `s (j + 1) - s j` strictly below `δ`. Built from Mathlib's
fixed-step `Set.Icc.addNSMul` partition (step `δ / 2`, stabilising at `b`). -/
private theorem exists_monotone_partition_mesh_lt {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ (N : ℕ) (s : ℕ → ℝ), 0 < N ∧ s 0 = a ∧ s N = b ∧ Monotone s ∧
      (∀ j ≤ N, s j ∈ Icc a b) ∧ ∀ j, s (j + 1) - s j < δ := by
  have hδ2 : (0 : ℝ) < δ / 2 := half_pos hδ
  obtain ⟨m, hm⟩ := Set.Icc.addNSMul_eq_right hab hδ2
  refine ⟨m + 1, fun j => ↑(Set.Icc.addNSMul hab (δ / 2) j), m.succ_pos, ?_, ?_,
    fun i j hij => Subtype.coe_le_coe.mpr (Set.Icc.monotone_addNSMul hab hδ2.le hij),
    fun j _ => (Set.Icc.addNSMul hab (δ / 2) j).property, fun j => ?_⟩
  · exact Set.Icc.addNSMul_zero hab
  · exact hm (m + 1) (Nat.le_succ m)
  · -- gap `< δ`: the fixed step gives `≤ δ / 2` (Mathlib's `abs_sub_addNSMul_le`), and `δ / 2 < δ`.
    have hle : (Set.Icc.addNSMul hab (δ / 2) j : ℝ) ≤ Set.Icc.addNSMul hab (δ / 2) (j + 1) :=
      Subtype.coe_le_coe.mpr (Set.Icc.monotone_addNSMul hab hδ2.le (Nat.le_succ j))
    have hbd := Set.Icc.abs_sub_addNSMul_le hab hδ2.le
      (t := Set.Icc.addNSMul hab (δ / 2) (j + 1)) j
      ⟨Set.Icc.monotone_addNSMul hab hδ2.le (Nat.le_succ j), le_refl _⟩
    rw [abs_of_nonneg (by linarith)] at hbd
    linarith

/-- **The polar form at a point, from the partition data alone.** For a monotone `s` sending no
node `s j` with `j < N` to `w`, any `t` between `s 0` and `s N` satisfies
`γ t - w = ‖γ t - w‖ · exp (I · θ t)`, where
`θ t = arg (γ (s 0) - w) + ∑_{j < N} (log (segRatio γ w (s j) (s (j+1)) t)).im`.

For `N = 0` the avoidance hypothesis is vacuous and monotonicity goes unused; the coverage
bounds still do the work, pinning `t = s 0`, where the conclusion is the ordinary polar
identity. -/
private theorem polar_form_of_partition {γ : ℝ → ℂ} {w : ℂ} {N : ℕ} {s : ℕ → ℝ}
    (hs_mono : Monotone s) (hs_avoid : ∀ j < N, γ (s j) - w ≠ 0) {t : ℝ}
    (h_cov_lo : s 0 ≤ t) (h_cov_hi : t ≤ s N) :
    γ t - w = (‖γ t - w‖ : ℂ) * Complex.exp (Complex.I *
      ((Complex.arg (γ (s 0) - w) +
        ∑ j ∈ Finset.range N,
          (Complex.log (segRatio γ w (s j) (s (j + 1)) t)).im : ℝ) : ℂ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · -- no segments: `t` is pinned to `s 0` and the sum is empty
    rw [le_antisymm h_cov_hi h_cov_lo]
    simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I (γ (s 0) - w)).symm
  have h_avoid_a : γ (s 0) - w ≠ 0 := hs_avoid 0 hN_pos
  obtain ⟨k, hk_lt, hk_lo, hk_hi⟩ := exists_covering_segment hN_pos hs_mono h_cov_lo h_cov_hi
  have h_telescope := prod_segRatio_telescope hs_mono hs_avoid hk_lt hk_lo hk_hi
  have h_prod_eq : (γ (s 0) - w) *
      ∏ j ∈ Finset.range N, segRatio γ w (s j) (s (j + 1)) t = γ t - w := by
    rw [h_telescope, mul_div_cancel₀ _ h_avoid_a]
  rcases eq_or_ne (γ t - w) 0 with h0 | h0
  · simp [h0]
  -- the product is the nonzero `γ t - w` up to the nonzero factor `γ (s 0) - w`, so no factor
  -- vanishes
  have hprod_ne : (γ (s 0) - w) *
      ∏ j ∈ Finset.range N, segRatio γ w (s j) (s (j + 1)) t ≠ 0 := by
    rw [h_prod_eq]; exact h0
  exact polar_form_of_prod (zs := fun j ↦ segRatio γ w (s j) (s (j + 1)) t)
    h_avoid_a (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hprod_ne)) h_prod_eq

/-! ### Main theorem: argument lift on `[a, b]` -/

/-- **Argument lift on `[a, b]`, with a partition.** For `γ` continuous on `[a, b]` (`a ≤ b`) and
avoiding `w`, there is a monotone partition `a = s 0 ≤ ⋯ ≤ s N = b` and a real function
`θ t = arg (γ a - w) + ∑_{j < N} (log (segRatio γ w (s j) (s (j+1)) t)).im`, continuous on `[a, b]`,
satisfying `γ t - w = ‖γ t - w‖ · exp (I · θ t)` there. Each node has `γ (s j) ≠ w`, and on each
segment `j` the ratio `(γ t - w) / (γ (s j) - w)` lies in `Complex.slitPlane`. -/
theorem exists_continuousOn_arg_lift_with_partition {γ : ℝ → ℂ} {w : ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (h_avoid : ∀ t ∈ Icc a b, γ t ≠ w) :
    ∃ (N : ℕ) (s : ℕ → ℝ),
      0 < N ∧ s 0 = a ∧ s N = b ∧ Monotone s ∧
      (∀ j ≤ N, s j ∈ Icc a b) ∧
      (∀ j ≤ N, γ (s j) - w ≠ 0) ∧
      (∀ j, j < N → ∀ t ∈ Icc (s j) (s (j + 1)),
        (γ t - w) / (γ (s j) - w) ∈ Complex.slitPlane) ∧
      ContinuousOn
        (fun t ↦ Complex.arg (γ a - w) +
          ∑ j ∈ Finset.range N, (Complex.log (segRatio γ w (s j) (s (j + 1)) t)).im)
        (Icc a b) ∧
      (∀ t ∈ Icc a b, γ t - w = (‖γ t - w‖ : ℂ) * Complex.exp (Complex.I *
        ((Complex.arg (γ a - w) +
          ∑ j ∈ Finset.range N,
            (Complex.log (segRatio γ w (s j) (s (j + 1)) t)).im : ℝ) : ℂ))) := by
  obtain ⟨δ', hδ'_pos, ρ, hρ_pos, h_dist_lb, h_unif⟩ :=
    exists_uniform_modulus_avoiding hab hγ h_avoid
  obtain ⟨N, s, hN_pos, hs_zero, hs_N, hs_mono, hs_in, hs_mesh⟩ :=
    exists_monotone_partition_mesh_lt hab hδ'_pos
  have hs_avoid : ∀ j ≤ N, γ (s j) - w ≠ 0 := fun j hj ↦
    sub_ne_zero.mpr (h_avoid (s j) (hs_in j hj))
  have hs_le : ∀ j, s j ≤ s (j + 1) := fun j ↦ hs_mono (Nat.le_succ _)
  have h_slit : ∀ j, j < N → ∀ t ∈ Icc (s j) (s (j + 1)),
      (γ t - w) / (γ (s j) - w) ∈ Complex.slitPlane := by
    intro j hj t ht
    rw [← segRatio_eq_div_of_mem_Icc ht]
    exact segRatio_mem_slitPlane hρ_pos h_dist_lb h_unif
      (hs_in j hj.le) (hs_in (j + 1) hj) (hs_le j) (hs_mesh j) t
  refine ⟨N, s, hN_pos, hs_zero, hs_N, hs_mono, hs_in, hs_avoid, h_slit, ?_, ?_⟩
  -- Continuity of θ
  · refine ContinuousOn.add continuousOn_const ?_
    refine continuousOn_finsetSum _ ?_
    intro j hj
    refine continuousOn_im_log_segRatio hγ hρ_pos h_dist_lb h_unif
      (hs_in j (Finset.mem_range.mp hj).le) (hs_in (j + 1) (Finset.mem_range.mp hj))
      (hs_le j) (hs_mesh j)
  -- Lift property
  · exact fun t ht => by
      simpa [hs_zero] using polar_form_of_partition hs_mono (fun j hj ↦ hs_avoid j hj.le)
        (by rw [hs_zero]; exact ht.1) (by rw [hs_N]; exact ht.2)

/-! ### Continuous arguments and their variation -/

section ContinuousArgument

open Complex

variable {c : ℝ → ℂ} {a b : ℝ}

/-- **Continuous arguments exist.** A curve continuous and nowhere zero on `[a, b]` has an
argument `θ` continuous on `[a, b]`: `c t = ‖c t‖ · exp (i θ t)` for every `t ∈ [a, b]`. -/
theorem exists_continuousOn_eq_norm_mul_exp (hc : ContinuousOn c (Icc a b))
    (hne : ∀ t ∈ Icc a b, c t ≠ 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧ ∀ t ∈ Icc a b, c t = ‖c t‖ * exp (I * θ t) := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨N, s, -, -, -, -, -, -, -, hθ, hlift⟩ :=
      exists_continuousOn_arg_lift_with_partition (w := 0) hab hc (by simpa using hne)
    exact ⟨_, hθ, fun t ht ↦ by simpa only [sub_zero] using hlift t ht⟩
  · exact ⟨0, continuousOn_const, fun t ht ↦ absurd ht (by simp [Icc_eq_empty_of_lt hab])⟩

/-- **The variation of a continuous argument is well defined.** Two continuous arguments `φ` and
`φ'` of a function `f` nowhere zero on a preconnected set `s` change by the same amount between
any two points `x` and `y` of `s`. -/
theorem sub_eq_sub_of_eq_norm_mul_exp {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℂ}
    {φ φ' : X → ℝ} {x y : X} (hs : IsPreconnected s) (hx : x ∈ s) (hy : y ∈ s)
    (hne : ∀ p ∈ s, f p ≠ 0) (hφ : ContinuousOn φ s) (hφ' : ContinuousOn φ' s)
    (hfφ : ∀ p ∈ s, f p = ‖f p‖ * exp (I * φ p))
    (hfφ' : ∀ p ∈ s, f p = ‖f p‖ * exp (I * φ' p)) :
    φ y - φ x = φ' y - φ' x := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  -- Both arguments lift the same map `s → Circle`, so they differ by a constant.
  obtain ⟨k, hk⟩ := Circle.exists_forall_eq_add_of_exp_eq (A := s)
    hφ.domRestrict hφ'.domRestrict fun p ↦ by
      apply Subtype.ext
      have hn : (‖f p‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne p p.property))
      rw [Circle.coe_exp, Circle.coe_exp, mul_comm _ I, mul_comm _ I]
      exact mul_left_cancel₀ hn ((hfφ p p.property).symm.trans (hfφ' p p.property))
  have ha := hk ⟨x, hx⟩
  have hb := hk ⟨y, hy⟩
  simp only [domRestrict_apply] at ha hb
  linarith

private theorem div_eq_norm_mul_exp_sub {w z : ℂ} {θ φ : ℝ}
    (hw : w = ‖w‖ * exp (I * θ)) (hz : z = ‖z‖ * exp (I * φ)) :
    w / z = ‖w / z‖ * exp (I * ((θ - φ : ℝ) : ℂ)) := by
  calc
    w / z = (‖w‖ * exp (I * θ)) / (‖z‖ * exp (I * φ)) := congrArg₂ (· / ·) hw hz
    _ = _ := by rw [norm_div, ofReal_div, ofReal_sub, mul_sub, exp_sub, mul_div_mul_comm]

/-- The variations of two continuous arguments differ by the change of the principal argument
of their quotient when the quotient stays in the slit plane. -/
theorem sub_eq_sub_add_arg_div_sub_arg_div {X : Type*} [TopologicalSpace X] {s : Set X}
    {W z : X → ℂ} {θ φ : X → ℝ} {x y : X} (hs : IsPreconnected s) (hx : x ∈ s) (hy : y ∈ s)
    (hθ : ContinuousOn θ s) (hφ : ContinuousOn φ s)
    (hW : ∀ p ∈ s, W p = ‖W p‖ * exp (I * θ p))
    (hz : ∀ p ∈ s, z p = ‖z p‖ * exp (I * φ p))
    (hslit : ∀ p ∈ s, W p / z p ∈ slitPlane) :
    θ y - θ x = φ y - φ x + (W y / z y).arg - (W x / z x).arg := by
  let q : X → ℂ := fun p ↦ exp (I * ((θ p - φ p : ℝ) : ℂ))
  have hpolar (p : X) (hp : p ∈ s) : W p / z p = ‖W p / z p‖ * q p :=
    div_eq_norm_mul_exp_sub (hW p hp) (hz p hp)
  have hpos (p : X) (hp : p ∈ s) : 0 < ‖W p / z p‖ :=
    norm_pos_iff.mpr (slitPlane_ne_zero (hslit p hp))
  have hq : MapsTo q s slitPlane := by
    intro p hp
    have h := TauCeti.div_ofReal_mem_slitPlane (hslit p hp) (hpos p hp)
    nth_rw 1 [hpolar p hp] at h
    rwa [mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (hpos p hp).ne')] at h
  have hqc : ContinuousOn q s :=
    continuous_exp.comp_continuousOn (continuousOn_const.mul
      (continuous_ofReal.comp_continuousOn (hθ.sub hφ)))
  have harg : ContinuousOn (fun p ↦ (W p / z p).arg) s :=
    (continuousOn_arg.comp hqc hq).congr fun p hp ↦ by
      nth_rw 1 [hpolar p hp]
      exact arg_ofReal_mul (hpos p hp) (q p)
  have h := sub_eq_sub_of_eq_norm_mul_exp hs hx hy
    (fun p hp ↦ slitPlane_ne_zero (hslit p hp)) (hθ.sub hφ) harg hpolar
    (fun p _ ↦ by rw [mul_comm I]; exact (norm_mul_exp_arg_mul_I (W p / z p)).symm)
  change θ y - φ y - (θ x - φ x) = (W y / z y).arg - (W x / z x).arg at h
  linarith

end ContinuousArgument

end TauCeti.Contour

namespace Complex

/-- Rotating the denominator through `α` decreases the quotient's principal argument by
`α` if the quotient stays in the slit plane during the rotation. -/
theorem arg_div_sub_arg_div_exp_mul_I {w a : ℂ} {α : ℝ}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, w / (exp (↑(r * α) * I) * a) ∈ slitPlane) :
    (w / a).arg - (w / (exp (α * I) * a)).arg = α := by
  let z : ℝ → ℂ := fun r ↦ exp (↑(r * α) * I) * a
  let ψ : ℝ → ℝ := fun r ↦ a.arg + r * α
  have hψ : ContinuousOn ψ (Icc 0 1) := by unfold ψ; fun_prop
  have hpolar (r : ℝ) (_ : r ∈ Icc (0 : ℝ) 1) : z r = ‖z r‖ * exp (I * ψ r) := by
    calc
      z r = exp (↑(r * α) * I) * (‖a‖ * exp (I * a.arg)) := by
        rw [mul_comm I, norm_mul_exp_arg_mul_I]
      _ = _ := by
        simp only [z, ψ, norm_mul, norm_exp_ofReal_mul_I, one_mul, ofReal_add, mul_add, exp_add]
        rw [mul_comm I (↑(r * α) : ℂ)]
        ring
  have hvar := TauCeti.Contour.sub_eq_sub_add_arg_div_sub_arg_div (W := fun _ ↦ w)
    (z := z) (θ := fun _ ↦ w.arg) (φ := ψ) isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    continuousOn_const hψ (fun _ _ ↦ by rw [mul_comm I, norm_mul_exp_arg_mul_I]) hpolar h
  simp only [z, ψ, sub_self, zero_mul, one_mul, ofReal_zero, exp_zero, add_zero] at hvar
  linarith

/-- When the denominator turns from `a` toward `b` through the angle `arg (b / a)`,
the principal argument of the quotient decreases by that angle if it stays in the slit plane. -/
theorem arg_div_sub_arg_div_eq_arg_div {w a b : ℂ} (hb : b ≠ 0)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, w / (exp (↑(r * (b / a).arg) * I) * a) ∈ slitPlane) :
    (w / a).arg - (w / b).arg = (b / a).arg := by
  have h0 := slitPlane_ne_zero (h 0 (left_mem_Icc.mpr zero_le_one))
  have hwa : w / a ≠ 0 := by simpa using h0
  have ha := (div_ne_zero_iff.mp hwa).2
  have hba := div_ne_zero hb ha
  have hend : w / (exp (↑(b / a).arg * I) * a) = (‖b / a‖ : ℂ) * (w / b) := by
    rw [exp_arg_mul_I hba]
    field_simp
  simpa only [hend, arg_ofReal_mul (norm_pos_iff.mpr hba)] using arg_div_sub_arg_div_exp_mul_I h

end Complex

namespace ContinuousOn

open Metric Real
open scoped Interval

/-- **Angle function of a curve in a circle.** A curve continuous on `[a, b]` with values in the
circle `sphere c r` factors through `circleMap c r` with a continuous angle: there is `θ`,
continuous on `[a, b]`, such that `γ t = circleMap c r (θ t)` for every `t ∈ [a, b]`. -/
theorem exists_continuousOn_circleMap_comp_eqOn {γ : ℝ → ℂ} {a b : ℝ} {c : ℂ} {r : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hmaps : MapsTo γ (Icc a b) (sphere c r)) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧ EqOn (circleMap c r ∘ θ) γ (Icc a b) := by
  rcases le_or_gt r 0 with hr | hr
  · -- A circle of nonpositive radius is at most the center, and any angle works.
    refine ⟨0, continuousOn_const, fun t ht ↦ ?_⟩
    have hdist : dist (γ t) c = r := hmaps ht
    obtain rfl : r = 0 := le_antisymm hr (hdist ▸ dist_nonneg)
    simpa [circleMap_zero_radius, eq_comm] using hdist
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, by simp [Icc_eq_empty_of_lt hba]⟩
  have havoid (t : ℝ) (ht : t ∈ Icc a b) : γ t ≠ c := by
    intro h
    have := hmaps ht
    rw [h, mem_sphere, dist_self] at this
    exact hr.ne this
  obtain ⟨N, s, -, -, -, -, -, -, -, hcont, hlift⟩ :=
    TauCeti.Contour.exists_continuousOn_arg_lift_with_partition hab hγ havoid
  refine ⟨_, hcont, fun t ht ↦ ?_⟩
  have hnorm : ‖γ t - c‖ = r := by simpa [dist_eq_norm] using hmaps ht
  rw [Function.comp_apply, circleMap, eq_comm, ← sub_eq_iff_eq_add', hlift t ht, hnorm,
    mul_comm Complex.I]

/-- A curve `circleMap c r ∘ θ` injective on a nonempty open interval `(a, b)` has nonzero radius:
for `r = 0` the curve is constant. -/
private theorem ne_zero_of_injOn_circleMap_comp_Ioo {θ : ℝ → ℝ} {a b : ℝ} {c : ℂ} {r : ℝ}
    (hab : a < b) (hinj : InjOn (circleMap c r ∘ θ) (Ioo a b)) : r ≠ 0 := by
  rintro rfl
  obtain ⟨s, has, hsb⟩ := exists_between hab
  obtain ⟨t, hst, htb⟩ := exists_between hsb
  exact hst.ne (hinj ⟨has, hsb⟩ ⟨has.trans hst, htb⟩ (by simp))

/-- An angle function `θ`, continuous on `[a, b]`, of a curve `circleMap c r ∘ θ` that is injective
on `(a, b)` is strictly monotone on `[a, b]` with a total turn of at most one full turn, or
strictly antitone with a total turn of at most one full turn. -/
theorem strictMonoOn_and_le_add_two_pi_or_strictAntiOn_and_le_add_two_pi {θ : ℝ → ℝ} {a b : ℝ}
    {c : ℂ} {r : ℝ} (hθ : ContinuousOn θ (Icc a b)) (hab : a ≤ b)
    (hinj : InjOn (circleMap c r ∘ θ) (Ioo a b)) :
    (StrictMonoOn θ (Icc a b) ∧ θ b ≤ θ a + 2 * π) ∨
      (StrictAntiOn θ (Icc a b) ∧ θ a ≤ θ b + 2 * π) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact Or.inl ⟨(subsingleton_Icc_of_ge le_rfl).strictMonoOn θ, by linarith [Real.pi_pos]⟩
  have hθinj : InjOn θ (Ioo a b) := fun s hs t ht h ↦ hinj hs ht (by simp [h])
  -- A turn of more than `2π` would repeat a point of `(a, b)`: two angles differing by `2π` are
  -- both attained strictly inside the interval.
  have hrepeat {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (h : θ t = θ s + 2 * π) :
      False := by
    obtain rfl : s = t := hinj hs ht (by
      simp only [Function.comp_apply, h]
      exact (periodic_circleMap c r _).symm)
    linarith [Real.pi_pos]
  rcases (hθ.mono Ioo_subset_Icc_self).strictMonoOn_of_injOn_Ioo hab hθinj with hmono | hanti
  · refine Or.inl ⟨hθ.strictMonoOn_Icc_of_strictMonoOn_Ioo hmono, ?_⟩
    by_contra! h
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Ioo hab.le hθ
      (show θ a + (θ b - θ a - 2 * π) / 2 ∈ Ioo (θ a) (θ b) by
        constructor <;> linarith [Real.pi_pos])
    obtain ⟨t, ht, htv⟩ := intermediate_value_Ioo hab.le hθ
      (show θ a + (θ b - θ a - 2 * π) / 2 + 2 * π ∈ Ioo (θ a) (θ b) by
        constructor <;> linarith [Real.pi_pos])
    exact hrepeat hs ht (by rw [hsv, htv])
  · refine Or.inr ⟨hθ.strictAntiOn_Icc_of_strictAntiOn_Ioo hanti, ?_⟩
    by_contra! h
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Ioo' hab.le hθ
      (show θ b + (θ a - θ b - 2 * π) / 2 ∈ Ioo (θ b) (θ a) by
        constructor <;> linarith [Real.pi_pos])
    obtain ⟨t, ht, htv⟩ := intermediate_value_Ioo' hab.le hθ
      (show θ b + (θ a - θ b - 2 * π) / 2 + 2 * π ∈ Ioo (θ b) (θ a) by
        constructor <;> linarith [Real.pi_pos])
    exact hrepeat hs ht (by rw [hsv, htv])

/-- An angle function `θ`, continuous on a nontrivial interval `[a, b]` (`a < b`), of a closed
curve `circleMap c r ∘ θ` that is injective on `(a, b)` increases or decreases by exactly one full
turn. -/
theorem monotoneOn_and_eq_add_two_pi_or_antitoneOn_and_eq_add_two_pi {θ : ℝ → ℝ} {a b : ℝ}
    {c : ℂ} {r : ℝ} (hθ : ContinuousOn θ (Icc a b)) (hab : a < b)
    (hinj : InjOn (circleMap c r ∘ θ) (Ioo a b))
    (hclosed : circleMap c r (θ a) = circleMap c r (θ b)) :
    (MonotoneOn θ (Icc a b) ∧ θ b = θ a + 2 * π) ∨
      (AntitoneOn θ (Icc a b) ∧ θ a = θ b + 2 * π) := by
  have hr := ne_zero_of_injOn_circleMap_comp_Ioo hab hinj
  -- A turn of less than `2π` could not close up.
  rcases hθ.strictMonoOn_and_le_add_two_pi_or_strictAntiOn_and_le_add_two_pi hab.le hinj with
    ⟨hmono, hle⟩ | ⟨hanti, hle⟩
  · have hlt := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
    refine Or.inl ⟨hmono.monotoneOn, hle.antisymm (not_lt.1 fun h ↦ ?_)⟩
    exact hlt.ne (eq_of_circleMap_eq hr (by rw [abs_lt]; constructor <;> linarith) hclosed)
  · have hlt := hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
    refine Or.inr ⟨hanti.antitoneOn, hle.antisymm (not_lt.1 fun h ↦ ?_)⟩
    exact hlt.ne' (eq_of_circleMap_eq hr (by rw [abs_lt]; constructor <;> linarith) hclosed)

/-- A continuous parametrization of a circle on `[a, b]` that is injective on `(a, b)` is
closed. -/
theorem apply_eq_apply_of_injOn_Ioo_of_image_eq_sphere {γ : ℝ → ℂ} {a b : ℝ} {c : ℂ} {r : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hab : a ≤ b) (hinj : InjOn γ (Ioo a b))
    (himage : γ '' Icc a b = sphere c r) : γ a = γ b := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  have hmaps : MapsTo γ (Icc a b) (sphere c r) := fun t ht ↦ by
    rw [← himage]
    exact mem_image_of_mem γ ht
  obtain ⟨θ, hθ, hθγ⟩ := exists_continuousOn_circleMap_comp_eqOn hγ hmaps
  have hinj' : InjOn (circleMap c r ∘ θ) (Ioo a b) :=
    hinj.congr (hθγ.symm.mono Ioo_subset_Icc_self)
  have hr₀ : 0 ≤ r := by
    rw [← mem_sphere.1 (hmaps (left_mem_Icc.2 hab.le))]
    exact dist_nonneg
  have hr : 0 < r := hr₀.lt_of_ne' (ne_zero_of_injOn_circleMap_comp_Ioo hab hinj')
  -- An angle function with values in `[u, v]` and a turn `v - u` below `2π` would miss a point of
  -- the circle.
  have hfull {u v : ℝ} (hle : v ≤ u + 2 * π) (hθuv : MapsTo θ (Icc a b) (Icc u v)) :
      v = u + 2 * π := by
    refine hle.antisymm (not_lt.1 fun h ↦ ?_)
    obtain ⟨t, ht, htφ⟩ : circleMap c r (v + (u + 2 * π - v) / 2) ∈ γ '' Icc a b := by
      rw [himage]
      exact circleMap_mem_sphere c hr.le _
    have hθt := eq_of_circleMap_eq hr.ne' (by
      rw [abs_lt]; constructor <;> linarith [Real.pi_pos, (hθuv ht).1, (hθuv ht).2])
      ((hθγ ht).trans htφ)
    linarith [(hθuv ht).2]
  have hturn : θ b = θ a + 2 * π ∨ θ a = θ b + 2 * π :=
    (hθ.strictMonoOn_and_le_add_two_pi_or_strictAntiOn_and_le_add_two_pi hab.le hinj').imp
      (fun ⟨hmono, hle⟩ ↦ hfull hle hmono.monotoneOn.mapsTo_Icc)
      (fun ⟨hanti, hle⟩ ↦ hfull hle hanti.antitoneOn.mapsTo_Icc)
  rcases hturn with h | h
  · calc γ a = circleMap c r (θ a) := (hθγ (left_mem_Icc.2 hab.le)).symm
      _ = circleMap c r (θ a + 2 * π) := (periodic_circleMap c r _).symm
      _ = circleMap c r (θ b) := by rw [h]
      _ = γ b := hθγ (right_mem_Icc.2 hab.le)
  · calc γ a = circleMap c r (θ a) := (hθγ (left_mem_Icc.2 hab.le)).symm
      _ = circleMap c r (θ b + 2 * π) := by rw [h]
      _ = circleMap c r (θ b) := periodic_circleMap c r _
      _ = γ b := hθγ (right_mem_Icc.2 hab.le)

end ContinuousOn

end
