/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Analysis.Convex.Section.Basic

/-!
# Dilating sections of convex functions

Write `S(x, h)` for the section of a convex function at `x` with a fixed slope and height `h`.
For `0 < h ≤ k` and `x ∈ Ω`, convexity alone gives `x + (h / k) (S(x, k) - x) ⊆ S(x, h)`:
contracting a section contracts the height at least as fast. This file records what follows from a
quantitative converse, that the dilation by a factor `1 + t > 1` maps `S(x, k / 2)` into `S(x, k)`.
Such a statement holds for solutions of the Monge–Ampère equation, by the chord-extension estimate
`MeasureTheory.Measure.exists_forall_add_smul_sub_mem_convexSection_two_mul`.

* Iterating the hypothesis, the dilation by `(1 + t) ^ j` maps `S(x, H / 2 ^ j)` into `S(x, H)`,
  so sections shrink to their centre at a geometric rate.
* If a dilated section at `y` lies in a section at `x`, then the section at `y` itself lies in a
  section at `x` whose height is only slightly larger than the height at which `y` occurs.

## Main statements

* `TauCeti.add_pow_smul_sub_mem_convexSection`: the iterated dilation;
* `ConvexOn.convexSection_subset_convexSection_of_add_smul_sub_mem`: nesting of sections with
  different centres;
* `TauCeti.eventually_convexSection_subset_ball`: sections shrink to their centre.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {Ω : Set E} {u : E → 𝕜} {x y : E} {ℓ m : E →ₗ[𝕜] 𝕜}

/-- **Iterated dilation of sections.** Suppose that for every height `k ≤ H` the dilation with
centre `x` and factor `1 + t` maps the section `S(x, k / 2)` into `S(x, k)`. Then the dilation with
centre `x` and factor `(1 + t) ^ j` maps `S(x, H / 2 ^ j)` into `S(x, H)`, for `0 ≤ H`. Neither
convexity of `u` nor a supporting slope is needed. -/
theorem add_pow_smul_sub_mem_convexSection {H t : 𝕜} (hH : 0 ≤ H)
    (h : ∀ k ≤ H, ∀ z ∈ convexSection Ω u x ℓ (k / 2), z + t • (z - x) ∈ convexSection Ω u x ℓ k)
    (j : ℕ) {z : E} (hz : z ∈ convexSection Ω u x ℓ (H / 2 ^ j)) :
    x + (1 + t) ^ j • (z - x) ∈ convexSection Ω u x ℓ H := by
  induction j generalizing z with
  | zero => simpa using hz
  | succ j ih =>
    have hstep := h (H / 2 ^ j) (div_le_self hH (one_le_pow₀ one_le_two)) z
      (by rwa [div_div, ← pow_succ])
    convert ih hstep using 1
    rw [pow_succ]
    module

/-- **Nesting of sections with different centres.** Let `u` be convex on `Ω` and let
`y ∈ S(x, r)`, `0 ≤ r`. If the dilation with centre `y` and factor `a ≥ 1` maps the section at `y`
with slope `m` and height `k` into `S(x, K)`, then that section lies in `S(x, s)` for every
`s ≥ r + K / a`. The slopes need not be supporting. -/
theorem _root_.ConvexOn.convexSection_subset_convexSection_of_add_smul_sub_mem (hu : ConvexOn 𝕜 Ω u)
    {r a k K s : 𝕜} (hy : y ∈ convexSection Ω u x ℓ r) (hr : 0 ≤ r) (ha : 1 ≤ a)
    (h : ∀ z ∈ convexSection Ω u y m k, y + a • (z - y) ∈ convexSection Ω u x ℓ K)
    (hs : r + K / a ≤ s) : convexSection Ω u y m k ⊆ convexSection Ω u x ℓ s := by
  intro z hz
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  set z' := y + a • (z - y)
  have hz' := h z hz
  have hainv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hcomb : z = (1 - a⁻¹) • y + a⁻¹ • z' := by
    simp only [z', smul_add, inv_smul_smul₀ ha0.ne']
    module
  rw [mem_convexSection_iff] at hy hz hz' ⊢
  refine ⟨hz.1, ?_⟩
  calc u z ≤ (1 - a⁻¹) * u y + a⁻¹ * u z' := by
        conv_lhs => rw [hcomb]
        exact hu.2 hy.1 hz'.1 (sub_nonneg.2 hainv) (by positivity) (by ring)
    _ < (1 - a⁻¹) * (u x + ℓ (y - x) + r) + a⁻¹ * (u x + ℓ (z' - x) + K) := by
        refine add_lt_add_of_le_of_lt ?_ ?_
        · exact mul_le_mul_of_nonneg_left hy.2.le (sub_nonneg.2 hainv)
        · exact mul_lt_mul_of_pos_left hz'.2 (by positivity)
    _ = u x + ℓ (z - x) + (r + K / a - a⁻¹ * r) := by
        conv_rhs => rw [hcomb]
        simp only [map_sub, map_add, map_smul, smul_eq_mul, div_eq_mul_inv]
        ring
    _ ≤ u x + ℓ (z - x) + s := by
        gcongr
        linarith [mul_nonneg (inv_nonneg.2 ha0.le) hr]

open Set Filter Metric Topology in
/-- **Sections shrink to their centre.** Suppose that `S(y, H)` is bounded, `H > 0`, and that, for
some `t > 0` and every height `k ≤ H`, the dilation with centre `y` and factor `1 + t` maps the
section `S(y, k / 2)` into `S(y, k)`. Then every ball about `y` contains the sections `S(y, k)` of
all sufficiently small heights `k`. -/
theorem eventually_convexSection_subset_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {u : E → ℝ} {y : E} {ℓ : E →ₗ[ℝ] ℝ} {H t η : ℝ} (hH : 0 < H) (ht : 0 < t)
    (hη : 0 < η) (hb : Bornology.IsBounded (convexSection Ω u y ℓ H))
    (h : ∀ k ≤ H, ∀ z ∈ convexSection Ω u y ℓ (k / 2), z + t • (z - y) ∈ convexSection Ω u y ℓ k) :
    ∀ᶠ k in 𝓝 0, convexSection Ω u y ℓ k ⊆ ball y η := by
  obtain ⟨R, hR⟩ := hb.subset_ball y
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (R / η) (show 1 < 1 + t by linarith)
  have hj0 : 0 < (1 + t) ^ j := by positivity
  filter_upwards [eventually_le_nhds (show 0 < H / 2 ^ j by positivity)] with k hk z hz
  have hz' := hR (add_pow_smul_sub_mem_convexSection hH.le h j (convexSection_mono_height hk hz))
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hj0.le] at hz'
  rw [div_lt_iff₀ hη] at hj
  rw [mem_ball_iff_norm]
  exact lt_of_mul_lt_mul_left (hz'.trans hj) hj0.le

end TauCeti
