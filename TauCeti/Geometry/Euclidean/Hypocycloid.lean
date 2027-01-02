/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.Ray
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Field.Lipschitz
import TauCeti.Analysis.RCLike.UnitBall
import TauCeti.Analysis.SpecialFunctions.Pow.CubeRoot
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.Topology.MetricSpace.CoboundedImage
import TauCeti.Topology.MetricSpace.ProperSpace

/-!
# Hypocycloids

For `n ≥ 3`, the map `Φ_n(z) = z + z^(1-n) / (n - 1)` sends the unit circle to the standard
hypocycloid `H_n` with `n` cusps. Up to scaling, this is the curve traced by a point of a circle of
radius `r > 0` rolling inside a circle of radius `n r`. For `n = 3` it is the deltoid and for
`n = 4` the astroid. The definitions below make sense for every natural number `n`, but have this
geometric meaning only for `n ≥ 3`.

For `n ≥ 3` the map `Φ_n` is injective on the closed exterior `|z| ≥ 1` of the unit disc. Hence
`H_n` is a Jordan curve, and `Φ_n` maps the open exterior `|z| > 1` onto the outside of `H_n`: it is
an explicit exterior conformal map. The closed region `P_n` bounded by `H_n`, the complement of
`Φ_n({|z| > 1})`, is therefore the filled hull of `H_n`, and its interior is a Jordan domain.

## Main definitions

* `TauCeti.hypocycloidMap n`: the map `Φ_n`.
* `TauCeti.hypocycloid n`: the hypocycloid `H_n = Φ_n({|z| = 1})`.
* `TauCeti.hypocycloidRegion n`: the region `P_n = ℂ ∖ Φ_n({|z| > 1})`.

## Main results

* `TauCeti.deriv_hypocycloidMap_eq_zero_iff`: the critical points of `Φ_n` are the `n`-th roots of
  unity, whose images are the cusps.
* `TauCeti.hypocycloidMap_injOn`: `Φ_n` is injective on `|z| ≥ 1`.
* `TauCeti.isJordanCurve_hypocycloid`: `H_n` is a Jordan curve.
* `TauCeti.hypocycloidRegion_eq_filledHull`: `P_n` is the filled hull of `H_n`.
* `TauCeti.isJordanDomain_interior_hypocycloidRegion`, `TauCeti.frontier_hypocycloidRegion`: the
  interior of `P_n` is a Jordan domain, and `P_n` has frontier `H_n`.
* `TauCeti.ball_subset_interior_hypocycloidRegion`: `P_n` contains a disc of radius
  `(n - 2) / (n - 1)` about `0`.
* `TauCeti.norm_hypocycloidMap_eq_iff`: for `n ≠ 1` and `|z| = 1`, the radius `|Φ_n(z)|` equals
  `n / (n - 1)` exactly when `z^n = 1`.
* `TauCeti.image_hypocycloid_inter_sphere`: for `n ≥ 2`, the scaled hypocycloid `((n - 1)/n) H_n`
  meets the unit circle exactly at the `n`-th roots of unity.
* `TauCeti.rollingCircle_eq_mul_hypocycloidMap`: the description of `H_n` by a rolling circle.
* `TauCeti.image_hypocycloid_four_eq`: the scaled astroid `(3/4) H_4` is the curve
  `|x|^(2/3) + |y|^(2/3) = 1`.
* `TauCeti.image_hypocycloid_four_inter_sphere`: the scaled astroid meets the unit circle
  exactly at `±1` and `±i`.

## References

* C. T. McMullen, *The question mark function, welding, and complex dynamics*, Invent. Math. **244**
  (2026), where the hypocycloid with `n` cusps is used.
-/

public section

open Bornology Complex Filter Metric Set Topology

namespace TauCeti

variable {n : ℕ} {z w : ℂ}

/-! ## The map and its derivative -/

/-- The map `Φ_n(z) = z + z^(1-n) / (n - 1)`. For `n ≥ 3`, its image of the unit circle is the
standard hypocycloid with `n` cusps. Its value at `z = 0` is a junk value. -/
noncomputable def hypocycloidMap (n : ℕ) (z : ℂ) : ℂ :=
  z + z ^ ((1 : ℤ) - n) / ((n : ℂ) - 1)

theorem hypocycloidMap_apply (n : ℕ) (z : ℂ) :
    hypocycloidMap n z = z + z ^ ((1 : ℤ) - n) / ((n : ℂ) - 1) := (rfl)

private theorem natCast_sub_one_ne_zero (hn : n ≠ 1) : (n : ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr (mod_cast hn)

/-- The derivative of `Φ_n` at `z ≠ 0` is `1 - z⁻ⁿ`. -/
theorem hasStrictDerivAt_hypocycloidMap (hn : n ≠ 1) (hz : z ≠ 0) :
    HasStrictDerivAt (hypocycloidMap n) (1 - (z ^ n)⁻¹) z := by
  have hn' := natCast_sub_one_ne_zero hn
  have h := (hasStrictDerivAt_id z).add
    ((hasStrictDerivAt_zpow ((1 : ℤ) - n) z (.inl hz)).div_const ((n : ℂ) - 1))
  refine h.congr_deriv ?_
  rw [show (1 : ℤ) - n - 1 = -n by ring, zpow_neg, zpow_natCast]
  push_cast
  field_simp
  ring

/-- The derivative of `Φ_n` at `z ≠ 0` is `1 - z⁻ⁿ`, as a `deriv`. -/
theorem deriv_hypocycloidMap (hn : n ≠ 1) (hz : z ≠ 0) :
    deriv (hypocycloidMap n) z = 1 - (z ^ n)⁻¹ :=
  (hasStrictDerivAt_hypocycloidMap hn hz).hasDerivAt.deriv

/-- The critical points of `Φ_n` are the `n`-th roots of unity. -/
theorem deriv_hypocycloidMap_eq_zero_iff (hn : n ≠ 1) (hz : z ≠ 0) :
    deriv (hypocycloidMap n) z = 0 ↔ z ^ n = 1 := by
  rw [deriv_hypocycloidMap hn hz, sub_eq_zero, eq_comm, inv_eq_one]

/-- `Φ_n` is continuous away from `0`. -/
theorem continuousOn_hypocycloidMap (n : ℕ) : ContinuousOn (hypocycloidMap n) {0}ᶜ :=
  continuousOn_id.add ((continuousOn_id.zpow₀ _ fun _ hz ↦ .inl hz).div_const _)

/-- The **cusps**: `Φ_n` sends an `n`-th root of unity `ω` to `n / (n - 1) · ω`. -/
theorem hypocycloidMap_of_pow_eq_one (hn : n ≠ 1) (hz : z ^ n = 1) :
    hypocycloidMap n z = n / (n - 1) * z := by
  have hn' := natCast_sub_one_ne_zero hn
  rcases eq_or_ne n 0 with rfl | h0
  · rcases eq_or_ne z 0 with rfl | - <;> simp [hypocycloidMap_apply, div_neg]
  have hz0 : z ≠ 0 := by rintro rfl; simp [h0] at hz
  rw [hypocycloidMap_apply, zpow_sub₀ hz0, zpow_one, zpow_natCast, hz]
  field_simp
  ring

/-- The cusps lie on the circle of radius `n / (n - 1)` about `0`. -/
theorem norm_hypocycloidMap_of_pow_eq_one (hn : 2 ≤ n) (hz : z ^ n = 1) :
    ‖hypocycloidMap n z‖ = n / (n - 1) := by
  have h1 : (1 : ℝ) ≤ n := mod_cast (by omega : 1 ≤ n)
  rw [hypocycloidMap_of_pow_eq_one (by omega) hz, norm_mul, norm_div, norm_natCast,
    ← ofReal_natCast, norm_ofReal_sub_one h1, norm_eq_one_of_pow_eq_one hz (by omega), mul_one]

/-! ## Injectivity on the closed exterior of the unit disc -/

/-- **Injectivity.** For `n ≥ 3`, `Φ_n` is injective on the closed exterior `|z| ≥ 1` of the unit
disc. For `n = 2` it is not: `Φ_2(z) = z + z⁻¹` folds the unit circle onto a segment. -/
theorem hypocycloidMap_injOn (hn : 3 ≤ n) : InjOn (hypocycloidMap n) {z | 1 ≤ ‖z‖} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro z hz w hw he
  simp only [mem_ofPred_eq] at hz hw
  by_contra hne
  have hi : ‖z⁻¹ - w⁻¹‖ ≤ ‖z - w‖ := by
    simpa only [one_pow, one_div] using norm_sq_div_sub_sq_div_le
      (c := (1 : ℂ)) (x := z) (y := w) (by simpa using hz) (by simpa using hw)
  have h := RCLike.norm_pow_sub_pow_lt (x := z⁻¹) (y := w⁻¹)
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz)
    (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw)
    (inv_injective.ne hne) (by omega : 2 ≤ m)
  have he' : z⁻¹ ^ m - w⁻¹ ^ m = (w - z) * m := by
    rw [← div_eq_iff (by exact_mod_cast (by omega : m ≠ 0) : (m : ℂ) ≠ 0), sub_div]
    simp only [hypocycloidMap_apply, Nat.cast_succ, add_sub_cancel_right,
      show (1 : ℤ) - (m + 1) = -m by ring, zpow_neg, zpow_natCast, inv_pow] at he ⊢
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ z]
    exact he
  rw [he', norm_mul, norm_sub_rev w z, Complex.norm_natCast, mul_comm] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))

/-- The hypothesis `3 ≤ n` in `TauCeti.hypocycloidMap_injOn` is sharp: `Φ_2(i) = Φ_2(-i)`. -/
example : ¬ InjOn (hypocycloidMap 2) {z | 1 ≤ ‖z‖} := by
  intro h
  have : I = -I := h (by simp) (by simp) (by norm_num [hypocycloidMap_apply])
  have him := congrArg Complex.im this
  norm_num at him

/-! ## The curve -/

/-- The standard **hypocycloid** `H_n = Φ_n({|z| = 1})`. For `n ≥ 3` it is a Jordan curve with `n`
cusps. -/
noncomputable def hypocycloid (n : ℕ) : Set ℂ := hypocycloidMap n '' sphere 0 1

theorem hypocycloid_def (n : ℕ) : hypocycloid n = hypocycloidMap n '' sphere 0 1 := (rfl)

/-- The points of `H_n` are the values of `Φ_n` on the unit circle. -/
@[simp]
theorem mem_hypocycloid_iff : w ∈ hypocycloid n ↔ ∃ z, ‖z‖ = 1 ∧ hypocycloidMap n z = w := by
  simp [hypocycloid_def]

theorem hypocycloidMap_mem_hypocycloid (n : ℕ) (hz : ‖z‖ = 1) :
    hypocycloidMap n z ∈ hypocycloid n :=
  mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hz)

private theorem sphere_subset_compl_zero : sphere (0 : ℂ) 1 ⊆ {0}ᶜ :=
  fun _ hz ↦ ne_zero_of_mem_unit_sphere ⟨_, hz⟩

/-- The value of `Φ_n` at the point `exp(it)` of the unit circle. -/
theorem hypocycloidMap_exp_mul_I (n : ℕ) (t : ℝ) :
    hypocycloidMap n (exp (t * I)) = exp (t * I) + exp (-((n - 1) * t * I)) / (n - 1) := by
  rw [hypocycloidMap_apply, ← exp_intCast_mul]
  push_cast
  rw [show (1 - (n : ℂ)) * (t * I) = -((n - 1) * t * I) by ring]

/-- The hypocycloid is the closed curve `t ↦ Φ_n(exp(it))`. -/
theorem hypocycloid_eq_range (n : ℕ) :
    hypocycloid n = range fun t : ℝ ↦ hypocycloidMap n (exp (t * I)) := by
  have h := range_exp_mul_I
  rw [hypocycloid_def, ← h, ← range_comp]
  rfl

/-- **The rolling circle.** For `n ≥ 3` and `r > 0`, a point of a circle of radius `r` that rolls
without slipping inside the circle of radius `n r` about `0`, starting at `n r`, traces the
hypocycloid scaled by `(n - 1) r`: the centre of the rolling circle is `(n - 1) r exp(it)`, and the
circle has turned by `-(n - 1) t` about it. The identity itself holds for all `n ≠ 1` and all
real `r`. -/
theorem rollingCircle_eq_mul_hypocycloidMap (hn : n ≠ 1) (r t : ℝ) :
    (n - 1) * r * exp (t * I) + r * exp (-((n - 1) * t * I)) =
      (n - 1) * r * hypocycloidMap n (exp (t * I)) := by
  have hn' := natCast_sub_one_ne_zero hn
  rw [hypocycloidMap_exp_mul_I]
  field_simp

/-- For `n ≥ 3`, the hypocycloid with `n` cusps is a **Jordan curve**. -/
theorem isJordanCurve_hypocycloid (hn : 3 ≤ n) : IsJordanCurve (hypocycloid n) :=
  (isJordanCurve_sphere 0 one_pos).image
    ((continuousOn_hypocycloidMap n).mono sphere_subset_compl_zero)
    ((hypocycloidMap_injOn hn).mono fun _ hz ↦ (mem_sphere_zero_iff_norm.mp hz).ge)

/-! ## The region -/

/-- The set `P_n = ℂ ∖ Φ_n({|z| > 1})`. For `n ≥ 3` it is the closed region bounded by the standard
hypocycloid. -/
noncomputable def hypocycloidRegion (n : ℕ) : Set ℂ := (hypocycloidMap n '' {z | 1 < ‖z‖})ᶜ

theorem hypocycloidRegion_def (n : ℕ) :
    hypocycloidRegion n = (hypocycloidMap n '' {z | 1 < ‖z‖})ᶜ := (rfl)

/-- The points of `P_n` are those that `Φ_n` does not take on `|z| > 1`. -/
theorem mem_hypocycloidRegion_iff :
    w ∈ hypocycloidRegion n ↔ ∀ z, 1 < ‖z‖ → hypocycloidMap n z ≠ w := by
  simp [hypocycloidRegion_def]

/-- On the closed exterior of the unit disc, `Φ_n` moves each point by at most `1 / (n - 1)`. -/
theorem norm_hypocycloidMap_sub_self_le (hn : n ≠ 0) (hz : 1 ≤ ‖z‖) :
    ‖hypocycloidMap n z - z‖ ≤ 1 / (n - 1) := by
  have h1 : (1 : ℝ) ≤ n := mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [hypocycloidMap_apply, add_sub_cancel_left, norm_div, norm_zpow, ← ofReal_natCast,
    norm_ofReal_sub_one h1]
  gcongr
  exact zpow_le_one_of_nonpos₀ hz (by omega)

/-- On the closed exterior of the unit disc, `‖Φ_n(z)‖ ≥ ‖z‖ - 1 / (n - 1)`. In particular `Φ_n`
tends to infinity at infinity. -/
theorem sub_le_norm_hypocycloidMap (hn : n ≠ 0) (hz : 1 ≤ ‖z‖) :
    ‖z‖ - 1 / (n - 1) ≤ ‖hypocycloidMap n z‖ := by
  have h := norm_sub_norm_le z (hypocycloidMap n z)
  rw [norm_sub_rev] at h
  linarith [norm_hypocycloidMap_sub_self_le hn hz]

/-- `Φ_n` maps the exterior of the unit disc outside the disc of radius `(n - 2) / (n - 1)`. -/
theorem lt_norm_hypocycloidMap (hn : n ≠ 0) (hz : 1 < ‖z‖) :
    ((n : ℝ) - 2) / (n - 1) < ‖hypocycloidMap n z‖ := by
  have h1 : (1 : ℝ) ≤ n := mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hle : ((n : ℝ) - 2) / (n - 1) ≤ 1 - 1 / (n - 1) := by
    rcases h1.eq_or_lt with h | h
    · simp [← h]
    · have : (n : ℝ) - 1 ≠ 0 := (sub_pos.mpr h).ne'
      exact le_of_eq (by field_simp; ring)
  linarith [sub_le_norm_hypocycloidMap hn hz.le]

private theorem exterior_eq : {z : ℂ | 1 < ‖z‖} = (closedBall 0 1)ᶜ := by ext; simp

private theorem exterior_subset_compl_zero : {z : ℂ | 1 ≤ ‖z‖} ⊆ {0}ᶜ := by
  rintro _ h rfl
  norm_num at h

/-- `Φ_n` maps closed subsets of `|z| ≥ 1` to closed sets: it is proper there. -/
theorem isClosed_image_hypocycloidMap (hn : n ≠ 0) {S : Set ℂ} (hS : IsClosed S)
    (hS1 : S ⊆ {z | 1 ≤ ‖z‖}) : IsClosed (hypocycloidMap n '' S) := by
  refine isClosed_image_of_tendsto_cobounded hS
    ((continuousOn_hypocycloidMap n).mono (hS1.trans exterior_subset_compl_zero)) ?_
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ (f₁ := fun z ↦ ‖z‖ - 1 / ((n : ℝ) - 1)) ?_ ?_
  · filter_upwards [mem_inf_of_right (mem_principal_self S)] with z hz
    exact sub_le_norm_hypocycloidMap hn (hS1 hz)
  · simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _
      ((tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left)

private theorem isOpen_image_exterior (hn : 2 ≤ n) :
    IsOpen (hypocycloidMap n '' {z | 1 < ‖z‖}) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have hz' : 1 < ‖z‖ := hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (one_pos.trans hz')
  have hd : 1 - (z ^ n)⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, inv_eq_one]
    intro h
    exact hz'.ne' (norm_eq_one_of_pow_eq_one h (by omega))
  rw [← (hasStrictDerivAt_hypocycloidMap (by omega) hz0).map_nhds_eq hd]
  exact image_mem_map ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)

/-- For `n ≥ 3`, `Φ_n` maps the exterior `|z| > 1` of the unit disc onto the outside of the
hypocycloid, the unbounded component of its complement. -/
theorem image_hypocycloidMap_eq_compl_filledHull (hn : 3 ≤ n) :
    hypocycloidMap n '' {z | 1 < ‖z‖} = (filledHull (hypocycloid n))ᶜ := by
  have hcirc : sphere (0 : ℂ) 1 ⊆ {z | 1 ≤ ‖z‖} := fun z hz ↦ (mem_sphere_zero_iff_norm.mp hz).ge
  have hext : {z : ℂ | 1 < ‖z‖} ⊆ {z | 1 ≤ ‖z‖} := fun z (hz : 1 < ‖z‖) ↦ hz.le
  refine eq_compl_filledHull_of_frontier_subset one_lt_rank_real_complex
    (isJordanCurve_hypocycloid hn).isCompact.isBounded ?_ ?_ ?_ ?_
  · refine IsPreconnected.image ?_ _
      ((continuousOn_hypocycloidMap n).mono (hext.trans exterior_subset_compl_zero))
    rw [exterior_eq]
    exact isPreconnected_compl_closedBall one_lt_rank_real_complex _ _
  · -- Every `z` in the exterior is within `1 / (n - 1)` of the image.
    intro hb
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    refine NormedSpace.unbounded_univ ℝ ℂ (isBounded_iff_forall_norm_le.mpr
      ⟨max 1 (R + 1 / ((n : ℝ) - 1)), fun z _ ↦ ?_⟩)
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · exact hz.trans (le_max_left _ _)
    · refine le_max_of_le_right ?_
      linarith [sub_le_norm_hypocycloidMap (n := n) (by omega) hz.le,
        hR _ (mem_image_of_mem _ hz)]
  · exact Disjoint.image (disjoint_left.mpr fun z (hz : 1 < ‖z‖) hz' ↦
      hz.ne' (mem_sphere_zero_iff_norm.mp hz')) (hypocycloidMap_injOn hn) hext hcirc
  · rw [(isOpen_image_exterior (by omega)).frontier_eq, sdiff_subset_iff, hypocycloid_def,
      ← image_union]
    have hunion : {z : ℂ | 1 < ‖z‖} ∪ sphere 0 1 = {z | 1 ≤ ‖z‖} := by
      ext z
      simp [le_iff_lt_or_eq, eq_comm]
    rw [hunion]
    exact closure_minimal (image_mono hext) (isClosed_image_hypocycloidMap (by omega)
      (isClosed_le continuous_const continuous_norm) subset_rfl)

/-- **The region is the filled hull of the curve**, for `n ≥ 3`. -/
theorem hypocycloidRegion_eq_filledHull (hn : 3 ≤ n) :
    hypocycloidRegion n = filledHull (hypocycloid n) := by
  rw [hypocycloidRegion_def, image_hypocycloidMap_eq_compl_filledHull hn, compl_compl]

/-- For `n ≥ 3`, the hypocycloid is the frontier of the region it bounds. -/
theorem frontier_hypocycloidRegion (hn : 3 ≤ n) :
    frontier (hypocycloidRegion n) = hypocycloid n := by
  rw [hypocycloidRegion_eq_filledHull hn, (isJordanCurve_hypocycloid hn).frontier_filledHull]

/-- For `n ≥ 3`, the interior of the region is the region without the hypocycloid. -/
theorem interior_hypocycloidRegion (hn : 3 ≤ n) :
    interior (hypocycloidRegion n) = hypocycloidRegion n \ hypocycloid n := by
  rw [hypocycloidRegion_eq_filledHull hn, (isJordanCurve_hypocycloid hn).interior_filledHull]

/-- For `n ≥ 3`, the region bounded by the hypocycloid is compact. -/
theorem isCompact_hypocycloidRegion (hn : 3 ≤ n) : IsCompact (hypocycloidRegion n) := by
  have hJ := isJordanCurve_hypocycloid hn
  rw [hypocycloidRegion_eq_filledHull hn]
  exact isCompact_of_isClosed_isBounded hJ.isClosed.isClosed_filledHull
    (isBounded_filledHull.mpr hJ.isCompact.isBounded)

/-- For `n ≥ 3`, the interior of the region bounded by the hypocycloid is a Jordan domain. -/
theorem isJordanDomain_interior_hypocycloidRegion (hn : 3 ≤ n) :
    IsJordanDomain (interior (hypocycloidRegion n)) := by
  rw [interior_hypocycloidRegion hn, hypocycloidRegion_eq_filledHull hn]
  exact (isJordanCurve_hypocycloid hn).isJordanDomain_filledHull_sdiff

/-- The region contains the open disc of radius `(n - 2) / (n - 1)` about `0` in its interior. -/
theorem ball_subset_interior_hypocycloidRegion (hn : n ≠ 0) :
    ball 0 (((n : ℝ) - 2) / (n - 1)) ⊆ interior (hypocycloidRegion n) := by
  refine interior_maximal ?_ isOpen_ball
  refine fun w hw ↦ mem_hypocycloidRegion_iff.mpr ?_
  rintro z hz rfl
  exact (mem_ball_zero_iff.mp hw).not_gt (lt_norm_hypocycloidMap hn hz)

/-- For `n ≥ 3`, the point `0` is interior to the region. -/
theorem zero_mem_interior_hypocycloidRegion (hn : 3 ≤ n) :
    0 ∈ interior (hypocycloidRegion n) := by
  have : (3 : ℝ) ≤ n := mod_cast hn
  exact ball_subset_interior_hypocycloidRegion (by omega)
    (mem_ball_self (div_pos (by linarith) (by linarith)))

/-- For `n ≥ 3`, the interior of the region is the component of `0` in the complement of the
hypocycloid. The region is compact by `TauCeti.isCompact_hypocycloidRegion`. -/
theorem connectedComponentIn_compl_hypocycloid_zero (hn : 3 ≤ n) :
    connectedComponentIn (hypocycloid n)ᶜ 0 = interior (hypocycloidRegion n) := by
  have h0 := zero_mem_interior_hypocycloidRegion hn
  rw [interior_hypocycloidRegion hn, hypocycloidRegion_eq_filledHull hn] at h0 ⊢
  exact ((isJordanCurve_hypocycloid hn).filledHull_sdiff_eq_connectedComponentIn h0).symm

/-- A general hypocycloid with `n` cusps is a similar image `c + λ H_n`; for `n ≥ 3` the
corresponding image `c + λ P_n` of the region is its filled hull. -/
theorem image_hypocycloidRegion_eq_filledHull (hn : 3 ≤ n) (c : ℂ) {l : ℂ} (hl : l ≠ 0) :
    (fun z ↦ c + l * z) '' hypocycloidRegion n =
      filledHull ((fun z ↦ c + l * z) '' hypocycloid n) := by
  let e : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ l hl).trans (Homeomorph.addLeft c)
  have he : (fun z ↦ c + l * z) = e := by ext; simp [e]
  rw [hypocycloidRegion_eq_filledHull hn, he, e.image_filledHull fun _ ↦ e.isBounded_image_iff]

/-! ## Cusps on the outer circle -/

/-- For `n ≠ 1` and `z` on the unit circle, `Φ_n(z)` has the cusp radius `n / (n - 1)` exactly when
`z ^ n = 1`. -/
theorem norm_hypocycloidMap_eq_iff (hn : n ≠ 1) (hz : ‖z‖ = 1) :
    ‖hypocycloidMap n z‖ = n / (n - 1) ↔ z ^ n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hypocycloidMap_apply, div_neg]
  have hn2 : 2 ≤ n := by omega
  refine ⟨fun h ↦ ?_, norm_hypocycloidMap_of_pow_eq_one hn2⟩
  have h1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hnorm : ‖z ^ ((1 : ℤ) - n) / ((n : ℂ) - 1)‖ = 1 / ((n : ℝ) - 1) := by
    rw [norm_div, norm_zpow, hz, one_zpow, ← ofReal_natCast, norm_ofReal_sub_one h1.le]
  rw [hypocycloidMap_apply] at h
  have hr := sameRay_iff_norm_add.mpr (h.trans (by
    rw [hz, hnorm]
    field_simp
    ring))
  have he := hr.norm_smul_eq
  rw [hz, one_smul, hnorm, real_smul] at he
  push_cast at he
  have hn' := natCast_sub_one_ne_zero hn
  have hpow : z ^ ((1 : ℤ) - n) = z := by
    rw [one_div, inv_mul_eq_div] at he
    exact (div_left_inj₀ hn').mp he
  rw [zpow_sub₀ hz0, zpow_one, zpow_natCast] at hpow
  apply mul_left_cancel₀ hz0
  exact ((div_eq_iff (pow_ne_zero n hz0)).mp hpow).symm.trans (mul_one z).symm

/-- For `n ≥ 2`, after scaling the cusp radius to one, the hypocycloid meets the unit circle
precisely at the `n`-th roots of unity. This includes `n = 2`, where the scaled
hypocycloid is the segment from `-1` to `1`. -/
theorem image_hypocycloid_inter_sphere (hn : 2 ≤ n) :
    ((fun z ↦ ((n : ℂ) - 1) / n * z) '' hypocycloid n) ∩ sphere 0 1 =
      {z | z ^ n = 1} := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hc (w : ℂ) (hw : w ^ n = 1) :
      ((n : ℂ) - 1) / n * hypocycloidMap n w = w := by
    have hn' : (n : ℂ) - 1 ≠ 0 := natCast_sub_one_ne_zero (by omega)
    rw [hypocycloidMap_of_pow_eq_one (by omega) hw]
    field_simp
  ext z
  simp only [mem_inter_iff, mem_image, mem_hypocycloid_iff, mem_sphere_zero_iff_norm,
    mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, h⟩
    rw [norm_mul, norm_div, norm_natCast, ← ofReal_natCast, norm_ofReal_sub_one h1.le] at h
    have he : w ^ n = 1 := (norm_hypocycloidMap_eq_iff (by omega) hw).mp (by
      field_simp at h ⊢
      linarith)
    rwa [hc w he]
  · intro h
    have hz := norm_eq_one_of_pow_eq_one h (by omega)
    exact ⟨⟨_, ⟨z, hz, rfl⟩, hc z h⟩, hz⟩

/-! ## The deltoid and the astroid -/

/-- The deltoid, `n = 3`, is the curve `exp(it) + exp(-2it) / 2`. -/
example (t : ℝ) : hypocycloidMap 3 (exp (t * I)) = exp (t * I) + exp (-(2 * t * I)) / 2 := by
  rw [hypocycloidMap_exp_mul_I]
  norm_num

/-- The cusps of the deltoid are `3ω/2` for `ω³ = 1`. -/
example (hz : z ^ 3 = 1) : hypocycloidMap 3 z = 3 * z / 2 := by
  rw [hypocycloidMap_of_pow_eq_one (by norm_num) hz]
  norm_num
  ring

/-- On the unit circle, `(3/4) Φ_4` cubes the two coordinates. -/
theorem hypocycloidMap_four_of_norm_eq_one (hz : ‖z‖ = 1) :
    3 / 4 * hypocycloidMap 4 z = (z.re ^ 3 : ℝ) + (z.im ^ 3 : ℝ) * I := by
  have hsq := re_sq_add_im_sq_of_mem_sphere (mem_sphere_zero_iff_norm.mpr hz)
  have hinv : z⁻¹ = z.re - z.im * I :=
    (Complex.inv_eq_conj hz).trans (RCLike.conj_eq_re_sub_im z)
  have hpow : z ^ ((1 : ℤ) - (4 : ℕ)) = z⁻¹ ^ 3 := by
    rw [show (1 : ℤ) - (4 : ℕ) = -(3 : ℕ) by norm_num, zpow_neg, zpow_natCast, inv_pow]
  have hsq' : (z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2 = 1 := mod_cast hsq
  rw [hypocycloidMap_apply, hpow, hinv]
  nth_rw 1 [← re_add_im z]
  push_cast
  linear_combination (-3 / 4 * (z.re : ℂ) - 3 / 4 * z.im * I) * hsq' +
    (3 / 4 * (z.re : ℂ) * z.im ^ 2 - 1 / 4 * z.im ^ 3 * I) * I_sq

/-- The **astroid**, `n = 4`, scaled by `3/4`, is the curve `cos³ t + i sin³ t`. -/
theorem hypocycloidMap_four_exp_mul_I (t : ℝ) :
    3 / 4 * hypocycloidMap 4 (exp (t * I)) = (Real.cos t ^ 3 : ℝ) + (Real.sin t ^ 3 : ℝ) * I := by
  rw [hypocycloidMap_four_of_norm_eq_one (norm_exp_ofReal_mul_I t), exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im]

/-- **The equation of the astroid**: the hypocycloid with four cusps, scaled by `3/4`, is the curve
`|x|^(2/3) + |y|^(2/3) = 1`. -/
theorem image_hypocycloid_four_eq :
    (fun z ↦ 3 / 4 * z) '' hypocycloid 4 =
      {z | |z.re| ^ (2 / 3 : ℝ) + |z.im| ^ (2 / 3 : ℝ) = 1} := by
  have hnorm (z : ℂ) : ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
  have hcube (x : ℝ) : |x ^ 3| ^ (2 / 3 : ℝ) = x ^ 2 := by
    simpa using Real.abs_pow_rpow_div_natCast x three_ne_zero 2
  ext z
  simp only [mem_image, mem_hypocycloid_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h := hypocycloidMap_four_of_norm_eq_one hu
    rw [← mk_eq_add_mul_I] at h
    rw [h, hcube, hcube, (hnorm u).mp hu]
  · intro hz
    rw [← pow_three_cubeRoot z.re, ← pow_three_cubeRoot z.im, hcube,
      hcube] at hz
    have hu : ‖(⟨cubeRoot z.re, cubeRoot z.im⟩ : ℂ)‖ = 1 := (hnorm _).mpr hz
    refine ⟨_, ⟨_, hu, rfl⟩, ?_⟩
    rw [hypocycloidMap_four_of_norm_eq_one hu, pow_three_cubeRoot, pow_three_cubeRoot, re_add_im]

/-- The scaled astroid `(3/4) H_4` meets the unit circle exactly at `1`, `-1`, `i` and `-i`. -/
theorem image_hypocycloid_four_inter_sphere :
    ((fun z ↦ 3 / 4 * z) '' hypocycloid 4) ∩ sphere 0 1 = {1, -1, I, -I} := by
  rw [show (3 / 4 : ℂ) = (((4 : ℕ) : ℂ) - 1) / (4 : ℕ) by norm_num,
    image_hypocycloid_inter_sphere (by decide)]
  ext z
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, sq_eq_one_iff, sq_eq_one_iff,
    ← I_sq, sq_eq_sq_iff_eq_or_eq_neg, or_assoc]

end TauCeti
