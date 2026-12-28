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
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.Ball.Exterior
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.LinearAlgebra.Complex.Finrank

/-!
# Hypocycloids

The map `Φ_n(z) = z + z^(1-n) / (n - 1)` sends the unit circle to the standard hypocycloid `H_n`
with `n` cusps, the curve traced by a point of a circle of radius `r` rolling inside a circle of
radius `n r`, up to scaling. For `n = 3` it is the deltoid and for `n = 4` the astroid.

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
* `TauCeti.rollingCircle_eq_mul_hypocycloidMap`: the description of `H_n` by a rolling circle.
* `TauCeti.image_hypocycloid_four_eq`: the astroid is the curve `|x|^(2/3) + |y|^(2/3) = 1`.

## References

* C. T. McMullen, *The question mark function, welding, and complex dynamics*, Invent. Math. **244**
  (2026), where the hypocycloid with `n` cusps is used.
-/

public section

open Bornology Complex Filter Metric Set Topology

namespace TauCeti

variable {n : ℕ} {z w : ℂ}

/-! ## The map and its derivative -/

/-- The map `Φ_n(z) = z + z^(1-n) / (n - 1)`, whose image of the unit circle is the standard
hypocycloid with `n` cusps. Its value at `z = 0` is a junk value. -/
noncomputable def hypocycloidMap (n : ℕ) (z : ℂ) : ℂ :=
  z + z ^ ((1 : ℤ) - n) / ((n : ℂ) - 1)

theorem hypocycloidMap_apply (n : ℕ) (z : ℂ) :
    hypocycloidMap n z = z + z ^ ((1 : ℤ) - n) / ((n : ℂ) - 1) := (rfl)

private theorem natCast_sub_one_ne_zero (hn : n ≠ 1) : (n : ℂ) - 1 ≠ 0 :=
  sub_ne_zero.mpr (mod_cast hn)

private theorem norm_natCast_sub_one (hn : n ≠ 0) : ‖(n : ℂ) - 1‖ = n - 1 := by
  have h1 := Nat.one_le_iff_ne_zero.mpr hn
  rw [← Nat.cast_one, ← Nat.cast_sub h1, norm_natCast, Nat.cast_sub h1, Nat.cast_one]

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
  rw [hypocycloidMap_of_pow_eq_one (by omega) hz, norm_mul, norm_div,
    norm_natCast_sub_one (by omega), norm_natCast, norm_eq_one_of_pow_eq_one hz (by omega), mul_one]

/-! ## Injectivity on the closed exterior of the unit disc -/

/-- The difference of two values of `Φ_{m+1}`, factored by a geometric sum. -/
private theorem hypocycloidMap_succ_sub {m : ℕ} (hm : m ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    m * (hypocycloidMap (m + 1) z - hypocycloidMap (m + 1) w) =
      (z - w) * (m - ∑ i ∈ Finset.range m, z⁻¹ ^ (i + 1) * w⁻¹ ^ (m - i)) := by
  have hm' : (m : ℂ) ≠ 0 := mod_cast hm
  have hsum : ∑ i ∈ Finset.range m, z⁻¹ ^ (i + 1) * w⁻¹ ^ (m - i) =
      z⁻¹ * w⁻¹ * ∑ i ∈ Finset.range m, z⁻¹ ^ i * w⁻¹ ^ (m - 1 - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show m - i = m - 1 - i + 1 by omega]
    ring
  have hgeom := (Commute.all z⁻¹ w⁻¹).geom_sum₂_mul m
  have hpow (x : ℂ) : x ^ ((1 : ℤ) - (m + 1 : ℕ)) = x⁻¹ ^ m := by
    rw [show (1 : ℤ) - (m + 1 : ℕ) = -m by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
  have hzw : (z - w) * (z⁻¹ * w⁻¹) = -(z⁻¹ - w⁻¹) := by field_simp; ring
  rw [hypocycloidMap_apply, hypocycloidMap_apply, hpow, hpow, hsum]
  push_cast
  rw [add_sub_cancel_right]
  calc _ = m * (z - w) + (z⁻¹ ^ m - w⁻¹ ^ m) := by field_simp; ring
    _ = _ := by rw [← hgeom]; linear_combination
                  (∑ i ∈ Finset.range m, z⁻¹ ^ i * w⁻¹ ^ (m - 1 - i)) * hzw

/-- **Injectivity.** For `n ≥ 3`, `Φ_n` is injective on the closed exterior `|z| ≥ 1` of the unit
disc. For `n = 2` it is not: `Φ_2(z) = z + z⁻¹` folds the unit circle onto a segment. -/
theorem hypocycloidMap_injOn (hn : 3 ≤ n) : InjOn (hypocycloidMap n) {z | 1 ≤ ‖z‖} := by
  intro z (hz : 1 ≤ ‖z‖) w (hw : 1 ≤ ‖w‖) h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hz)
  have hw0 : w ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hw)
  by_contra hne
  have hfac := hypocycloidMap_succ_sub (m := m) (by omega) hz0 hw0
  rw [h, sub_self, mul_zero, zero_eq_mul, or_iff_right (sub_ne_zero.mpr hne), sub_eq_zero] at hfac
  -- The `m` summands have norm at most one and add up to `m`, so each of them is one.
  have hone (i : ℕ) (hi : i < m) : z⁻¹ ^ (i + 1) * w⁻¹ ^ (m - i) = 1 := by
    refine Multiset.eq_one_of_re_sum_eq_card_of_norm_le_one
      ((Finset.range m).val.map fun i ↦ z⁻¹ ^ (i + 1) * w⁻¹ ^ (m - i)) ?_ ?_ _
      (Multiset.mem_map_of_mem _ (Finset.mem_range.mpr hi))
    · rw [← Finset.sum_eq_multiset_sum, ← hfac]
      simp
    · simp only [Multiset.mem_map, forall_exists_index, and_imp]
      rintro _ i - rfl
      rw [norm_mul, norm_pow, norm_pow, norm_inv, norm_inv]
      exact (mul_le_mul (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hz))
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hw)) (by positivity)
        zero_le_one).trans_eq (one_mul 1)
  -- Comparing the first two summands gives `z⁻¹ = w⁻¹`.
  have h0 := hone 0 (by omega)
  have h1 := hone 1 (by omega)
  rw [show m - 0 = m - 1 + 1 by omega] at h0
  refine hne (inv_injective (mul_left_cancel₀
    (mul_ne_zero (inv_ne_zero hz0) (pow_ne_zero (m - 1) (inv_ne_zero hw0))) ?_))
  linear_combination h1 - h0

/-- The hypothesis `3 ≤ n` in `TauCeti.hypocycloidMap_injOn` is sharp: `Φ_2(i) = Φ_2(-i)`. -/
example : ¬ InjOn (hypocycloidMap 2) {z | 1 ≤ ‖z‖} := by
  intro h
  have : I = -I := h (by simp) (by simp) (by norm_num [hypocycloidMap_apply])
  have him := congrArg Complex.im this
  norm_num at him

/-! ## The curve -/

/-- The standard **hypocycloid** `H_n = Φ_n({|z| = 1})` with `n` cusps. -/
noncomputable def hypocycloid (n : ℕ) : Set ℂ := hypocycloidMap n '' sphere 0 1

theorem hypocycloid_def (n : ℕ) : hypocycloid n = hypocycloidMap n '' sphere 0 1 := (rfl)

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
  ring_nf

/-- The hypocycloid is the closed curve `t ↦ Φ_n(exp(it))`. -/
theorem hypocycloid_eq_range (n : ℕ) :
    hypocycloid n = range fun t : ℝ ↦ hypocycloidMap n (exp (t * I)) := by
  have h := range_exp_mul_I
  rw [hypocycloid_def, ← h, ← range_comp]
  rfl

/-- **The rolling circle.** A point of a circle of radius `r` that rolls without slipping inside the
circle of radius `n r` about `0`, starting at `n r`, traces the hypocycloid scaled by `(n - 1) r`:
the centre of the rolling circle is `(n - 1) r exp(it)`, and the circle has turned by
`-(n - 1) t` about it. -/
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

/-- The closed region `P_n = ℂ ∖ Φ_n({|z| > 1})` bounded by the standard hypocycloid. -/
noncomputable def hypocycloidRegion (n : ℕ) : Set ℂ := (hypocycloidMap n '' {z | 1 < ‖z‖})ᶜ

theorem hypocycloidRegion_def (n : ℕ) :
    hypocycloidRegion n = (hypocycloidMap n '' {z | 1 < ‖z‖})ᶜ := (rfl)

/-- On the closed exterior of the unit disc, `Φ_n` moves each point by at most `1 / (n - 1)`. -/
theorem norm_hypocycloidMap_sub_self_le (hn : n ≠ 0) (hz : 1 ≤ ‖z‖) :
    ‖hypocycloidMap n z - z‖ ≤ 1 / (n - 1) := by
  have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  rw [hypocycloidMap_apply, add_sub_cancel_left, norm_div, norm_zpow, norm_natCast_sub_one hn]
  gcongr
  · exact sub_nonneg.mpr (mod_cast h1)
  · exact zpow_le_one_of_nonpos₀ hz (by omega)

/-- On the closed exterior of the unit disc, `‖Φ_n(z)‖ ≥ ‖z‖ - 1 / (n - 1)`. In particular `Φ_n`
tends to infinity at infinity. -/
theorem norm_sub_le_norm_hypocycloidMap (hn : n ≠ 0) (hz : 1 ≤ ‖z‖) :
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
  linarith [norm_sub_le_norm_hypocycloidMap hn hz.le]

private theorem exterior_eq : {z : ℂ | 1 < ‖z‖} = (closedBall 0 1)ᶜ := by ext; simp

private theorem exterior_subset_compl_zero : {z : ℂ | 1 ≤ ‖z‖} ⊆ {0}ᶜ := by
  rintro _ h rfl
  norm_num at h

/-- `Φ_n` maps closed subsets of `|z| ≥ 1` to closed sets: it is proper there. -/
theorem isClosed_image_hypocycloidMap (hn : n ≠ 0) {S : Set ℂ} (hS : IsClosed S)
    (hS1 : S ⊆ {z | 1 ≤ ‖z‖}) : IsClosed (hypocycloidMap n '' S) := by
  have hcont : Continuous (S.domRestrict (hypocycloidMap n)) :=
    ((continuousOn_hypocycloidMap n).mono
      (hS1.trans exterior_subset_compl_zero)).domRestrict
  have hprop : IsProperMap (S.domRestrict (hypocycloidMap n)) := by
    refine isProperMap_iff_tendsto_cocompact.mpr ⟨hcont, ?_⟩
    rw [← cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun z ↦ norm_sub_le_norm_hypocycloidMap hn (hS1 z.prop))
      (tendsto_atTop_add_const_right _ _
        (tendsto_norm_cocompact_atTop.comp hS.isClosedEmbedding_subtypeVal.tendsto_cocompact))
  simpa [range_domRestrict] using hprop.isClosed_range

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
      linarith [norm_sub_le_norm_hypocycloidMap (n := n) (by omega) hz.le,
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
  rintro w hw ⟨z, hz, rfl⟩
  exact (mem_ball_zero_iff.mp hw).not_gt (lt_norm_hypocycloidMap hn hz)

/-- For `n ≥ 3`, the point `0` is interior to the region. -/
theorem zero_mem_interior_hypocycloidRegion (hn : 3 ≤ n) :
    0 ∈ interior (hypocycloidRegion n) := by
  have : (3 : ℝ) ≤ n := mod_cast hn
  exact ball_subset_interior_hypocycloidRegion (by omega)
    (mem_ball_self (div_pos (by linarith) (by linarith)))

/-- For `n ≥ 3`, the interior of the region is the component of `0` in the complement of the
hypocycloid; this component is bounded. -/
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
  have hbdd (f : ℂ ≃ₜ ℂ) {s : Set ℂ} (hs : IsBounded s) : IsBounded (f '' s) :=
    (hs.isCompact_closure.image f.continuous).isBounded.subset (image_mono subset_closure)
  rw [hypocycloidRegion_eq_filledHull hn, he, e.image_filledHull fun s ↦ ⟨fun h ↦ ?_, hbdd e⟩]
  simpa [image_image] using hbdd e.symm h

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
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, normSq_apply] at this
    linarith
  have hinv : z⁻¹ = z.re - z.im * I := by
    rw [Complex.inv_eq_conj hz]
    apply Complex.ext <;> simp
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

private theorem abs_pow_three_rpow (x : ℝ) : |x ^ 3| ^ (2 / 3 : ℝ) = x ^ 2 := by
  rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x), ← sq_abs x,
    ← Real.rpow_natCast]
  norm_num

private theorem exists_pow_three_eq (x : ℝ) : ∃ a : ℝ, a ^ 3 = x := by
  have h {y : ℝ} (hy : 0 ≤ y) : (y ^ (3⁻¹ : ℝ)) ^ 3 = y := by
    exact_mod_cast Real.rpow_inv_natCast_pow hy three_ne_zero
  rcases le_total 0 x with hx | hx
  · exact ⟨_, h hx⟩
  · exact ⟨-(-x) ^ (3⁻¹ : ℝ), by rw [Odd.neg_pow (by decide), h (neg_nonneg.mpr hx), neg_neg]⟩

/-- **The equation of the astroid**: the hypocycloid with four cusps, scaled by `3/4`, is the curve
`|x|^(2/3) + |y|^(2/3) = 1`. -/
theorem image_hypocycloid_four_eq :
    (fun z ↦ 3 / 4 * z) '' hypocycloid 4 =
      {z | |z.re| ^ (2 / 3 : ℝ) + |z.im| ^ (2 / 3 : ℝ) = 1} := by
  have hnorm (z : ℂ) : ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, Complex.sq_norm, normSq_apply,
      sq, sq]
  ext z
  simp only [hypocycloid_def, image_image, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hu
    have h := hypocycloidMap_four_of_norm_eq_one hu
    rw [← mk_eq_add_mul_I] at h
    rw [h, abs_pow_three_rpow, abs_pow_three_rpow, (hnorm u).mp hu]
  · intro hz
    obtain ⟨a, ha⟩ := exists_pow_three_eq z.re
    obtain ⟨b, hb⟩ := exists_pow_three_eq z.im
    rw [← ha, ← hb, abs_pow_three_rpow, abs_pow_three_rpow] at hz
    have hu : ‖(⟨a, b⟩ : ℂ)‖ = 1 := (hnorm _).mpr hz
    refine ⟨⟨a, b⟩, mem_sphere_zero_iff_norm.mpr hu, ?_⟩
    rw [hypocycloidMap_four_of_norm_eq_one hu, ha, hb, re_add_im]

end TauCeti
