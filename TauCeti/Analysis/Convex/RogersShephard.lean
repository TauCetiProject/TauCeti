/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.MeasureTheory.Group.OrbitImage

/-!
# The Rogers–Shephard inequality

For a convex set `K` in a real normed space of finite dimension `n`, and any additive Haar measure
`μ`, the difference body `K - K` satisfies `μ (K - K) ≤ C(2n, n) * μ K`
(`Convex.addHaar_sub_le`). No boundedness, closedness or nonemptiness of `K` is needed.

The proof compares two computations of an integral of the overlaps `μ (K ∩ (K - x))`. If
`x = t • (a - b)` with `a, b ∈ K` and `t ∈ [0, 1]`, then `K ∩ (K - x)` contains the translate
`(1 - t) • K + t • b`, so it has measure at least `(1 - t)ⁿ μ K`. Integrating over `x`, the overlaps
add up to `(μ K)²`, while the lower bounds add up to
`μ (K - K) * μ K * ∫₀¹ n (1 - t)ⁿ⁻¹ tⁿ dt`, and this beta integral is `1 / C(2n, n)`.

This argument is run for the interior of `K`, which has the same measure as `K` and whose difference
body has the same measure as `K - K`. A convex set with empty interior lies in a proper affine
subspace, and then `K - K` is null.

## References

* C. A. Rogers, G. C. Shephard, *The difference body of a convex body*, Arch. Math. **8** (1957),
  220–233.
* A. Colesanti, *Functional inequalities related to the Rogers–Shephard inequality*,
  arXiv:math/0512098, for the statement.
-/

public section

open MeasureTheory Measure Module Set
open scoped ENNReal Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}

/-- If `x ∈ t • (K - K)` with `t ∈ [0, 1]`, the overlap of the convex set `K` with its translate by
`-x` contains a translate of `(1 - t) • K`. -/
private theorem Convex.ofReal_pow_mul_addHaar_le_addHaar_inter (hK : Convex ℝ K)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {x : E} (hx : x ∈ t • (K - K)) :
    ENNReal.ofReal ((1 - t) ^ finrank ℝ E) * μ K ≤ μ (K ∩ (x + ·) ⁻¹' K) := by
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := hx
  rw [← addHaar_smul_of_nonneg μ (sub_nonneg.2 ht₁), ← measure_vadd μ (t • b)]
  refine measure_mono ?_
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  refine ⟨hK hb hk ht₀ (sub_nonneg.2 ht₁) (add_sub_cancel _ _), ?_⟩
  have h := hK ha hk ht₀ (sub_nonneg.2 ht₁) (add_sub_cancel _ _)
  simp only [mem_preimage, vadd_eq_add]
  convert h using 1
  module

/-- `n ∫₀¹ (1 - t)ⁿ⁻¹ tⁿ dt = 1 / C(2n, n)`. -/
private theorem choose_mul_lintegral_pow_mul_one_sub_pow {n : ℕ} (hn : n ≠ 0) :
    ((2 * n).choose n : ℝ≥0∞) * ∫⁻ t in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (n * (1 - t) ^ (n - 1)) * ENNReal.ofReal (t ^ n) = 1 := by
  have hreal : ∫ t in (0 : ℝ)..1, n * (1 - t) ^ (n - 1) * t ^ n = ((2 * n).choose n : ℝ)⁻¹ := by
    have h := Complex.integral_pow_mul_one_sub_pow n (n - 1)
    have h' : ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ (n - 1) =
        (n.factorial * (n - 1).factorial : ℕ) / ((2 * n).factorial : ℕ) := by
      rw [show 2 * n = n + (n - 1) + 1 by omega]
      apply Complex.ofReal_injective
      rw [← intervalIntegral.integral_ofReal]
      push_cast
      exact h
    simp_rw [mul_assoc, mul_comm _ (_ ^ n)]
    rw [intervalIntegral.integral_const_mul, h', Nat.choose_eq_factorial_div_factorial (by omega),
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial (by omega)) (by positivity),
      show 2 * n - n = n by omega, inv_div, ← mul_div_assoc]
    rw [← Nat.mul_factorial_pred hn]
    push_cast
    ring
  have hset : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (n * (1 - t) ^ (n - 1)) *
      ENNReal.ofReal (t ^ n) = ENNReal.ofReal ((2 * n).choose n : ℝ)⁻¹ := by
    rw [← hreal, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous fun t : ℝ ↦
          n * (1 - t) ^ (n - 1) * t ^ n).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
          have := sub_nonneg.2 ht.2.le
          have := ht.1.le
          simp only [Pi.zero_apply]
          positivity)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have := sub_nonneg.2 ht.2.le
    exact (ENNReal.ofReal_mul (by positivity)).symm
  have hc : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
  rw [hset, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hc), ENNReal.ofReal_natCast]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hc.ne') (by simp)

/-- `n ∫_g^1 (1 - t)ⁿ⁻¹ dt = (1 - g)ⁿ`. -/
private theorem lintegral_Ioo_mul_one_sub_pow {n : ℕ} (hn : n ≠ 0) {g : ℝ} (hg : g ≤ 1) :
    ∫⁻ t in Ioo g 1, ENNReal.ofReal (n * (1 - t) ^ (n - 1)) = ENNReal.ofReal ((1 - g) ^ n) := by
  have hreal : ∫ t in g..1, n * (1 - t) ^ (n - 1) = (1 - g) ^ n := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (n - 1)) 1, integral_pow]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    simp [field]
  rw [← hreal, intervalIntegral.integral_of_le hg, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun t : ℝ ↦ n * (1 - t) ^ (n - 1)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        have := sub_nonneg.2 ht.2.le
        simp only [Pi.zero_apply]
        positivity)]

/-- The overlap of an open convex set with its translate by `-x`, bounded below by an integral over
the dilation factors `t ∈ (0, 1)` with `x ∈ t • (K - K)`. -/
private theorem Convex.setLIntegral_mul_addHaar_le_addHaar_inter (hK : Convex ℝ K)
    (hKo : IsOpen K) (hne : K.Nonempty) (hfin : μ K ≠ ∞) (hn : finrank ℝ E ≠ 0) (x : E) :
    (∫⁻ t in Ioo (0 : ℝ) 1 ∩ {t | t⁻¹ • x ∈ K - K},
      ENNReal.ofReal (finrank ℝ E * (1 - t) ^ (finrank ℝ E - 1))) * μ K ≤
        μ (K ∩ (x + ·) ⁻¹' K) := by
  have hDo : IsOpen (K - K) := hKo.sub_right
  have hD₀ : (0 : E) ∈ K - K := zero_mem_sub_iff.2 (not_disjoint_iff_nonempty_inter.2 (by simpa))
  set g := gauge (K - K) x
  have hsub : Ioo (0 : ℝ) 1 ∩ {t | t⁻¹ • x ∈ K - K} ⊆ Ioo g 1 := fun t ⟨ht, hxt⟩ ↦
    ⟨gauge_lt_of_mem_smul x t ht.1 hDo ((mem_smul_set_iff_inv_smul_mem₀ ht.1.ne' _ _).2 hxt), ht.2⟩
  refine (mul_le_mul_left (lintegral_mono_set hsub) _).trans ?_
  rcases le_or_gt 1 g with hg | hg
  · simp [Ioo_eq_empty_of_le hg]
  rw [lintegral_Ioo_mul_one_sub_pow hn hg.le]
  -- Let `t` decrease to `g` in the overlap bound for the dilation factors `t > g`.
  have hlim : Filter.Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((1 - t) ^ finrank ℝ E) * μ K) (𝓝[>] g)
      (𝓝 (ENNReal.ofReal ((1 - g) ^ finrank ℝ E) * μ K)) :=
    ((ENNReal.continuous_mul_const hfin).comp (ENNReal.continuous_ofReal.comp
      (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ finrank ℝ E))).continuousWithinAt
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hg] with t ht
  obtain ⟨b, hb₀, hbt, hxb⟩ :=
    exists_lt_of_gauge_lt (absorbent_nhds_zero (hDo.mem_nhds hD₀)) ht.1
  refine le_trans ?_ (hK.ofReal_pow_mul_addHaar_le_addHaar_inter μ hb₀.le (hbt.trans ht.2).le hxb)
  gcongr
  exact sub_nonneg.2 ht.2.le

/-- The Rogers–Shephard inequality for an open convex set, before dividing by `μ K`. -/
private theorem Convex.addHaar_sub_mul_le_of_isOpen (hK : Convex ℝ K) (hKo : IsOpen K)
    (hne : K.Nonempty) (hfin : μ K ≠ ∞) (hn : finrank ℝ E ≠ 0) :
    μ (K - K) * μ K ≤ (2 * finrank ℝ E).choose (finrank ℝ E) * μ K * μ K := by
  have := FiniteDimensional.proper_real E
  set n := finrank ℝ E
  set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (n * (1 - t) ^ (n - 1))
  have hw : Measurable w := by fun_prop
  let P : Set (E × ℝ) := {p | p.2⁻¹ • p.1 ∈ K - K}
  have hP : MeasurableSet P :=
    (measurable_snd.inv.smul measurable_fst) hKo.sub_right.measurableSet
  -- Integrate the pointwise bound over `x` and exchange the integrals.
  have hswap : ∫⁻ x, (∫⁻ t in Ioo (0 : ℝ) 1 ∩ {t | t⁻¹ • x ∈ K - K}, w t) ∂μ =
      (∫⁻ t in Ioo (0 : ℝ) 1, w t * ENNReal.ofReal (t ^ n)) * μ (K - K) := by
    have h₁ (x : E) : ∫⁻ t in Ioo (0 : ℝ) 1 ∩ {t | t⁻¹ • x ∈ K - K}, w t =
        ∫⁻ t in Ioo (0 : ℝ) 1, P.indicator (fun p ↦ w p.2) (x, t) := by
      have hPx : MeasurableSet {t : ℝ | t⁻¹ • x ∈ K - K} := measurable_prodMk_left hP
      rw [inter_comm, ← setLIntegral_indicator hPx]
      rfl
    simp_rw [h₁]
    rw [lintegral_lintegral_swap (f := fun x t ↦ P.indicator (fun p ↦ w p.2) (x, t))
        ((hw.comp measurable_snd).indicator hP).aemeasurable,
      ← lintegral_mul_const _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h₂ : (fun x ↦ P.indicator (fun p ↦ w p.2) (x, t)) =
        ((t⁻¹ • ·) ⁻¹' (K - K)).indicator fun _ ↦ w t := rfl
    simp only [h₂]
    rw [lintegral_indicator_const ((measurable_const_smul _) hKo.sub_right.measurableSet),
      preimage_smul_inv₀ ht.1.ne', addHaar_smul_of_nonneg μ ht.1.le, mul_assoc]
  have hoverlap : ∫⁻ x, μ (K ∩ (x + ·) ⁻¹' K) ∂μ = μ K * μ K := by
    simpa using lintegral_measure_image_inter_preimage_add_left μ μ id .id hKo hKo (injOn_id K)
  have hle := lintegral_mono (μ := μ)
    (hK.setLIntegral_mul_addHaar_le_addHaar_inter μ hKo hne hfin hn)
  rw [lintegral_mul_const' _ _ hfin, hswap, hoverlap] at hle
  calc μ (K - K) * μ K
      = (2 * n).choose n * ((∫⁻ t in Ioo (0 : ℝ) 1, w t * ENNReal.ofReal (t ^ n)) *
          μ (K - K) * μ K) := by
        rw [← mul_assoc, ← mul_assoc, choose_mul_lintegral_pow_mul_one_sub_pow hn, one_mul]
    _ ≤ (2 * n).choose n * (μ K * μ K) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

/-- **The Rogers–Shephard inequality.** The difference body `K - K` of a convex set `K` in a real
normed space of dimension `n` has measure at most `C(2n, n)` times that of `K`, for any additive
Haar measure. -/
theorem Convex.addHaar_sub_le (hK : Convex ℝ K) :
    μ (K - K) ≤ (2 * finrank ℝ E).choose (finrank ℝ E) * μ K := by
  have hc : ((2 * finrank ℝ E).choose (finrank ℝ E) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rcases eq_or_ne (μ K) ∞ with htop | hfin
  · simp [htop, ENNReal.mul_top hc]
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · have := finrank_zero_iff.1 hn
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    · simp [Subsingleton.eq_univ_of_nonempty hne, Subsingleton.eq_univ_of_nonempty, hn]
  rcases (interior K).eq_empty_or_nonempty with hint | hint
  · -- `K` spans a proper affine subspace, so `K - K` lies in the parallel proper linear subspace.
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    have hspan : vectorSpan ℝ K ≠ ⊤ := by
      rwa [Ne, ← AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E hne,
        ← Convex.interior_nonempty_iff_affineSpan_eq_top hK, not_nonempty_iff_eq_empty]
    exact (measure_mono_null (sub_subset_iff.2 fun a ha b hb ↦ vsub_mem_vectorSpan ℝ ha hb)
      (addHaar_submodule μ _ hspan)).le.trans zero_le
  · -- `K` and its interior have the same measure, and so do their difference bodies.
    set U := interior K
    have hU : Convex ℝ U := hK.interior
    have hμU : μ U = μ K := measure_interior_of_null_frontier (hK.addHaar_frontier μ)
    have hsub : K - K ⊆ closure (U - U) := by
      have hKU : K ⊆ closure U :=
        subset_closure.trans (hK.closure_interior_eq_closure_of_nonempty_interior hint).ge
      exact sub_subset_iff.2 fun a ha b hb ↦ map_mem_closure₂ continuous_sub (hKU ha) (hKU hb)
        fun a ha b hb ↦ sub_mem_sub ha hb
    refine (measure_mono hsub).trans ?_
    rw [measure_closure_of_null_frontier ((hU.sub hU).addHaar_frontier μ), ← hμU]
    have hpos : μ U ≠ 0 := (isOpen_interior.measure_pos μ hint).ne'
    exact (ENNReal.mul_le_mul_iff_left hpos (hμU ▸ hfin)).1
      (hU.addHaar_sub_mul_le_of_isOpen μ isOpen_interior hint (hμU ▸ hfin) hn)
