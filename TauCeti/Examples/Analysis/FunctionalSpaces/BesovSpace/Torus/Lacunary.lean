/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Lacunary
import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints

/-!
# Checks for the periodic little Besov spaces

Two lacunary series along a coordinate axis of the torus `𝕋ᵈ` calibrate the periodic little Besov
space `b^1_{p,∞}(𝕋ᵈ)`, the closure of the trigonometric polynomials in `B^1_{p,∞}(𝕋ᵈ)`. The
Littlewood–Paley partition is that of the bump function `dyadicBump` with `rIn = 1` and `rOut = 2`,
whose `j`-th piece is `1` at the frequency `2^j eᵢ` and `0` at the other dyadic frequencies, so the
`j`-th block of a lacunary series is its `j`-th monomial. Everything holds for every
`1 ≤ p ≤ ∞`, in particular for `p = 2`.

* **Unit weighted blocks.** For `u = ∑_{j ≥ 1} 2^{-j} e_{2^j eᵢ}` each weighted block
  `2^j ‖Δⱼ u‖_p`, `j ≥ 1`, equals `1` (`rpow_mul_norm_littlewoodPaleyBlockLp_unitSeries`). The
  partial sum through `N` has `B^1_{p,∞}` error exactly `1`
  (`norm_unitSeries_sub_partialSum_unitCoeff`), every element `v` of the little space, in
  particular every trigonometric polynomial, has `‖u - v‖ ≥ 1` (`one_le_norm_unitSeries_sub`),
  and `u` is not in the little space (`unitSeries_notMem_littleBesov`). The weighted blocks of `u`
  have infinite `ℓ^q` norm for `q < ∞`, so `u ∉ B^1_{p,q}(𝕋ᵈ)` (`not_memBesov_unitSeries`). So
  bounded weighted blocks do not suffice for the little space, and the trigonometric polynomials
  are not dense in `B^1_{p,∞}(𝕋ᵈ)`, even at `p = 2`.
* **Decaying weighted blocks.** For `w = ∑_{j ≥ 1} 2^{-2j} e_{2^j eᵢ}` the weighted blocks are
  `2^{-j}` (`rpow_mul_norm_littlewoodPaleyBlockLp_decaySeries`). The `B^1_{p,∞}` error after `N`
  terms is `2^{-N-1}` (`norm_decaySeries_sub_partialSum_decayCoeff`), which tends to `0`, and `w`
  lies in the little space (`decaySeries_mem_littleBesov`). For `1 ≤ q < ∞` the `B^1_{p,q}`
  error, the `ℓ^q` norm of the weighted tail, is `2^{-N-1} / (1 - 2^{-q})^{1/q}`
  (`norm_decaySeries_sub_partialSum_decayCoeff_of_ne_top`); at `q = 2` and `N = 0` it is `1 / √3`
  (`norm_decaySeries_sub_partialSum_decayCoeff_two_zero`).

## References

* H. Triebel, *Theory of Function Spaces*, Section 2.3.3 (the closure of the smooth functions in
  `B^s_{p,∞}`) and Chapter 9 (periodic spaces).
-/

public section

noncomputable section

open Filter MeasureTheory Topology TauCeti.UnitAddTorus
open scoped ENNReal NNReal

namespace TauCeti.LacunaryBesovExample

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Besov spaces are built on `Lᵖ` for the product of the Haar probability measures on
-- the circle factors, given by this instance; use it here so that the blocks below live on the
-- same spaces.
attribute [local instance 2000] instMeasureSpaceUnitAddCircle

/-! ### Lacunary series along a coordinate axis -/

variable (d) in
/-- The bump function with `rIn = 1` and `rOut = 2`. Its Littlewood–Paley piece `ψⱼ` is `1` at the
frequencies of norm `2^j` and `0` at those of norm `2^k`, `k ≠ j`. -/
def dyadicBump : ContDiffBump (0 : EuclideanSpace ℝ d) :=
  ⟨1, 2, one_pos, one_lt_two⟩

variable [DecidableEq d] (i : d)

/-- The dyadic frequency `2^j eᵢ` along the `i`-th coordinate axis. -/
def frequency (j : ℕ) : d → ℤ :=
  Pi.single i (2 ^ j)

/-- The frequency `2^j eᵢ` has norm `2^j`. -/
theorem norm_latticePoint_frequency (j : ℕ) : ‖latticePoint (frequency i j)‖ = 2 ^ j := by
  simp [frequency, PiLp.norm_single]

/-- The formal lacunary series `∑ⱼ aⱼ e_{2^j eᵢ}`. -/
def series (a : ℕ → ℂ) : (d → ℤ) → ℂ :=
  Function.extend (frequency i) a 0

omit [Fintype d] in
/-- The dyadic frequencies along an axis are distinct. -/
theorem injective_frequency : Function.Injective (frequency i) := fun j k h ↦
  Nat.pow_right_injective le_rfl (by exact_mod_cast Pi.single_injective i h)

omit [Fintype d] in
/-- The coefficient of `∑ⱼ aⱼ e_{2^j eᵢ}` at the frequency `2^j eᵢ` is `aⱼ`. -/
@[simp]
theorem series_frequency (a : ℕ → ℂ) (j : ℕ) : series i a (frequency i j) = a j :=
  (injective_frequency i).extend_apply _ _ _

omit [Fintype d] in
/-- A lacunary series is supported on the dyadic frequencies. -/
theorem support_series_subset (a : ℕ → ℂ) :
    Function.support (series i a) ⊆ Set.range (frequency i) :=
  Function.support_extend_zero_subset.trans (Set.image_subset_range _ _)

omit [Fintype d] in
/-- Lacunary series are subtracted coefficientwise. -/
theorem series_sub (a b : ℕ → ℂ) : series i (a - b) = series i a - series i b := by
  funext n
  by_cases hn : ∃ j, frequency i j = n
  · obtain ⟨j, rfl⟩ := hn
    simp
  · simp [series, Function.extend_apply' _ _ _ hn]

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The weighted blocks of a lacunary series are its weighted coefficients. -/
theorem rpow_mul_norm_littlewoodPaleyBlockLp_series (a : ℕ → ℂ) (j : ℕ) :
    2 ^ (s * j) * ‖littlewoodPaleyBlockLp (dyadicBump d) p j (series i a)‖ =
      2 ^ (s * j) * ‖a j‖ := by
  rw [norm_littlewoodPaleyBlockLp_eq_norm_apply le_rfl le_rfl (norm_latticePoint_frequency i)
    (support_series_subset i a), series_frequency]

/-- The truncation `(a₀, …, a_N, 0, 0, …)` of a coefficient sequence. -/
def truncate (N : ℕ) (a : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j ≤ N then a j else 0

/-- Removing the truncation through `N` leaves the tail beyond `N`. -/
theorem sub_truncate (N : ℕ) (a : ℕ → ℂ) :
    a - truncate N a = fun j ↦ if j ≤ N then 0 else a j := by
  funext j
  by_cases hj : j ≤ N <;> simp [truncate, hj]

variable (s p q) in
/-- The partial sum `∑_{j ≤ N} aⱼ e_{2^j eᵢ}`, a trigonometric polynomial, as an element of
`B^s_{p,q}(𝕋ᵈ)`. -/
def partialSum (N : ℕ) (a : ℕ → ℂ) : BesovSpace (dyadicBump d) s p q :=
  ⟨series i (truncate N a), memBesov_of_finite_support <| ((Set.finite_Iic N).subset fun j hj ↦ by
    by_contra hjN
    exact hj (by simp [truncate, Set.mem_Iic.not.1 hjN])).image (frequency i) |>.subset
      Function.support_extend_zero_subset⟩

/-- The coefficients of `u - ∑_{j ≤ N} aⱼ e_{2^j eᵢ}`, for `u = ∑ⱼ aⱼ e_{2^j eᵢ}`, are the tail of
`a` beyond `N`. -/
theorem coeff_sub_partialSum {a : ℕ → ℂ} {u : BesovSpace (dyadicBump d) s p q}
    (hu : u.coeff = series i a) (N : ℕ) :
    (u - partialSum i s p q N a).coeff = series i fun j ↦ if j ≤ N then 0 else a j := by
  rw [BesovSpace.coeff_sub, hu, partialSum, ← series_sub, sub_truncate]

/-- The `B^s_{p,∞}` error of a partial sum of a lacunary series is the supremum of the weighted
coefficients beyond `N`. -/
theorem norm_sub_partialSum_eq_ciSup {a : ℕ → ℂ} {u : BesovSpace (dyadicBump d) s p ∞}
    (hu : u.coeff = series i a) (N : ℕ) :
    ‖u - partialSum i s p ∞ N a‖ =
      ⨆ j : ℕ, 2 ^ (s * j) * ‖if j ≤ N then 0 else a j‖ := by
  have hcoeff := coeff_sub_partialSum i hu N
  rw [BesovSpace.norm_eq_ciSup_of_support_subset_range le_rfl le_rfl
    (norm_latticePoint_frequency i) (hcoeff ▸ support_series_subset i _), hcoeff]
  simp only [series_frequency]

/-- The `B^s_{p,q}` error, `q < ∞`, of a partial sum of a lacunary series is the `ℓ^q` norm of the
weighted coefficients beyond `N`. -/
theorem norm_sub_partialSum_eq_tsum_rpow [Fact (1 ≤ q)] (hq : q ≠ ∞) {a : ℕ → ℂ}
    {u : BesovSpace (dyadicBump d) s p q} (hu : u.coeff = series i a) (N : ℕ) :
    ‖u - partialSum i s p q N a‖ =
      (∑' j : ℕ, (2 ^ (s * j) * ‖if j ≤ N then 0 else a j‖) ^ q.toReal) ^ (1 / q.toReal) := by
  have hcoeff := coeff_sub_partialSum i hu N
  rw [BesovSpace.norm_eq_tsum_rpow_of_support_subset_range le_rfl le_rfl
    (norm_latticePoint_frequency i) hq (hcoeff ▸ support_series_subset i _), hcoeff]
  simp only [series_frequency]

/-! ### Unit weighted blocks -/

/-- The coefficients `0, 2^{-1}, 2^{-2}, …` of `∑_{j ≥ 1} 2^{-j} e_{2^j eᵢ}`. -/
def unitCoeff (j : ℕ) : ℂ :=
  if j = 0 then 0 else ((2 : ℂ) ^ j)⁻¹

/-- At `s = 1` the weighted coefficients of `unitCoeff` are `1`, except the first. -/
theorem rpow_mul_norm_unitCoeff (j : ℕ) :
    (2 : ℝ) ^ (1 * (j : ℝ)) * ‖unitCoeff j‖ = if j = 0 then 0 else 1 := by
  by_cases hj : j = 0
  · simp [unitCoeff, hj]
  · simp [unitCoeff, hj, Real.rpow_natCast]

variable (p) in
/-- The lacunary series `u = ∑_{j ≥ 1} 2^{-j} e_{2^j eᵢ}` as an element of `B^1_{p,∞}(𝕋ᵈ)`. -/
def unitSeries : BesovSpace (dyadicBump d) 1 p ∞ :=
  ⟨series i unitCoeff, (memBesov_extend_iff le_rfl le_rfl (norm_latticePoint_frequency i)).2 <|
    memℓp_infty ⟨1, by
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [Real.norm_of_nonneg (by positivity), rpow_mul_norm_unitCoeff]
      split_ifs <;> norm_num⟩⟩

/-- **Check.** Every weighted block `2^j ‖Δⱼ u‖_p`, `j ≥ 1`, of the unit series equals `1`. -/
theorem rpow_mul_norm_littlewoodPaleyBlockLp_unitSeries {j : ℕ} (hj : j ≠ 0) :
    2 ^ (1 * (j : ℝ)) * ‖littlewoodPaleyBlockLp (dyadicBump d) p j (unitSeries i p).coeff‖ = 1 := by
  rw [unitSeries, rpow_mul_norm_littlewoodPaleyBlockLp_series, rpow_mul_norm_unitCoeff]
  simp [hj]

/-- **Check.** The partial sum of the unit series through `N` has `B^1_{p,∞}` error exactly `1`. -/
theorem norm_unitSeries_sub_partialSum_unitCoeff (N : ℕ) :
    ‖unitSeries i p - partialSum i 1 p ∞ N unitCoeff‖ = 1 := by
  rw [norm_sub_partialSum_eq_ciSup i rfl]
  have h (j : ℕ) : (2 : ℝ) ^ (1 * (j : ℝ)) * ‖if j ≤ N then 0 else unitCoeff j‖ =
      if j ≤ N then 0 else 1 := by
    by_cases hj : j ≤ N
    · simp [hj]
    · simp only [hj, ↓reduceIte, rpow_mul_norm_unitCoeff, show j ≠ 0 by omega]
  simp only [h]
  refine le_antisymm (ciSup_le fun j ↦ by split_ifs <;> norm_num) ?_
  refine le_ciSup_of_le ⟨1, ?_⟩ (N + 1) (by simp)
  rintro _ ⟨j, rfl⟩
  dsimp only
  split_ifs <;> norm_num

/-- **Check.** Every element `v` of the little space `b^1_{p,∞}(𝕋ᵈ)`, in particular every
trigonometric polynomial, is at distance at least `1` from the unit series. -/
theorem one_le_norm_unitSeries_sub {v : BesovSpace (dyadicBump d) 1 p ∞}
    (hv : v ∈ BesovSpace.littleBesov (dyadicBump d) 1 p) : 1 ≤ ‖unitSeries i p - v‖ :=
  BesovSpace.le_norm_sub_of_frequently_le hv <| (eventually_ne_atTop 0).frequently.mono
    fun _ hj ↦ (rpow_mul_norm_littlewoodPaleyBlockLp_unitSeries i hj).ge

/-- **Check.** The unit series is not in the little space: bounded weighted blocks do not
suffice. -/
theorem unitSeries_notMem_littleBesov :
    unitSeries i p ∉ BesovSpace.littleBesov (dyadicBump d) 1 p :=
  fun h ↦ absurd (one_le_norm_unitSeries_sub i h) (by simp)

/-- **Check.** For `q < ∞` the weighted blocks of the unit series have infinite `ℓ^q` norm, so the
series is not in `B^1_{p,q}(𝕋ᵈ)`. -/
theorem not_memBesov_unitSeries (hq : q ≠ ∞) :
    ¬MemBesov (dyadicBump d) 1 p q (series i unitCoeff) := by
  intro h
  rw [series, memBesov_extend_iff le_rfl le_rfl (norm_latticePoint_frequency i)] at h
  -- Pass to the exponent `max q 1`, which is still finite and now positive.
  have hq' : (0 : ℝ) < (max q 1).toReal :=
    ENNReal.toReal_pos (by simp) (max_ne_top hq ENNReal.one_ne_top)
  have hsum := ((memℓp_gen_iff hq').1 (h.of_exponent_ge (le_max_left q 1))).tendsto_atTop_zero
  have hone (j : ℕ) (hj : j ≠ 0) :
      ‖(2 : ℝ) ^ (1 * (j : ℝ)) * ‖unitCoeff j‖‖ ^ (max q 1).toReal = 1 := by
    rw [Real.norm_of_nonneg (by positivity), rpow_mul_norm_unitCoeff]
    simp [hj]
  refine one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hsum)
  filter_upwards [eventually_ne_atTop 0] with j hj
  exact (hone j hj).symm

/-! ### Decaying weighted blocks -/

/-- The coefficients `0, 2^{-2}, 2^{-4}, …` of `∑_{j ≥ 1} 2^{-2j} e_{2^j eᵢ}`. -/
def decayCoeff (j : ℕ) : ℂ :=
  if j = 0 then 0 else ((2 : ℂ) ^ (2 * j))⁻¹

/-- At `s = 1` the weighted coefficients of `decayCoeff` are `2^{-j}`, except the first. -/
theorem rpow_mul_norm_decayCoeff (j : ℕ) :
    (2 : ℝ) ^ (1 * (j : ℝ)) * ‖decayCoeff j‖ = if j = 0 then 0 else ((2 : ℝ) ^ j)⁻¹ := by
  by_cases hj : j = 0
  · simp [decayCoeff, hj]
  · simp [decayCoeff, hj, Real.rpow_natCast, two_mul, pow_add]

/-- The weighted coefficients `2^{-j}` of `decayCoeff` are summable. -/
private theorem memℓp_one_rpow_mul_norm_decayCoeff :
    Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (1 * (j : ℝ)) * ‖decayCoeff j‖) 1 := by
  refine memℓp_gen (summable_geometric_two.of_nonneg_of_le (fun j ↦ by positivity) fun j ↦ ?_)
  rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg (by positivity),
    rpow_mul_norm_decayCoeff]
  split_ifs
  · positivity
  · rw [one_div, inv_pow]

variable (p q) in
/-- The lacunary series `w = ∑_{j ≥ 1} 2^{-2j} e_{2^j eᵢ}` as an element of `B^1_{p,q}(𝕋ᵈ)`, for
every `1 ≤ q ≤ ∞`: its weighted coefficients `2^{-j}` are summable. -/
def decaySeries [Fact (1 ≤ q)] : BesovSpace (dyadicBump d) 1 p q :=
  ⟨series i decayCoeff, (memBesov_extend_iff le_rfl le_rfl (norm_latticePoint_frequency i)).2 <|
    memℓp_one_rpow_mul_norm_decayCoeff.of_exponent_ge Fact.out⟩

/-- **Check.** The weighted blocks `2^j ‖Δⱼ w‖_p`, `j ≥ 1`, of the decaying series are `2^{-j}`. -/
theorem rpow_mul_norm_littlewoodPaleyBlockLp_decaySeries [Fact (1 ≤ q)] {j : ℕ} (hj : j ≠ 0) :
    2 ^ (1 * (j : ℝ)) * ‖littlewoodPaleyBlockLp (dyadicBump d) p j (decaySeries i p q).coeff‖ =
      ((2 : ℝ) ^ j)⁻¹ := by
  rw [decaySeries, rpow_mul_norm_littlewoodPaleyBlockLp_series, rpow_mul_norm_decayCoeff]
  simp [hj]

/-- The weighted coefficients of the tail of the decaying series beyond `N`. -/
private theorem rpow_mul_norm_tail_decayCoeff (N j : ℕ) :
    (2 : ℝ) ^ (1 * (j : ℝ)) * ‖if j ≤ N then 0 else decayCoeff j‖ =
      if j ≤ N then 0 else ((2 : ℝ) ^ j)⁻¹ := by
  by_cases hj : j ≤ N
  · simp [hj]
  · simp only [hj, ↓reduceIte, rpow_mul_norm_decayCoeff, show j ≠ 0 by omega]

/-- **Check.** The partial sum of the decaying series through `N` has `B^1_{p,∞}` error
`2^{-N-1}`. -/
theorem norm_decaySeries_sub_partialSum_decayCoeff (N : ℕ) :
    ‖decaySeries i p ∞ - partialSum i 1 p ∞ N decayCoeff‖ = ((2 : ℝ) ^ (N + 1))⁻¹ := by
  rw [norm_sub_partialSum_eq_ciSup i rfl]
  simp only [rpow_mul_norm_tail_decayCoeff]
  have hle (j : ℕ) : (if j ≤ N then 0 else ((2 : ℝ) ^ j)⁻¹) ≤ ((2 : ℝ) ^ (N + 1))⁻¹ := by
    split_ifs with hj
    · positivity
    · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  refine le_antisymm (ciSup_le hle) ?_
  refine le_ciSup_of_le ⟨((2 : ℝ) ^ (N + 1))⁻¹, ?_⟩ (N + 1) (by simp)
  rintro _ ⟨j, rfl⟩
  exact hle j

/-- **Check.** The decaying series lies in the little space: its weighted blocks `2^{-j}` tend
to `0`. -/
theorem decaySeries_mem_littleBesov :
    decaySeries i p ∞ ∈ BesovSpace.littleBesov (dyadicBump d) 1 p := by
  rw [BesovSpace.mem_littleBesov_iff_tendsto]
  refine (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with j hj
  rw [rpow_mul_norm_littlewoodPaleyBlockLp_decaySeries i hj, Function.comp_apply]

/-- The `r`-th power of `2^{-j}` is `(2^{-r})^j`. -/
private theorem inv_two_pow_rpow (r : ℝ) (j : ℕ) :
    ((2 : ℝ) ^ j)⁻¹ ^ r = ((2 : ℝ) ^ (-r)) ^ j := by
  rw [Real.inv_rpow (by positivity), Real.rpow_neg zero_le_two, inv_pow,
    Real.rpow_pow_comm zero_le_two]

/-- **Check.** For `1 ≤ q < ∞`, the partial sum of the decaying series through `N` has
`B^1_{p,q}` error `2^{-N-1} / (1 - 2^{-q})^{1/q}`, the `ℓ^q` norm of the weighted tail. -/
theorem norm_decaySeries_sub_partialSum_decayCoeff_of_ne_top [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (N : ℕ) :
    ‖decaySeries i p q - partialSum i 1 p q N decayCoeff‖ =
      ((2 : ℝ) ^ (N + 1))⁻¹ / (1 - 2 ^ (-q.toReal)) ^ (1 / q.toReal) := by
  rw [norm_sub_partialSum_eq_tsum_rpow i hq rfl]
  set r := q.toReal
  have hr : 0 < r := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  have hx1 : (2 : ℝ) ^ (-r) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hr)
  -- The `r`-th powers of the weighted tail are `0` up to `N` and `(2^{-r})^j` beyond.
  have hterm (j : ℕ) : (if j ≤ N then 0 else ((2 : ℝ) ^ j)⁻¹) ^ r =
      if j ≤ N then 0 else ((2 : ℝ) ^ (-r)) ^ j := by
    split_ifs
    · exact Real.zero_rpow hr.ne'
    · exact inv_two_pow_rpow r j
  have hsum : HasSum (fun j : ℕ ↦ if j ≤ N then 0 else ((2 : ℝ) ^ (-r)) ^ j)
      (((2 : ℝ) ^ (-r)) ^ (N + 1) * (1 - 2 ^ (-r))⁻¹) := by
    rw [← hasSum_nat_add_iff' (N + 1),
      Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_range_succ_iff.1 hj], sub_zero]
    convert (hasSum_geometric_of_lt_one (by positivity) hx1).mul_left (((2 : ℝ) ^ (-r)) ^ (N + 1))
      using 1
    funext n
    simp [show ¬n + (N + 1) ≤ N by omega, pow_add, mul_comm]
  simp only [rpow_mul_norm_tail_decayCoeff, hterm, hsum.tsum_eq]
  rw [Real.mul_rpow (by positivity) (inv_nonneg.2 (sub_nonneg.2 hx1.le)),
    Real.inv_rpow (sub_nonneg.2 hx1.le), ← div_eq_mul_inv]
  congr 1
  rw [← inv_two_pow_rpow, ← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne',
    Real.rpow_one]

/-- **Check.** At `q = 2` and `N = 0` the `B^1_{p,2}` error of the first partial sum of the
decaying series is `2^{-1} / (1 - 2^{-2})^{1/2} = 1 / √3`. -/
theorem norm_decaySeries_sub_partialSum_decayCoeff_two_zero :
    ‖decaySeries i p 2 - partialSum i 1 p 2 0 decayCoeff‖ = (√3)⁻¹ := by
  rw [norm_decaySeries_sub_partialSum_decayCoeff_of_ne_top i ENNReal.ofNat_ne_top 0,
    ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_neg zero_le_two]
  rw [show (1 : ℝ) - ((2 : ℝ) ^ (2 : ℝ))⁻¹ = 3 / 2 ^ 2 by norm_num,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq zero_le_two]
  field_simp
  norm_num

end TauCeti.LacunaryBesovExample
