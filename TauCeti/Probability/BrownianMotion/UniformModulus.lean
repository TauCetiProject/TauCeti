/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
import TauCeti.MeasureTheory.Constructions.Pi.MissedSet
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.BrownianMotion.NormalizedIncrements
import TauCeti.Probability.BrownianMotion.Reflection
import TauCeti.Probability.Distributions.Gaussian.MillsRatio

/-!
# Lévy's exact uniform modulus of continuity of Brownian motion

For a standard real Brownian motion `B`, almost surely, for all `a < b`,
`sup {|B s - B t| | s, t ∈ [a, b], |s - t| ≤ h} / √(2 h log (1 / h)) → 1` as `h ↓ 0`.
One null set serves all intervals `[a, b]` simultaneously. The scale is positive for
`0 < h < 1`, so its totalized values elsewhere do not affect the limit.

## Main results

* `ProbabilityTheory.IsBrownianReal.ae_eventually_forall_abs_sub_le_mul_sqrt_mul_log`: almost
  surely, for all `c > 1` and `T`, for all small `h > 0`, any two times `s, t ≤ T` at distance at
  most `h` satisfy `|B s - B t| ≤ c √(2 h log (1 / h))`.
* `ProbabilityTheory.IsPreBrownianReal.ae_eventually_exists_mul_sqrt_mul_log_le_abs_sub`: almost
  surely, for all `c < 1` and `a < b`, for all small `h > 0`, some two times `s, t ∈ [a, b]` at
  distance at most `h` satisfy `c √(2 h log (1 / h)) ≤ |B s - B t|`.
* `ProbabilityTheory.IsBrownianReal.ae_tendsto_iSup_abs_sub_div_sqrt_mul_log`: Lévy's theorem.

## Proof

Both bounds are proved along the scales `θ ^ n` with `θ < 1` close to `1`; between two scales the
normalization changes by a factor of at most about `1 / √θ`.

* Upper bound. For a small `ε > 0` consider the grid with mesh `ε θ ^ n`. By the reflection
  principle and the Gaussian tail bound, the increments from a grid point over a time of at most
  `L θ ^ n` reach `r √(2 θ ^ n log (1 / θ ^ n))` with probability at most `2 (θ ^ n) ^ (r² / L)`.
  There are of order `θ ^ (-n)` grid points, so for `r² > L` the first Borel–Cantelli lemma
  applies. If `s ≤ t ≤ s + θ ^ n` and `u` is the grid point below `s`, then `s - u ≤ ε θ ^ n` and
  `t - u ≤ (1 + ε) θ ^ n`, and the two increments from `u` are controlled with `r = √(2 ε)` and
  `r = 1 + ε`.
* Lower bound. The increments of `B` over the consecutive intervals of length `θ ^ n` in `[a, b]`
  are independent, and there are of order `θ ^ (-n)` of them. For `0 < c < 1` and large `n` the
  lower bound for the Gaussian tail shows that each of them exceeds `c √(2 θ ^ n log (1 / θ ^ n))`
  with probability at least `(θ ^ n) ^ c / √(2π)`. Hence the probability that none does is summable.

## References

* P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 1.14 and
  Remark 1.18.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Theorem 2.9.25.
-/

public section

open Filter MeasureTheory Real Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-! ### Geometric scales -/

/-- The logarithmic factor at the scale `θ ^ n`. -/
private theorem log_one_div_pow (θ : ℝ≥0) (n : ℕ) :
    log (1 / ((θ ^ n : ℝ≥0) : ℝ)) = n * log (1 / θ) := by
  rw [NNReal.coe_pow, ← one_div_pow, log_pow]

/-- The logarithmic factor of a scale in `(0, 1)` is positive. -/
private theorem log_one_div_pos {θ : ℝ≥0} (h0 : 0 < θ) (h1 : θ < 1) : 0 < log (1 / (θ : ℝ)) :=
  log_pos (one_lt_one_div (NNReal.coe_pos.2 h0) (by exact_mod_cast h1))

/-- The exponential of the logarithmic factor at `θ ^ n` is `θ ^ (-n)`. -/
private theorem exp_nat_mul_log {θ : ℝ≥0} (h0 : 0 < θ) (n : ℕ) :
    exp (n * log (1 / (θ : ℝ))) = ((θ : ℝ) ^ n)⁻¹ := by
  rw [exp_natCast_mul, exp_log (by positivity), one_div, inv_pow]

/-- Every `h ∈ (0, θ ^ N]` lies in some `(θ ^ (n + 1), θ ^ n]` with `n ≥ N`, and `log (1 / h)` lies
between the logarithmic factors of these two scales. -/
private theorem exists_pow_scale {θ h : ℝ≥0} (hθ0 : 0 < θ) (hθ1 : θ < 1) (h0 : 0 < h) {N : ℕ}
    (hN : h ≤ θ ^ N) : ∃ n ≥ N, θ ^ (n + 1) < h ∧ h ≤ θ ^ n ∧
      n * log (1 / θ) ≤ log (1 / h) ∧ log (1 / h) ≤ (n + 1 : ℕ) * log (1 / θ) := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one h0
    (hN.trans (pow_le_one₀ zero_le hθ1.le)) hθ0 hθ1
  have h0' : (0 : ℝ) < h := NNReal.coe_pos.2 h0
  refine ⟨n, ?_, h1, h2, ?_, ?_⟩
  · by_contra! hlt
    exact (h1.trans_le (hN.trans (pow_le_pow_of_le_one zero_le hθ1.le hlt))).false
  · rw [← log_one_div_pow]
    exact log_le_log (by positivity) (one_div_le_one_div_of_le h0' (by exact_mod_cast h2))
  · rw [← log_one_div_pow]
    exact log_le_log (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h1.le))

/-- Two times `s ≤ t ≤ s + d`, seen from the last multiple of `m` below `s`. -/
private theorem exists_nat_mul_add {m s t d : ℝ≥0} (hm : 0 < m) (hst : s ≤ t) (hd : t ≤ s + d) :
    ∃ k : ℕ, ∃ x ≤ m, ∃ y ≤ m + d, s = k * m + x ∧ t = k * m + y := by
  set k : ℕ := ⌊s / m⌋₊
  have hks : k * m ≤ s := (le_div_iff₀ hm).1 (Nat.floor_le zero_le)
  have hsk : s ≤ k * m + m :=
    ((div_lt_iff₀ hm).1 (Nat.lt_floor_add_one (s / m))).le.trans_eq (by ring)
  obtain ⟨x, hx⟩ := exists_add_of_le hks
  obtain ⟨y, hy⟩ := exists_add_of_le (hks.trans hst)
  refine ⟨k, x, ?_, y, ?_, hx, hy⟩
  · rw [hx] at hsk
    exact le_of_add_le_add_left hsk
  · refine le_of_add_le_add_left (a := k * m) ?_
    rw [← hy, ← add_assoc]
    exact hd.trans (by gcongr)

/-- A strict inequality `c < c'` leaves room for a factor `√θ` with `θ < 1`. -/
private theorem exists_lt_mul_sqrt {c c' : ℝ} (h : c < c') :
    ∃ θ : ℝ≥0, 0 < θ ∧ θ < 1 ∧ c < c' * √θ := by
  have hcont : Tendsto (fun θ : ℝ≥0 ↦ c' * √(θ : ℝ)) (𝓝[<] 1) (𝓝 c') := by
    have : Continuous fun θ : ℝ≥0 ↦ c' * √(θ : ℝ) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
  obtain ⟨θ, hθ, hc⟩ :=
    (Eventually.and (Ioo_mem_nhdsLT one_pos) (hcont.eventually_const_lt h)).exists
  exact ⟨θ, hθ.1, hθ.2, hc⟩

/-! ### The upper bound -/

/-- At level `n`, the probability that from some point `k η θ ^ n ≤ K` of the grid with mesh
`η θ ^ n` the path moves by at least `r √(2 θ ^ n log (1 / θ ^ n))` within time `L θ ^ n` is at most
a multiple of `(θ ^ n) ^ (r² / L - 1)`. -/
private theorem IsBrownianReal.measure_exists_grid_le (hB : IsBrownianReal B P)
    {θ η L : ℝ≥0} {r : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η) (hr : 0 ≤ r)
    (K : ℝ≥0) (n : ℕ) :
    P {ω | ∃ k : ℕ, k * (η * θ ^ n) ≤ K ∧ ∃ x ≤ L * θ ^ n,
      r * √(2 * θ ^ n * (n * log (1 / θ))) ≤ |B (k * (η * θ ^ n) + x) ω - B (k * (η * θ ^ n)) ω|} ≤
      ENNReal.ofReal (2 * (K / η + 1) * exp (-((r ^ 2 / L - 1) * log (1 / θ))) ^ n) := by
  have hl := log_one_div_pos hθ0 hθ1
  have hθn : (0 : ℝ) < (θ : ℝ) ^ n := by positivity
  have ha : 0 ≤ r * √(2 * θ ^ n * (n * log (1 / θ))) := by positivity
  set N : ℕ := ⌊K / (η * θ ^ n)⌋₊
  have hsub : {ω | ∃ k : ℕ, k * (η * θ ^ n) ≤ K ∧ ∃ x ≤ L * θ ^ n,
      r * √(2 * θ ^ n * (n * log (1 / θ))) ≤
        |B (k * (η * θ ^ n) + x) ω - B (k * (η * θ ^ n)) ω|} ⊆
      ⋃ k ∈ Finset.range (N + 1), {ω | ∃ x ≤ L * θ ^ n, r * √(2 * θ ^ n * (n * log (1 / θ))) ≤
        |B (k * (η * θ ^ n) + x) ω - B (k * (η * θ ^ n)) ω|} := by
    rintro ω ⟨k, hk, h⟩
    refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range_succ_iff.2 ?_)) h
    exact Nat.le_floor ((le_div_iff₀ (by positivity)).2 hk)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun (k : ℕ) _ ↦
    (hB.shift (k * (η * θ ^ n))).measure_exists_le_abs_ge_le_ofReal_exp (L * θ ^ n) ha).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : -(r * √(2 * θ ^ n * (n * log (1 / θ)))) ^ 2 / (2 * ((L * θ ^ n : ℝ≥0) : ℝ)) =
      n * -((r ^ 2 / L - 1) * log (1 / θ)) - n * log (1 / θ) := by
    rcases eq_or_ne L 0 with rfl | hL
    · simp
    rw [mul_pow, sq_sqrt (by positivity)]
    push_cast
    field_simp
    ring
  have hN : ((N + 1 : ℕ) : ℝ) ≤ (K / η + 1) * ((θ : ℝ) ^ n)⁻¹ := by
    have h1 : (N : ℝ) ≤ K / (η * θ ^ n) := by
      exact_mod_cast Nat.floor_le (zero_le (a := K / (η * θ ^ n)))
    have h2 : 1 ≤ ((θ : ℝ) ^ n)⁻¹ :=
      (one_le_inv₀ hθn).2 (pow_le_one₀ θ.coe_nonneg (by exact_mod_cast hθ1.le))
    calc ((N + 1 : ℕ) : ℝ) ≤ K / (η * θ ^ n) + ((θ : ℝ) ^ n)⁻¹ := by push_cast; gcongr
      _ = (K / η + 1) * ((θ : ℝ) ^ n)⁻¹ := by field_simp
  rw [hexp, exp_sub, exp_nat_mul_log hθ0, exp_natCast_mul]
  calc ((N + 1 : ℕ) : ℝ) * (2 * (exp (-((r ^ 2 / L - 1) * log (1 / θ))) ^ n / ((θ : ℝ) ^ n)⁻¹))
      ≤ ((K / η + 1) * ((θ : ℝ) ^ n)⁻¹) *
        (2 * (exp (-((r ^ 2 / L - 1) * log (1 / θ))) ^ n / ((θ : ℝ) ^ n)⁻¹)) := by gcongr
    _ = _ := by field_simp

/-- For `L < r²`, almost surely at all large levels `n` the path moves by less than
`r √(2 θ ^ n log (1 / θ ^ n))` within time `L θ ^ n` from every grid point `k η θ ^ n ≤ K`. -/
private theorem IsBrownianReal.ae_eventually_grid (hB : IsBrownianReal B P)
    {θ η L : ℝ≥0} {r : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hη : 0 < η) (hL : 0 < L) (hr : 0 < r)
    (hLr : L < r ^ 2) (K : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k * (η * θ ^ n) ≤ K → ∀ x ≤ L * θ ^ n,
      |B (k * (η * θ ^ n) + x) ω - B (k * (η * θ ^ n)) ω| <
        r * √(2 * θ ^ n * (n * log (1 / θ))) := by
  have hl := log_one_div_pos hθ0 hθ1
  have hp : 0 < (r ^ 2 / L - 1) * log (1 / θ) :=
    mul_pos (sub_pos.2 ((one_lt_div (by positivity)).2 hLr)) hl
  have hsum : Summable fun n : ℕ ↦
      2 * ((K : ℝ) / η + 1) * exp (-((r ^ 2 / L - 1) * log (1 / θ))) ^ n :=
    (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (neg_lt_zero.2 hp))).mul_left _
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measure_le
    hsum.tsum_ofReal_lt_top (.of_forall (hB.measure_exists_grid_le hθ0 hθ1 hη hr.le K))]
    with ω hω
  filter_upwards [hω] with n hn k hk x hx
  by_contra! h
  exact hn ⟨k, hk, x, hx, h⟩

/-- The upper bound for one constant `c > 1` and one horizon `K`. -/
private theorem IsBrownianReal.ae_eventually_abs_sub_le_of_lt (hB : IsBrownianReal B P)
    {c : ℝ} (hc : 1 < c) (K : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, ∀ s ≤ K, ∀ t, s ≤ t → t ≤ s + h →
      |B t ω - B s ω| ≤ c * √(2 * h * log (1 / h)) := by
  obtain ⟨ε, hε, hεc⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ (1 + ε + √(2 * ε) : ℝ) < c := by
    have hcont : Tendsto (fun ε : ℝ≥0 ↦ (1 + ε + √(2 * ε) : ℝ)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun ε : ℝ≥0 ↦ (1 + ε + √(2 * ε) : ℝ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (Eventually.and (self_mem_nhdsWithin : Ioi (0 : ℝ≥0) ∈ 𝓝[>] 0)
      (hcont.eventually_lt_const hc)).exists
  obtain ⟨θ, hθ0, hθ1, hθc⟩ := exists_lt_mul_sqrt hεc
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hl := log_one_div_pos hθ0 hθ1
  filter_upwards [hB.ae_eventually_grid (η := ε) (L := 1 + ε) (r := 1 + ε) hθ0 hθ1 hε
      (by positivity) (by positivity) (by push_cast; nlinarith) K,
    hB.ae_eventually_grid (η := ε) (L := ε) (r := √(2 * ε)) hθ0 hθ1 hε hε (by positivity)
      (by rw [sq_sqrt (by positivity)]; linarith) K] with ω h1 h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  filter_upwards [Ioc_mem_nhdsGT (pow_pos hθ0 N)] with h hh s hs t hst hth
  obtain ⟨n, hNn, hnh, hhn, hlog, -⟩ := exists_pow_scale hθ0 hθ1 hh.1 hh.2
  obtain ⟨k, x, hx, y, hy, rfl, rfl⟩ :=
    exists_nat_mul_add (by positivity : 0 < ε * θ ^ n) hst hth
  have hks : k * (ε * θ ^ n) ≤ K := le_self_add.trans hs
  have hy' : y ≤ (1 + ε) * θ ^ n :=
    hy.trans ((by gcongr : ε * θ ^ n + h ≤ ε * θ ^ n + θ ^ n).trans_eq (by ring))
  have ht := (hN n hNn).1 k hks y hy'
  have hs' := (hN n hNn).2 k hks x hx
  have hscale : √θ * √(2 * θ ^ n * (n * log (1 / θ))) ≤ √(2 * h * log (1 / h)) := by
    rw [← sqrt_mul θ.coe_nonneg]
    refine sqrt_le_sqrt ?_
    have hnh' : (θ : ℝ) ^ (n + 1) ≤ h := by exact_mod_cast hnh.le
    calc (θ : ℝ) * (2 * θ ^ n * (n * log (1 / θ))) = 2 * θ ^ (n + 1) * (n * log (1 / θ)) := by ring
      _ ≤ 2 * h * log (1 / h) := by gcongr
  calc _ ≤ |B (k * (ε * θ ^ n) + y) ω - B (k * (ε * θ ^ n)) ω| +
        |B (k * (ε * θ ^ n) + x) ω - B (k * (ε * θ ^ n)) ω| := by
        rw [abs_sub_comm (B (k * (ε * θ ^ n) + x) ω)]; exact abs_sub_le _ _ _
    _ ≤ (1 + ε + √(2 * ε)) * √(2 * θ ^ n * (n * log (1 / θ))) := by linarith
    _ ≤ c * √θ * √(2 * θ ^ n * (n * log (1 / θ))) := by gcongr
    _ ≤ c * √(2 * h * log (1 / h)) := by rw [mul_assoc]; gcongr

/-! ### The lower bound -/

/-- The increments over `N` consecutive intervals of length `δ` are independent, so all of them are
at most `r √δ` with probability at most `exp (-(N (1 - Φ(r))))`. -/
private theorem IsPreBrownianReal.measure_forall_sub_le (hB : IsPreBrownianReal B P) {δ : ℝ≥0}
    (hδ : 0 < δ) (N : ℕ) (r : ℝ) :
    P {ω | ∀ k < N, B ((k + 1 : ℕ) * δ) ω - B (k * δ) ω ≤ r * √δ} ≤
      ENNReal.ofReal (exp (-(N * (1 - cdf (gaussianReal 0 1) r)))) := by
  let t : Fin (N + 1) → ℝ≥0 := fun i ↦ (i : ℕ) * δ
  have ht : StrictMono t := fun i j hij ↦
    mul_lt_mul_of_pos_right (Nat.cast_lt.2 (Fin.lt_def.1 hij)) hδ
  have hset : {ω | ∀ k < N, B ((k + 1 : ℕ) * δ) ω - B (k * δ) ω ≤ r * √δ} =
      TauCeti.normalizedBrownianIncrements B t ⁻¹' (univ.pi fun _ ↦ Iic r) := by
    ext ω
    have hd (i : Fin N) : (t i.succ : ℝ) - t i.castSucc = δ := by simp [t]; ring
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Iic,
      TauCeti.normalizedBrownianIncrements_apply, hd, Fin.forall_iff]
    refine forall₂_congr fun k hk ↦ ?_
    rw [div_le_iff₀ (sqrt_pos.2 (NNReal.coe_pos.2 hδ))]
    simp [t]
  have hlaw := hB.hasLaw_normalizedBrownianIncrements ht
  have htail : ENNReal.ofReal (1 - cdf (gaussianReal 0 1) r) ≤ gaussianReal 0 1 (Ioi r) := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, ofReal_measureReal]
  rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (.univ_pi fun _ ↦ measurableSet_Iic), hlaw.map_eq]
  simpa only [compl_Ioi, Fintype.card_fin] using
    measure_pi_univ_pi_compl_le_exp_neg (ι := Fin N) measurableSet_Ioi.nullMeasurableSet htail

/-- For `0 < c < 1`, the bound of `measure_forall_sub_le` for `⌊T / θ ^ n⌋` increments and the level
`c √(2 log (1 / θ ^ n))` is eventually bounded by a geometric sequence. -/
private theorem exp_neg_floor_mul_one_sub_cdf_le {c T : ℝ} {θ : ℝ≥0} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hT : 0 < T) (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᶠ n : ℕ in atTop,
      exp (-(⌊T / θ ^ n⌋₊ * (1 - cdf (gaussianReal 0 1) (c * √(2 * (n * log (1 / θ))))))) ≤
      exp (-(T / 2 / √(2 * π) * ((1 - c) * log (1 / θ)))) ^ n := by
  have hl := log_one_div_pos hθ0 hθ1
  have hr : Tendsto (fun n : ℕ ↦ c * √(2 * (n * log (1 / θ)))) atTop atTop :=
    (tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop.atTop_mul_const hl).const_mul_atTop
      two_pos)).const_mul_atTop hc0
  have hpow : Tendsto (fun n : ℕ ↦ (θ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one θ.coe_nonneg (by exact_mod_cast hθ1)
  filter_upwards [hr.eventually_ge_atTop (2 * c / (1 - c)),
    hpow.eventually_le_const (half_pos hT)] with n h1 h3
  have hθn : (0 : ℝ) < (θ : ℝ) ^ n := by positivity
  set r := c * √(2 * (n * log (1 / θ)))
  have hp : exp (-(n * (c * log (1 / θ)))) / √(2 * π) ≤ 1 - cdf (gaussianReal 0 1) r := by
    refine le_of_eq_of_le ?_ (TauCeti.Probability.exp_div_sqrt_two_mul_pi_le_one_sub_cdf hc0 hc1 h1)
    rw [show -r ^ 2 / (2 * c) = -(n * (c * log (1 / θ))) by
      simp only [r]
      rw [mul_pow, sq_sqrt (by positivity)]
      field_simp]
  have hN : T / 2 * exp (n * log (1 / θ)) ≤ ⌊T / θ ^ n⌋₊ := by
    have h4 : 1 ≤ T / 2 * ((θ : ℝ) ^ n)⁻¹ := by
      rwa [← div_eq_mul_inv, one_le_div hθn]
    have h5 : T * ((θ : ℝ) ^ n)⁻¹ ≤ ⌊T / (θ : ℝ) ^ n⌋₊ + 1 := by
      rw [← div_eq_mul_inv]
      exact (Nat.lt_floor_add_one _).le
    rw [exp_nat_mul_log hθ0]
    linarith
  have hmain : n * (T / 2 / √(2 * π) * ((1 - c) * log (1 / θ))) ≤
      ⌊T / θ ^ n⌋₊ * (1 - cdf (gaussianReal 0 1) r) := by
    calc n * (T / 2 / √(2 * π) * ((1 - c) * log (1 / θ)))
        = T / 2 / √(2 * π) * (n * ((1 - c) * log (1 / θ))) := by ring
      _ ≤ T / 2 / √(2 * π) * exp (n * ((1 - c) * log (1 / θ))) := by
        gcongr
        linarith [add_one_le_exp (n * ((1 - c) * log (1 / (θ : ℝ))))]
      _ = T / 2 * exp (n * log (1 / θ)) * (exp (-(n * (c * log (1 / θ)))) / √(2 * π)) := by
        rw [show n * ((1 - c) * log (1 / (θ : ℝ))) =
          n * log (1 / θ) + -(n * (c * log (1 / θ))) by ring, exp_add]
        ring
      _ ≤ _ := by gcongr
  rw [← exp_natCast_mul, exp_le_exp, mul_neg]
  exact neg_le_neg hmain

/-- For `0 < c < 1`, almost surely at all large levels `n` some increment over an interval
`[k θ ^ n, (k + 1) θ ^ n] ⊆ [0, T]` exceeds `c √(2 θ ^ n log (1 / θ ^ n))`. -/
private theorem IsPreBrownianReal.ae_eventually_exists_lt_sub (hB : IsPreBrownianReal B P)
    {θ T : ℝ≥0} {c : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hT : 0 < T) (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, (k + 1 : ℕ) * θ ^ n ≤ T ∧
      c * √(2 * θ ^ n * (n * log (1 / θ))) < B ((k + 1 : ℕ) * θ ^ n) ω - B (k * θ ^ n) ω := by
  have hl := log_one_div_pos hθ0 hθ1
  have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT
  have hsum : Summable fun n : ℕ ↦
      exp (-((T : ℝ) / 2 / √(2 * π) * ((1 - c) * log (1 / θ)))) ^ n :=
    summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.2 (neg_lt_zero.2 (by have := sub_pos.2 hc1; positivity)))
  filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measure_le
    hsum.tsum_ofReal_lt_top ((exp_neg_floor_mul_one_sub_cdf_le hθ0 hθ1 hT' hc0 hc1).mono fun n hn ↦
      (hB.measure_forall_sub_le (pow_pos hθ0 n) ⌊(T : ℝ) / θ ^ n⌋₊
        (c * √(2 * (n * log (1 / θ))))).trans (ENNReal.ofReal_le_ofReal hn))] with ω hω
  filter_upwards [hω] with n h
  simp only [not_forall, not_le] at h
  obtain ⟨k, hk, hlt⟩ := h
  refine ⟨k, ?_, lt_of_eq_of_lt ?_ hlt⟩
  · have h1 : ((k + 1 : ℕ) : ℝ) ≤ T / θ ^ n := (Nat.le_floor_iff (by positivity)).1 hk
    exact_mod_cast (le_div_iff₀ (by positivity)).1 h1
  · rw [NNReal.coe_pow, mul_assoc c, ← sqrt_mul (by positivity)]
    ring_nf

/-- The lower bound for one constant `c < 1` and one interval `[a, b]`. -/
private theorem IsPreBrownianReal.ae_eventually_exists_le_abs_sub_of_lt
    (hB : IsPreBrownianReal B P)
    {c : ℝ} (hc : c < 1) {a b : ℝ≥0} (hab : a < b) :
    ∀ᵐ ω ∂P, ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, dist s t ≤ h ∧
      c * √(2 * h * log (1 / h)) ≤ |B s ω - B t ω| := by
  obtain ⟨c', hc', hc'1⟩ := exists_between (max_lt hc one_pos)
  obtain ⟨hcc', hc'0⟩ := max_lt_iff.1 hc'
  obtain ⟨θ, hθ0, hθ1, hθc⟩ := exists_lt_mul_sqrt hcc'
  filter_upwards [(hB.shift a).ae_eventually_exists_lt_sub hθ0 hθ1
    (tsub_pos_of_lt hab) hc'0 hc'1] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  filter_upwards [Ioc_mem_nhdsGT (pow_pos hθ0 N)] with h hh
  obtain ⟨n, hNn, hnh, hhn, -, hlog⟩ := exists_pow_scale hθ0 hθ1 hh.1 hh.2
  obtain ⟨k, hk, hlt⟩ := hN (n + 1) (by omega)
  have hkb : a + (k + 1 : ℕ) * θ ^ (n + 1) ≤ b := by
    rw [add_comm]; exact (le_tsub_iff_right hab.le).1 hk
  have hkk : (k : ℝ≥0) * θ ^ (n + 1) ≤ (k + 1 : ℕ) * θ ^ (n + 1) := by gcongr; omega
  refine ⟨a + (k + 1 : ℕ) * θ ^ (n + 1), ⟨le_self_add, hkb⟩, a + k * θ ^ (n + 1),
    ⟨le_self_add, (add_le_add_right hkk a).trans hkb⟩, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ (NNReal.coe_le_coe.2 hnh.le)
    rw [NNReal.dist_eq]
    push_cast
    rw [show (a : ℝ) + (k + 1) * θ ^ (n + 1) - (a + k * θ ^ (n + 1)) = θ ^ (n + 1) by ring,
      abs_of_nonneg (by positivity)]
  have hscale : √θ * √(2 * h * log (1 / h)) ≤
      √(2 * θ ^ (n + 1) * ((n + 1 : ℕ) * log (1 / θ))) := by
    have hhn' : (h : ℝ) ≤ θ ^ n := by exact_mod_cast hhn
    have hl : 0 ≤ log (1 / (h : ℝ)) := log_nonneg (one_le_one_div (NNReal.coe_pos.2 hh.1)
      (hhn'.trans (pow_le_one₀ θ.coe_nonneg (by exact_mod_cast hθ1.le))))
    rw [← sqrt_mul θ.coe_nonneg]
    refine sqrt_le_sqrt ?_
    calc (θ : ℝ) * (2 * h * log (1 / h)) ≤ θ * (2 * θ ^ n * ((n + 1 : ℕ) * log (1 / θ))) := by
          gcongr
      _ = _ := by ring
  calc c * √(2 * h * log (1 / h)) ≤ c' * √θ * √(2 * h * log (1 / h)) := by gcongr
    _ ≤ c' * √(2 * θ ^ (n + 1) * ((n + 1 : ℕ) * log (1 / θ))) := by rw [mul_assoc]; gcongr
    _ ≤ _ := hlt.le.trans (by rw [sub_sub_sub_cancel_right]; exact le_abs_self _)

/-! ### Lévy's theorem -/

/-- **Lévy's modulus of continuity, lower bound.** Almost surely, for every `c < 1` and every
interval `[a, b]` with `a < b`, for all small `h > 0` some increment over times at distance at most
`h` in `[a, b]` is at least `c √(2 h log (1 / h))`. The paths need not be continuous. -/
theorem IsPreBrownianReal.ae_eventually_exists_mul_sqrt_mul_log_le_abs_sub
    (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ c < 1, ∀ a b : ℝ≥0, a < b → ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, ∃ s ∈ Icc a b, ∃ t ∈ Icc a b,
      dist s t ≤ h ∧ c * √(2 * h * log (1 / h)) ≤ |B s ω - B t ω| := by
  let u := TopologicalSpace.denseSeq ℝ≥0
  have hall : ∀ᵐ ω ∂P, ∀ k i j : ℕ, u i < u j → ∀ᶠ h : ℝ≥0 in 𝓝[>] 0,
      ∃ s ∈ Icc (u i) (u j), ∃ t ∈ Icc (u i) (u j), dist s t ≤ h ∧
        (1 - 1 / ((k : ℝ) + 1)) * √(2 * h * log (1 / h)) ≤ |B s ω - B t ω| := by
    simp only [ae_all_iff]
    exact fun k i j hij ↦
      hB.ae_eventually_exists_le_abs_sub_of_lt (sub_lt_self 1 (by positivity)) hij
  filter_upwards [hall] with ω hω c hc a b hab
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
  have hd := TopologicalSpace.denseRange_denseSeq ℝ≥0
  obtain ⟨_, ⟨i, rfl⟩, hai, hib⟩ := hd.exists_between hab
  obtain ⟨_, ⟨j, rfl⟩, hij, hjb⟩ := hd.exists_between hib
  have hsub : Icc (u i) (u j) ⊆ Icc a b := Icc_subset_Icc hai.le hjb.le
  filter_upwards [hω k i j hij] with h ⟨s, hs, t, ht, hst, hle⟩
  exact ⟨s, hsub hs, t, hsub ht, hst, le_trans (by gcongr; linarith) hle⟩

namespace IsBrownianReal

/-- **Lévy's modulus of continuity, upper bound.** Almost surely, for every `c > 1` and every
horizon `T`, for all small `h > 0` the increments over times at distance at most `h` in `[0, T]`
are at most `c √(2 h log (1 / h))`. -/
theorem ae_eventually_forall_abs_sub_le_mul_sqrt_mul_log (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ c > 1, ∀ T : ℝ≥0, ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, ∀ s ≤ T, ∀ t ≤ T, dist s t ≤ h →
      |B s ω - B t ω| ≤ c * √(2 * h * log (1 / h)) := by
  have hall : ∀ᵐ ω ∂P, ∀ c > (1 : ℝ), ∀ K : ℕ, ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, ∀ s ≤ (K : ℝ≥0), ∀ t,
      s ≤ t → t ≤ s + h → |B t ω - B s ω| ≤ c * √(2 * h * log (1 / h)) :=
    TauCeti.ae_forall_gt_of_frequently_nhdsGT
      (fun ω _ _ hle hω K ↦ (hω K).mono fun _ hh s hs t hst hth ↦
        (hh s hs t hst hth).trans (by gcongr))
      (eventually_mem_nhdsWithin.mono fun _ hc ↦
        ae_all_iff.2 fun K : ℕ ↦ hB.ae_eventually_abs_sub_le_of_lt hc K).frequently
  filter_upwards [hall] with ω hω c hc T
  obtain ⟨K, hK⟩ := exists_nat_ge T
  filter_upwards [hω c hc K] with h hh
  have key {s t : ℝ≥0} (ht : t ≤ T) (hst : s ≤ t) (hd : dist s t ≤ h) :
      |B t ω - B s ω| ≤ c * √(2 * h * log (1 / h)) := by
    refine hh s ((hst.trans ht).trans hK) t hst ?_
    rw [dist_comm, NNReal.dist_eq] at hd
    rw [← NNReal.coe_le_coe, NNReal.coe_add]
    linarith [le_abs_self ((t : ℝ) - s)]
  intro s hs t ht hd
  rcases le_total s t with hst | hst
  · rw [abs_sub_comm]
    exact key ht hst hd
  · exact key hs hst (by rwa [dist_comm])

/-- **Lévy's exact uniform modulus of continuity.** Almost surely, for all `a < b`, the largest
increment of a Brownian motion over times at distance at most `h` in `[a, b]`, divided by
`√(2 h log (1 / h))`, tends to `1` as `h ↓ 0`. The null set does not depend on the interval; `a = 0`
is the statement on `[0, b]`. For `a = b` the supremum is `0`. -/
theorem ae_tendsto_iSup_abs_sub_div_sqrt_mul_log (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ≥0, a < b → Tendsto (fun h : ℝ≥0 ↦
      (⨆ p : {p : ℝ≥0 × ℝ≥0 // p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ dist p.1 p.2 ≤ h},
        |B p.val.1 ω - B p.val.2 ω|) / √(2 * h * log (1 / h))) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [hB.ae_eventually_forall_abs_sub_le_mul_sqrt_mul_log,
    hB.ae_eventually_exists_mul_sqrt_mul_log_le_abs_sub]
    with ω hU hL a b hab
  have hpos : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, 0 < √(2 * h * log (1 / h)) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
    have := log_one_div_pos hh.1 hh.2
    have : (0 : ℝ) < h := NNReal.coe_pos.2 hh.1
    positivity
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨c', hcc', hc'⟩ := exists_between hc
    filter_upwards [hpos, hL c' hc' a b hab, hU 2 one_lt_two b]
      with h h0 ⟨s, hs, t, ht, hst, hle⟩ hb
    refine hcc'.trans_le ((le_div_iff₀ h0).2 (hle.trans ?_))
    exact le_ciSup (f := fun p : {p : ℝ≥0 × ℝ≥0 // p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧
      dist p.1 p.2 ≤ h} ↦ |B p.val.1 ω - B p.val.2 ω|)
      ⟨_, forall_mem_range.2 fun p ↦ hb _ p.property.1.2 _ p.property.2.1.2 p.property.2.2⟩
      ⟨(s, t), hs, ht, hst⟩
  · obtain ⟨c', hc', hcc'⟩ := exists_between hc
    filter_upwards [hpos, hU c' hc' b] with h h0 hb
    have : Nonempty {p : ℝ≥0 × ℝ≥0 // p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ dist p.1 p.2 ≤ h} :=
      ⟨(a, a), left_mem_Icc.2 hab.le, left_mem_Icc.2 hab.le, by simp⟩
    exact ((div_le_iff₀ h0).2 (ciSup_le fun p ↦
      hb _ p.property.1.2 _ p.property.2.1.2 p.property.2.2)).trans_lt hcc'

end IsBrownianReal

end ProbabilityTheory
