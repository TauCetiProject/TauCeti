/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Hayman's saddle-point quantities

For a function `G` on the complex plane, Hayman's saddle-point quantities on the positive axis are
`a(r) = r G′(r)/G(r)` (`TauCeti.haymanA`, the real part of that quotient) and `b(r) = r a′(r)`
(`TauCeti.haymanB`); `TauCeti.leftNhdsRadius ρ` is the filter of real `r → ρ⁻` for a radius
`ρ ∈ [0, ∞]`, equal to `atTop` for `ρ = ∞` (`TauCeti.leftNhdsRadius_top`).

When `G z = ∑ aₙ zⁿ` on the disc of radius `ρ` with real `aₙ`, `G` is real on `[0, ρ)`, with
`r G′(r) = ∑ n aₙ rⁿ` (`TauCeti.ofReal_mul_deriv_eq_tsum`); for `aₙ ≥ 0`, `a(r)` is the mean of
the Boltzmann law `n ↦ aₙ rⁿ / G(r)` (`TauCeti.haymanA_eq_tsum_div`). If two coefficients are
nonzero, `a` is strictly increasing on `(0, ρ)` (`TauCeti.haymanA_strictMonoOn`): for `r < s`, the
difference `(∑ n aₙ sⁿ)(∑ aₘ rᵐ) - (∑ n aₙ rⁿ)(∑ aₘ sᵐ)` is a double series whose symmetrization
`½ ∑ aₙ aₘ (n - m)(sⁿ rᵐ - rⁿ sᵐ)` has nonnegative terms, positive at the two nonzero
coefficients (`TauCeti.tsum_mul_tsum_lt`). Every coefficient satisfies the saddle-point bound
`aₙ ≤ G(r)/rⁿ` for `0 < r < ρ` (`TauCeti.le_div_pow_of_hasSum`).

## Main definitions

* `TauCeti.leftNhdsRadius`: the filter of `r → ρ⁻`.
* `TauCeti.haymanA`: Hayman's `a(r) = Re (r G′(r)/G(r))`.
* `TauCeti.haymanB`: Hayman's `b(r) = r a′(r)`.

## Main results

* `TauCeti.haymanA_eq_tsum_div`: `a(r) = (∑ n aₙ rⁿ)/G(r)` for a power series with nonnegative
  coefficients.
* `TauCeti.haymanA_strictMonoOn`: `a` is strictly increasing on `(0, ρ)`.
* `TauCeti.le_div_pow_of_hasSum`: the saddle-point bound `aₙ ≤ G(r)/rⁿ`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Chapter VIII: (47)–(48), p. 564; Note VIII.4, p. 550; Corollary VIII.1, p. 549.
* R. Wong, *Asymptotic Approximations of Integrals*, Academic Press, 1989, Chapter II, § 7.
-/

public section

noncomputable section

open Filter Topology Metric
open scoped ENNReal NNReal

namespace TauCeti

/-- The filter of real `r` tending to `ρ` from below, for `ρ ∈ (0, ∞]`; it is `atTop` when
`ρ = ∞` (`TauCeti.leftNhdsRadius_top`). -/
def leftNhdsRadius (ρ : ℝ≥0∞) : Filter ℝ :=
  comap ENNReal.ofReal (𝓝[<] ρ)

/-- Hayman's `a(r) = r G′(r)/G(r)` on the positive axis (its real part). -/
def haymanA (G : ℂ → ℂ) (r : ℝ) : ℝ :=
  ((r : ℂ) * deriv G r / G r).re

/-- Hayman's `b(r) = r a′(r)`. -/
def haymanB (G : ℂ → ℂ) (r : ℝ) : ℝ :=
  r * deriv (haymanA G) r

/-- Defining equation of `TauCeti.leftNhdsRadius`. -/
theorem leftNhdsRadius_def (ρ : ℝ≥0∞) :
    leftNhdsRadius ρ = comap ENNReal.ofReal (𝓝[<] ρ) := (rfl)

/-- Defining equation of `TauCeti.haymanA`. -/
theorem haymanA_def (G : ℂ → ℂ) (r : ℝ) : haymanA G r = ((r : ℂ) * deriv G r / G r).re := (rfl)

/-- Defining equation of `TauCeti.haymanB`. -/
theorem haymanB_def (G : ℂ → ℂ) (r : ℝ) : haymanB G r = r * deriv (haymanA G) r := (rfl)

/-- For `ρ = ∞`, `r → ρ⁻` is `r → ∞`. -/
theorem leftNhdsRadius_top : leftNhdsRadius ⊤ = atTop := by
  refine le_antisymm (fun t ht ↦ ?_) (tendsto_iff_comap.1 (tendsto_nhdsWithin_iff.2
    ⟨ENNReal.tendsto_ofReal_atTop, .of_forall fun _ ↦ ENNReal.ofReal_lt_top⟩))
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 ht
  refine ⟨Set.Ioi (ENNReal.ofReal (max c 0)), mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds ENNReal.ofReal_lt_top), fun x hx ↦ hc x ?_⟩
  have hx' : max c 0 < x := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right _ _)).1 hx
  exact (le_max_left _ _).trans hx'.le

/-- A real `r ≥ 0` lies in the disc of radius `ρ` iff `ENNReal.ofReal r < ρ`. -/
theorem ofReal_mem_eball_zero_iff {r : ℝ} (hr : 0 ≤ r) {ρ : ℝ≥0∞} :
    (r : ℂ) ∈ eball (0 : ℂ) ρ ↔ ENNReal.ofReal r < ρ := by
  rw [mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr]

variable {a : ℕ → ℝ} {ρ : ℝ≥0∞} {G : ℂ → ℂ}

/-- If `G z = ∑ aₙ zⁿ` on the disc of radius `ρ` with real `aₙ`, then at real `r ∈ [0, ρ)` the
value `G r` is real and the real series `∑ aₙ rⁿ` sums to it. -/
theorem hasSum_mul_pow_of_hasSum_ofReal
    (hG : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) {r : ℝ} (hr : 0 ≤ r)
    (hrρ : ENNReal.ofReal r < ρ) : HasSum (fun n ↦ a n * r ^ n) (G r).re ∧ G r = (G r).re := by
  have h := hG r ((ofReal_mem_eball_zero_iff hr).2 hrρ)
  have h' : HasSum (fun n ↦ ((a n * r ^ n : ℝ) : ℂ)) (G r) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using h
  obtain ⟨s, hs⟩ := (Complex.summable_ofReal.1 h'.summable)
  have hG' : G r = s := h'.unique (Complex.hasSum_ofReal.2 hs)
  rw [hG', Complex.ofReal_re]
  exact ⟨hs, rfl⟩

/-- If `G z = ∑ aₙ zⁿ` on the disc of radius `ρ` with real `aₙ`, then `∑ nᵏ |aₙ| sⁿ` converges
for every `s ∈ [0, ρ)` and every `k`. -/
theorem summable_pow_mul_abs_mul_pow
    (hG : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) (k : ℕ) {s : ℝ}
    (hs : 0 ≤ s) (hsρ : ENNReal.ofReal s < ρ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * |a n| * s ^ n := by
  obtain ⟨t, ht, hst, htρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hsρ
  have hst' : s < t := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).1 hst
  have htpos : 0 < t := hs.trans_lt hst'
  have hsum := (hasSum_mul_pow_of_hasSum_ofReal hG ht htρ).1.summable
  obtain ⟨C, hC⟩ := hsum.abs.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  have hq : ‖s / t‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hs htpos.le), div_lt_one htpos]; exact hst'
  refine ((summable_pow_mul_geometric_of_norm_lt_one k hq).mul_right C).of_nonneg_of_le
    (fun n ↦ by positivity) fun n ↦ ?_
  have hn : |a n| * t ^ n ≤ C := by
    have : |a n * t ^ n| ≤ C := hC ⟨n, rfl⟩
    rwa [abs_mul, abs_of_nonneg (pow_nonneg ht n)] at this
  calc (n : ℝ) ^ k * |a n| * s ^ n = (n : ℝ) ^ k * (s / t) ^ n * (|a n| * t ^ n) := by
        rw [div_pow]; field_simp
    _ ≤ (n : ℝ) ^ k * (s / t) ^ n * C := by gcongr

/-- Termwise differentiation on the positive axis: if `G z = ∑ aₙ zⁿ` on the disc of radius `ρ`
with real `aₙ`, then `r G′(r) = ∑ n aₙ rⁿ` for `r ∈ [0, ρ)`. -/
theorem ofReal_mul_deriv_eq_tsum
    (hG : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) {r : ℝ} (hr : 0 ≤ r)
    (hrρ : ENNReal.ofReal r < ρ) :
    (r : ℂ) * deriv G r = ((∑' n : ℕ, (n : ℝ) * a n * r ^ n : ℝ) : ℂ) := by
  obtain ⟨t, -, hrt, htρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hrρ
  have hrt' : r < t := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).1 hrt
  have htpos : 0 < t := hr.trans_lt hrt'
  have hball : ball (0 : ℂ) t ⊆ eball 0 ρ := fun z hz ↦ by
    rw [mem_ball, dist_zero_right] at hz
    rw [mem_eball, edist_dist, dist_zero_right]
    exact ((ENNReal.ofReal_lt_ofReal_iff htpos).2 hz).trans htρ
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) t := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr]; exact hrt'
  have hu : Summable fun n : ℕ ↦ |a n| * n * t ^ (n - 1) := by
    refine ((summable_pow_mul_abs_mul_pow hG 1 htpos.le htρ).div_const t).congr fun n ↦ ?_
    rcases n with _ | n
    · simp
    · rw [pow_one, Nat.add_sub_cancel, pow_succ]; field_simp
  have hder := hasDerivAt_tsum_of_isPreconnected (g := fun n (z : ℂ) ↦ (a n : ℂ) * z ^ n)
    (g' := fun n (z : ℂ) ↦ (a n : ℂ) * (n * z ^ (n - 1))) hu isOpen_ball
    (convex_ball 0 t).isPreconnected
    (fun n z _ ↦ ((hasDerivAt_id z).pow n).const_mul _ |>.congr_deriv (by simp))
    (fun n z hz ↦ by
      rw [mem_ball, dist_zero_right] at hz
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
        norm_pow, mul_assoc]
      gcongr) hr_mem (hG r (hball hr_mem)).summable hr_mem
  have hGeq : G =ᶠ[𝓝 (r : ℂ)] fun z ↦ ∑' n, (a n : ℂ) * z ^ n :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hr_mem) fun z hz ↦ (hG z (hball hz)).tsum_eq.symm
  rw [(hder.congr_of_eventuallyEq hGeq).deriv, ← tsum_mul_left, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rcases n with _ | n
  · simp
  · push_cast
    rw [pow_succ]
    ring

/-- For a power series with real coefficients, `a(r) = (∑ n aₙ rⁿ)/G(r)` on `[0, ρ)`; for
`aₙ ≥ 0` this is the mean of the Boltzmann law `n ↦ aₙ rⁿ/G(r)`. -/
theorem haymanA_eq_tsum_div
    (hG : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) {r : ℝ} (hr : 0 ≤ r)
    (hrρ : ENNReal.ofReal r < ρ) :
    haymanA G r = (∑' n : ℕ, (n : ℝ) * a n * r ^ n) / (G r).re := by
  rw [haymanA, ofReal_mul_deriv_eq_tsum hG hr hrρ, (hasSum_mul_pow_of_hasSum_ofReal hG hr hrρ).2,
    ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re]

/-- For `0 ≤ r ≤ s`, `(m - n)(sᵐ rⁿ - rᵐ sⁿ) ≥ 0`. -/
theorem sub_mul_sub_pow_nonneg {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (m n : ℕ) :
    0 ≤ ((m : ℝ) - n) * (s ^ m * r ^ n - r ^ m * s ^ n) := by
  rcases le_total m n with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have : r ^ k ≤ s ^ k := pow_le_pow_left₀ hr hrs k
    have h1 : s ^ m * r ^ (m + k) - r ^ m * s ^ (m + k) = -(r ^ m * s ^ m * (s ^ k - r ^ k)) := by
      ring
    rw [h1]
    push_cast
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hr m) (pow_nonneg (hr.trans hrs) m))
      (sub_nonneg.2 this), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have : r ^ k ≤ s ^ k := pow_le_pow_left₀ hr hrs k
    have h1 : s ^ (n + k) * r ^ n - r ^ (n + k) * s ^ n = r ^ n * s ^ n * (s ^ k - r ^ k) := by
      ring
    rw [h1]
    push_cast
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hr n) (pow_nonneg (hr.trans hrs) n))
      (sub_nonneg.2 this), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- For `0 < r < s` and `m ≠ n`, `(m - n)(sᵐ rⁿ - rᵐ sⁿ) > 0`. -/
theorem sub_mul_sub_pow_pos {r s : ℝ} (hr : 0 < r) (hrs : r < s) {m n : ℕ} (hmn : m ≠ n) :
    0 < ((m : ℝ) - n) * (s ^ m * r ^ n - r ^ m * s ^ n) := by
  rcases lt_or_gt_of_ne hmn with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have : r ^ (k + 1) < s ^ (k + 1) := pow_lt_pow_left₀ hrs hr.le (Nat.succ_ne_zero k)
    have h1 : s ^ m * r ^ (m + k + 1) - r ^ m * s ^ (m + k + 1) =
        -(r ^ m * s ^ m * (s ^ (k + 1) - r ^ (k + 1))) := by ring
    rw [h1]
    push_cast
    nlinarith [mul_pos (mul_pos (pow_pos hr m) (pow_pos (hr.trans hrs) m)) (sub_pos.2 this)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have : r ^ (k + 1) < s ^ (k + 1) := pow_lt_pow_left₀ hrs hr.le (Nat.succ_ne_zero k)
    have h1 : s ^ (n + k + 1) * r ^ n - r ^ (n + k + 1) * s ^ n =
        r ^ n * s ^ n * (s ^ (k + 1) - r ^ (k + 1)) := by ring
    rw [h1]
    push_cast
    nlinarith [mul_pos (mul_pos (pow_pos hr n) (pow_pos (hr.trans hrs) n)) (sub_pos.2 this)]

/-- **The Boltzmann mean increases.** For `aₙ ≥ 0` with two nonzero coefficients and
`0 < r < s` such that `∑ aₙ sⁿ` and `∑ n aₙ sⁿ` converge,
`(∑ n aₙ rⁿ)(∑ aₙ sⁿ) < (∑ n aₙ sⁿ)(∑ aₙ rⁿ)`. -/
theorem tsum_mul_tsum_lt (ha : ∀ n, 0 ≤ a n) {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (h0 : Summable fun n : ℕ ↦ a n * s ^ n) (h1 : Summable fun n : ℕ ↦ (n : ℝ) * a n * s ^ n)
    {m₀ n₀ : ℕ} (hmn : m₀ ≠ n₀) (hm : a m₀ ≠ 0) (hn : a n₀ ≠ 0) :
    (∑' n : ℕ, (n : ℝ) * a n * r ^ n) * ∑' n : ℕ, a n * s ^ n <
      (∑' n : ℕ, (n : ℝ) * a n * s ^ n) * ∑' n : ℕ, a n * r ^ n := by
  have hle (n : ℕ) : r ^ n ≤ s ^ n := pow_le_pow_left₀ hr.le hrs.le n
  have h0r : Summable fun n : ℕ ↦ a n * r ^ n :=
    h0.of_nonneg_of_le (fun n ↦ by have := ha n; positivity) fun n ↦
      mul_le_mul_of_nonneg_left (hle n) (ha n)
  have h1r : Summable fun n : ℕ ↦ (n : ℝ) * a n * r ^ n :=
    h1.of_nonneg_of_le (fun n ↦ by have := ha n; positivity) fun n ↦
      mul_le_mul_of_nonneg_left (hle n) (by have := ha n; positivity)
  have hn' {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ n, 0 ≤ f n) : Summable fun n ↦ ‖f n‖ :=
    hf.congr fun n ↦ (Real.norm_of_nonneg (hf0 n)).symm
  have hs : 0 < s := hr.trans hrs
  have p0 : ∀ n : ℕ, 0 ≤ a n * r ^ n := fun n ↦ by have := ha n; positivity
  have p0' : ∀ n : ℕ, 0 ≤ a n * s ^ n := fun n ↦ by have := ha n; positivity
  have p1 : ∀ n : ℕ, 0 ≤ (n : ℝ) * a n * r ^ n := fun n ↦ by have := ha n; positivity
  have p1' : ∀ n : ℕ, 0 ≤ (n : ℝ) * a n * s ^ n := fun n ↦ by have := ha n; positivity
  rw [tsum_mul_tsum_of_summable_norm (hn' h1r p1) (hn' h0 p0'),
    tsum_mul_tsum_of_summable_norm (hn' h1 p1') (hn' h0r p0)]
  have sA := summable_mul_of_summable_norm (hn' h1r p1) (hn' h0 p0')
  have sB := summable_mul_of_summable_norm (hn' h1 p1') (hn' h0r p0)
  rw [← sub_pos, ← sB.tsum_sub sA]
  set F : ℕ × ℕ → ℝ := fun z ↦ (z.1 : ℝ) * a z.1 * s ^ z.1 * (a z.2 * r ^ z.2) -
    (z.1 : ℝ) * a z.1 * r ^ z.1 * (a z.2 * s ^ z.2)
  have hF : Summable F := sB.sub sA
  have hswap : ∑' z : ℕ × ℕ, F z = ∑' z : ℕ × ℕ, F z.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq F).symm
  have hFF (z : ℕ × ℕ) : F z + F z.swap =
      a z.1 * a z.2 * (((z.1 : ℝ) - z.2) * (s ^ z.1 * r ^ z.2 - r ^ z.1 * s ^ z.2)) := by
    simp only [F, Prod.fst_swap, Prod.snd_swap]; ring
  have hterm (z : ℕ × ℕ) : 0 ≤ F z + F z.swap := by
    rw [hFF]
    exact mul_nonneg (mul_nonneg (ha _) (ha _)) (sub_mul_sub_pow_nonneg hr.le hrs.le _ _)
  have hpos : 0 < F (m₀, n₀) + F (m₀, n₀).swap := by
    rw [hFF]
    exact mul_pos (mul_pos ((ha _).lt_of_ne' hm) ((ha _).lt_of_ne' hn))
      (sub_mul_sub_pow_pos hr hrs hmn)
  have hFs : Summable fun z : ℕ × ℕ ↦ F z.swap := (Equiv.prodComm ℕ ℕ).summable_iff.2 hF
  have h2 : 0 < ∑' z : ℕ × ℕ, (F z + F z.swap) := (hF.add hFs).tsum_pos hterm (m₀, n₀) hpos
  rw [hF.tsum_add hFs, ← hswap] at h2
  linarith

/-- **The saddle-point equation has its root increasing**: for coefficients `aₙ ≥ 0`, not all
supported at one index, `a(r)` is strictly increasing on `(0, ρ)`
(Flajolet–Sedgewick, Note VIII.4). -/
theorem haymanA_strictMonoOn {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hmono : ∃ m n, m ≠ n ∧ a m ≠ 0 ∧ a n ≠ 0) {ρ : ℝ≥0∞} {G : ℂ → ℂ}
    (hG : ∀ z ∈ Metric.eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) :
    StrictMonoOn (haymanA G) {r | 0 < r ∧ ENNReal.ofReal r < ρ} := by
  obtain ⟨m₀, n₀, hmn, hm, hn⟩ := hmono
  intro r hr s hs hrs
  have hS (x : ℝ) (hx : x ∈ {r | 0 < r ∧ ENNReal.ofReal r < ρ}) :
      HasSum (fun n ↦ a n * x ^ n) (G x).re ∧ 0 < (G x).re := by
    have h := (hasSum_mul_pow_of_hasSum_ofReal hG hx.1.le hx.2).1
    refine ⟨h, h.tsum_eq ▸ h.summable.tsum_pos (fun n ↦ by have := ha n; have := hx.1; positivity)
      m₀ (mul_pos ((ha m₀).lt_of_ne' hm) (pow_pos hx.1 m₀))⟩
  obtain ⟨hSr, hr0⟩ := hS r hr
  obtain ⟨hSs, hs0⟩ := hS s hs
  rw [haymanA_eq_tsum_div hG hr.1.le hr.2, haymanA_eq_tsum_div hG hs.1.le hs.2,
    div_lt_div_iff₀ hr0 hs0, ← hSr.tsum_eq, ← hSs.tsum_eq]
  exact tsum_mul_tsum_lt ha hr.1 hrs hSs.summable
    (by simpa only [pow_one, abs_of_nonneg (ha _)] using
      summable_pow_mul_abs_mul_pow hG 1 hs.1.le hs.2) hmn hm hn

/-- **The saddle-point bound.** If `G z = ∑ aₙ zⁿ` on the disc of radius `ρ` with `aₙ ≥ 0`, then
`aₙ ≤ G(r)/rⁿ` for every `0 < r < ρ` (Flajolet–Sedgewick, Corollary VIII.1). -/
theorem le_div_pow_of_hasSum (ha : ∀ n, 0 ≤ a n)
    (hG : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) {r : ℝ} (hr : 0 < r)
    (hrρ : ENNReal.ofReal r < ρ) (n : ℕ) : a n ≤ (G r).re / r ^ n := by
  have h := (hasSum_mul_pow_of_hasSum_ofReal hG hr.le hrρ).1
  rw [le_div_iff₀ (pow_pos hr n), ← h.tsum_eq]
  exact h.summable.le_tsum n fun j _ ↦ by have := ha j; positivity

end TauCeti

end
