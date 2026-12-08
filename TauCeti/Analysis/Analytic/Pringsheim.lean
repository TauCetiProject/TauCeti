/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Pringsheim's theorem

Let `f(z) = ∑ aₙ zⁿ` be a power series with nonnegative real coefficients and radius of
convergence `R` with `0 < R < ∞`. Then `z = R` is a singular point of `f`: no function analytic
at `R` agrees with `f` on the disc of convergence, or even on the part of a neighbourhood of `R`
inside that disc.

The proof is the classical one. For real `0 ≤ x < R` the expansion of `f` at `x` has the
coefficients `bₖ = ∑ₙ (n choose k) aₙ x^(n-k)`. An analytic continuation `g` near `R`
has at a point `x < R` close to `R` a power series of radius exceeding `R - x`; by uniqueness its
coefficients are the `bₖ`, and since all terms are nonnegative the rearrangement
`∑ₖ bₖ sᵏ = ∑ₙ aₙ (x + s)ⁿ` for some `s > R - x` contradicts the radius of convergence.

## Main results

* `TauCeti.hasFPowerSeriesOnBall_ofScalars_tsum_choose`: for `0 ≤ x < R`, the expansion of `f`
  at `x`, on the ball of radius `R - x`.
* `TauCeti.summable_mul_add_pow_of_hasFPowerSeriesOnBall`: if a function with a power series on
  a ball of radius `ρ` about a real point `0 ≤ x < R` agrees with `f` near `x`, then `∑ aₙ (x + s)ⁿ`
  converges for `0 ≤ s < ρ`.
* `TauCeti.not_analyticAt_radius_of_eventuallyEq`, `TauCeti.not_analyticAt_radius`: Pringsheim's
  theorem.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem IV.6, p. 240, and Note IV.13, pp. 240–242.
* R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
  2nd ed., Cambridge University Press, 2024, Proposition 6.38, pp. 156–157.

Adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), file
`COMB/Asymptotics/Pringsheim.lean` (`hasFPowerSeriesOnBall_ofScalars_tsum_choose`,
`not_exists_analyticAt_eventuallyEq_tsum`).
-/

public section

open Filter Topology Finset FormalMultilinearSeries
open scoped ENNReal

namespace TauCeti

/-- `c (x + t)ⁿ = ∑ₖ (n choose k) c x^(n-k) tᵏ`, as a finitely supported sum over `k`. -/
private theorem hasSum_choose_mul_pow_mul_pow {𝕜 : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    (c x t : 𝕜) (n : ℕ) :
    HasSum (fun k ↦ (n.choose k : 𝕜) * c * x ^ (n - k) * t ^ k) (c * (x + t) ^ n) := by
  have h : c * (x + t) ^ n = ∑ k ∈ range (n + 1), (n.choose k : 𝕜) * c * x ^ (n - k) * t ^ k := by
    rw [add_comm x t, add_pow, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by lia)]
  simp

/-- For `x, s ≥ 0`, the double series `∑ (n choose k) aₙ x^(n-k) sᵏ` over `n` and `k` converges
if and only if `∑ₙ aₙ (x + s)ⁿ` does. -/
private theorem summable_choose_mul_pow_mul_pow_iff (a : ℕ → ℝ) {x s : ℝ} (hx : 0 ≤ x)
    (hs : 0 ≤ s) :
    Summable (fun p : ℕ × ℕ ↦ (p.1.choose p.2 : ℝ) * a p.1 * x ^ (p.1 - p.2) * s ^ p.2) ↔
      Summable fun n ↦ a n * (x + s) ^ n := by
  rw [← summable_abs_iff, ← summable_abs_iff (f := fun n ↦ a n * (x + s) ^ n)]
  simp only [abs_mul, abs_pow, Nat.abs_cast, abs_of_nonneg hx, abs_of_nonneg hs,
    abs_of_nonneg (add_nonneg hx hs)]
  rw [summable_prod_of_nonneg fun p ↦ by positivity]
  simp only [fun n ↦ (hasSum_choose_mul_pow_mul_pow |a n| x s n).tsum_eq,
    fun n ↦ (hasSum_choose_mul_pow_mul_pow |a n| x s n).summable, implies_true, true_and]

/-- `‖aₙ‖ = |aₙ|` for the power series with real coefficients `aₙ`. -/
private theorem norm_ofScalars_ofReal (a : ℕ → ℝ) (n : ℕ) :
    ‖ofScalars ℂ (fun n ↦ (a n : ℂ)) n‖ = |a n| := by
  rw [ofScalars_norm, Complex.norm_real, Real.norm_eq_abs]

/-- If `∑ aₙ yⁿ` converges absolutely for a real `y`, then the radius of convergence of
`∑ aₙ zⁿ` is at least `y`. -/
theorem ofReal_le_radius_ofScalars_of_summable {a : ℕ → ℝ} {y : ℝ}
    (h : Summable fun n ↦ a n * y ^ n) :
    ENNReal.ofReal y ≤ (ofScalars ℂ fun n ↦ (a n : ℂ)).radius := by
  rcases le_or_gt y 0 with hy | hy
  · simp [ENNReal.ofReal_of_nonpos hy]
  · refine le_radius_of_summable _ (h.abs.congr fun n ↦ ?_)
    rw [norm_ofScalars_ofReal, Real.coe_toNNReal _ hy.le, abs_mul, abs_pow, abs_of_pos hy]

/-- If `0 ≤ y` is smaller than the radius of convergence of `∑ aₙ zⁿ`, then `∑ aₙ yⁿ` converges
absolutely. -/
theorem summable_mul_pow_of_ofReal_lt_radius_ofScalars {a : ℕ → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (h : ENNReal.ofReal y < (ofScalars ℂ fun n ↦ (a n : ℂ)).radius) :
    Summable fun n ↦ a n * y ^ n := by
  refine Summable.of_abs ((summable_norm_mul_pow _ h).congr fun n ↦ ?_)
  rw [norm_ofScalars_ofReal, Real.coe_toNNReal _ hy, abs_mul, abs_pow, abs_of_nonneg hy]

/-- For `0 ≤ x` inside the disc of convergence of `∑ aₙ zⁿ`, the series
`∑ₙ (n choose k) aₙ x^(n-k)` of the `k`-th Taylor coefficient at `x` converges. -/
private theorem summable_choose_mul_mul_pow {a : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hxR : ENNReal.ofReal x < (ofScalars ℂ fun n ↦ (a n : ℂ)).radius) (k : ℕ) :
    Summable fun n ↦ (n.choose k : ℝ) * a n * x ^ (n - k) := by
  obtain ⟨y, hy0, hxy, hyR⟩ := ENNReal.lt_iff_exists_real_btwn.1 hxR
  have hd : 0 < y - x := sub_pos.2 ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).1 hxy)
  have h0 : Summable fun n ↦ a n * (x + (y - x)) ^ n := by
    simpa using summable_mul_pow_of_ofReal_lt_radius_ofScalars hy0 hyR
  have h1 := ((summable_choose_mul_pow_mul_pow_iff a hx hd.le).2 h0).prod_symm.prod_factor k
  have hk : (y - x) ^ k ≠ 0 := pow_ne_zero _ hd.ne'
  refine (h1.mul_right ((y - x) ^ k)⁻¹).congr fun n ↦ ?_
  simp only [Prod.swap_prod_mk]
  field_simp

/-- **Re-expansion at a real point.** Let `x ≥ 0`, and let `t` be complex with
`∑ aₙ (x + |t|)ⁿ` absolutely convergent. Then `∑ₙ aₙ (x + t)ⁿ = ∑ₖ bₖ tᵏ` with
`bₖ = ∑ₙ (n choose k) aₙ x^(n-k)`. -/
theorem hasSum_tsum_choose_mul_pow {a : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    {t : ℂ} (hs : Summable fun n ↦ a n * (x + ‖t‖) ^ n) :
    HasSum (fun k ↦ ((∑' n, (n.choose k : ℝ) * a n * x ^ (n - k) : ℝ) : ℂ) * t ^ k)
      (∑' n, (a n : ℂ) * ((x : ℂ) + t) ^ n) := by
  have hu := (summable_choose_mul_pow_mul_pow_iff a hx (norm_nonneg t)).2 hs
  have hv : Summable fun p : ℕ × ℕ ↦
      (p.1.choose p.2 : ℂ) * a p.1 * x ^ (p.1 - p.2) * t ^ p.2 := by
    refine Summable.of_norm (hu.abs.congr fun p ↦ ?_)
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_pow, Nat.abs_cast, abs_norm]
  have h1 : HasSum (fun n ↦ (a n : ℂ) * ((x : ℂ) + t) ^ n)
      (∑' p : ℕ × ℕ, (p.1.choose p.2 : ℂ) * a p.1 * x ^ (p.1 - p.2) * t ^ p.2) :=
    hv.hasSum.prod_fiberwise fun n ↦ hasSum_choose_mul_pow_mul_pow (a n : ℂ) (x : ℂ) t n
  have h2 : HasSum (fun k ↦ ∑' n, (n.choose k : ℂ) * a n * x ^ (n - k) * t ^ k)
      (∑' p : ℕ × ℕ, (p.1.choose p.2 : ℂ) * a p.1 * x ^ (p.1 - p.2) * t ^ p.2) := by
    have := hv.prod_symm.hasSum.prod_fiberwise fun k ↦ (hv.prod_symm.prod_factor k).hasSum
    convert this using 1
    · rfl
    exact ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦
      (p.1.choose p.2 : ℂ) * a p.1 * x ^ (p.1 - p.2) * t ^ p.2)).symm
  rw [h1.tsum_eq.symm] at h2
  refine h2.congr_fun fun k ↦ ?_
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  push_cast
  rfl

/-- **Taylor expansion at a real point.** Let `0 ≤ x` be smaller than the radius of convergence
`R` of `f(z) = ∑ aₙ zⁿ`, with real coefficients. Then `f` has at `x` the power series
`∑ₖ bₖ (z - x)ᵏ`, `bₖ = ∑ₙ (n choose k) aₙ x^(n-k)`, on the ball of radius `R - x`. -/
theorem hasFPowerSeriesOnBall_ofScalars_tsum_choose {a : ℕ → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hxR : ENNReal.ofReal x < (ofScalars ℂ fun n ↦ (a n : ℂ)).radius) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n, (a n : ℂ) * z ^ n)
      (ofScalars ℂ fun k ↦ ((∑' n, (n.choose k : ℝ) * a n * x ^ (n - k) : ℝ) : ℂ)) (x : ℂ)
      ((ofScalars ℂ fun n ↦ (a n : ℂ)).radius - ENNReal.ofReal x) := by
  have key : ∀ y : ℝ, 0 ≤ y → ENNReal.ofReal x + ENNReal.ofReal y <
      (ofScalars ℂ fun n ↦ (a n : ℂ)).radius → Summable fun n ↦ a n * (x + y) ^ n := fun y hy h ↦
    summable_mul_pow_of_ofReal_lt_radius_ofScalars (by positivity)
      (by rwa [ENNReal.ofReal_add hx hy])
  refine ⟨?_, tsub_pos_of_lt hxR, ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun y hy ↦ ?_
    have hs := key y y.coe_nonneg (by rw [ENNReal.ofReal_coe_nnreal]; exact lt_tsub_iff_left.1 hy)
    have h2 := ((summable_choose_mul_pow_mul_pow_iff a hx y.coe_nonneg).2 hs).prod_symm.prod
    refine le_radius_of_summable _ (h2.abs.congr fun k ↦ ?_)
    simp only [Prod.swap_prod_mk]
    rw [norm_ofScalars_ofReal, tsum_mul_right, abs_mul, abs_pow, abs_of_nonneg y.coe_nonneg]
  · intro y hy
    rw [Metric.mem_eball, edist_zero_right] at hy
    have hs := key ‖y‖ (norm_nonneg y) (by rw [ofReal_norm]; exact lt_tsub_iff_left.1 hy)
    simpa only [ofScalars_apply_eq, smul_eq_mul] using hasSum_tsum_choose_mul_pow hx hs

/-- Let `aₙ ≥ 0` and let `0 ≤ x` be smaller than the radius of convergence of `f(z) = ∑ aₙ zⁿ`.
If a function `g` that agrees with `f` near `x` has a power series at `x` on a ball of radius `ρ`,
then `∑ aₙ (x + s)ⁿ` converges for every `0 ≤ s < ρ`. -/
theorem summable_mul_add_pow_of_hasFPowerSeriesOnBall {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x : ℝ}
    (hx : 0 ≤ x) (hxR : ENNReal.ofReal x < (ofScalars ℂ fun n ↦ (a n : ℂ)).radius) {g : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {ρ : ℝ≥0∞} (hg : HasFPowerSeriesOnBall g p x ρ)
    (heq : g =ᶠ[𝓝 (x : ℂ)] fun z ↦ ∑' n, (a n : ℂ) * z ^ n) {s : ℝ} (hs : 0 ≤ s)
    (hsρ : ENNReal.ofReal s < ρ) : Summable fun n ↦ a n * (x + s) ^ n := by
  have hrad := hg.r_le
  -- By uniqueness the power series of `g` at `x` has the coefficients `bₖ`.
  rw [(hg.hasFPowerSeriesAt.congr heq).eq_formalMultilinearSeries
    (hasFPowerSeriesOnBall_ofScalars_tsum_choose hx hxR).hasFPowerSeriesAt] at hrad
  have hb0 : ∀ k, 0 ≤ ∑' n, (n.choose k : ℝ) * a n * x ^ (n - k) :=
    fun k ↦ tsum_nonneg fun n ↦ by positivity [ha n]
  have hbs : Summable fun k ↦ (∑' n, (n.choose k : ℝ) * a n * x ^ (n - k)) * s ^ k := by
    refine (summable_norm_mul_pow _ (hsρ.trans_le hrad)).congr fun k ↦ ?_
    rw [norm_ofScalars_ofReal, abs_of_nonneg (hb0 k), Real.coe_toNNReal _ hs]
  -- Tonelli for the nonnegative double series, summed by columns.
  have hu : Summable fun p : ℕ × ℕ ↦
      (p.1.choose p.2 : ℝ) * a p.1 * x ^ (p.1 - p.2) * s ^ p.2 := by
    have := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦
      (p.2.choose p.1 : ℝ) * a p.2 * x ^ (p.2 - p.1) * s ^ p.1)
      fun p ↦ by have := ha p.2; dsimp; positivity).2
      ⟨fun k ↦ (summable_choose_mul_mul_pow hx hxR k).mul_right (s ^ k),
        hbs.congr fun k ↦ tsum_mul_right.symm⟩
    exact this.prod_symm
  exact (summable_choose_mul_pow_mul_pow_iff a hx hs).1 hu

/-- A small disc about the real point `R - d` lies in the disc `|z| < R` and close to `R`. -/
private theorem ball_sub_subset_inter {R d δ : ℝ} (hdδ : d ≤ δ / 2) (hdR : d ≤ R) :
    Metric.ball (((R - d : ℝ) : ℂ)) (d / 2) ⊆ Metric.ball (R : ℂ) δ ∩ Metric.ball 0 R := by
  rcases le_or_gt d 0 with hd | hd
  · simp [Metric.ball_eq_empty.2 (by linarith : d / 2 ≤ 0)]
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  constructor
  · rw [Metric.mem_ball, dist_eq_norm]
    calc ‖z - R‖ = ‖(z - ((R - d : ℝ) : ℂ)) + ((-d : ℝ) : ℂ)‖ := by push_cast; ring_nf
      _ ≤ ‖z - ((R - d : ℝ) : ℂ)‖ + ‖((-d : ℝ) : ℂ)‖ := norm_add_le _ _
      _ < δ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hd]; linarith
  · rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ = ‖(z - ((R - d : ℝ) : ℂ)) + ((R - d : ℝ) : ℂ)‖ := by ring_nf
      _ ≤ ‖z - ((R - d : ℝ) : ℂ)‖ + ‖((R - d : ℝ) : ℂ)‖ := norm_add_le _ _
      _ < R := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

/-- **Pringsheim's theorem**, local form. Let `aₙ ≥ 0` and let the power series
`f(z) = ∑ aₙ zⁿ` have radius of convergence `R` with `0 < R < ∞`. Then no function analytic at
`R` agrees with `f` on the intersection of a neighbourhood of `R` with the disc `|z| < R`. -/
theorem not_analyticAt_radius_of_eventuallyEq {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ}
    (hR : 0 < R) (hrad : (ofScalars ℂ fun n ↦ (a n : ℂ)).radius = ENNReal.ofReal R) :
    ¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g R ∧
      g =ᶠ[𝓝[Metric.ball 0 R] (R : ℂ)] fun z ↦ ∑' n, (a n : ℂ) * z ^ n := by
  rintro ⟨g, ⟨q, ε, hq⟩, heq⟩
  obtain ⟨e, he0, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq.r_pos
  have hq' := hq.mono he0 heε.le
  have he : (0 : ℝ) < e := mod_cast he0
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 heq
  -- Expand at `x = R - d` with `d` small against the radius `e` of the series of `g` at `R`.
  obtain ⟨d, hd, hde, hdδ, hdR⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ e / 3 ∧ d ≤ δ / 2 ∧ d ≤ R / 2 :=
    ⟨min (min (e / 3) (δ / 2)) (R / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hx : 0 ≤ R - d := by linarith
  have hxR : ENNReal.ofReal (R - d) < (ofScalars ℂ fun n ↦ (a n : ℂ)).radius := by
    rw [hrad]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith)
  have heqx : g =ᶠ[𝓝 ((R - d : ℝ) : ℂ)] fun z ↦ ∑' n, (a n : ℂ) * z ^ n :=
    mem_of_superset (Metric.ball_mem_nhds _ (half_pos hd))
      ((ball_sub_subset_inter hdδ (by linarith)).trans hsub)
  -- The power series of `g` at `x` has radius at least `e - d > d`.
  have hyn : ‖((-d : ℝ) : ℂ)‖ = d := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hd]
  have hyl : (‖((-d : ℝ) : ℂ)‖₊ : ℝ≥0∞) < e := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, hyn]
    linarith
  have hg := hq'.changeOrigin hyl
  rw [show (R : ℂ) + ((-d : ℝ) : ℂ) = ((R - d : ℝ) : ℂ) by push_cast; ring] at hg
  have hsl : ENNReal.ofReal (e / 2) < (e : ℝ≥0∞) - ‖((-d : ℝ) : ℂ)‖₊ := by
    rw [← eNorm_eq_nnNorm, ← ofReal_norm, hyn, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_sub _ hd.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  -- So the series converges at `x + e / 2 > R`.
  have hle := ofReal_le_radius_ofScalars_of_summable
    (summable_mul_add_pow_of_hasFPowerSeriesOnBall ha hx hxR hg heqx (by positivity) hsl)
  rw [hrad, ENNReal.ofReal_le_ofReal_iff hR.le] at hle
  linarith

/-- **Pringsheim's theorem** (Flajolet–Sedgewick, Theorem IV.6): a power series `∑ aₙ zⁿ` with
nonnegative coefficients and radius of convergence `R`, `0 < R < ∞`, has no analytic continuation
to a neighbourhood of `R`: no function analytic at `R` is the sum of the series on the disc
`|z| < R`. -/
theorem not_analyticAt_radius {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {R : ℝ} (hR : 0 < R)
    (hrad : (ofScalars ℂ fun n ↦ (a n : ℂ)).radius = ENNReal.ofReal R) :
    ¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g R ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (g z) := by
  rintro ⟨g, hg, hsum⟩
  exact not_analyticAt_radius_of_eventuallyEq ha hR hrad
    ⟨g, hg, eventually_of_mem self_mem_nhdsWithin fun z hz ↦ (hsum z hz).tsum_eq.symm⟩

end TauCeti
