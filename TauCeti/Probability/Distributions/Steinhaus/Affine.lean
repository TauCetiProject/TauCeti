/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Asymptotics.SecondOrder
import TauCeti.Analysis.Complex.OneAddOfRealMul.Rpow
import TauCeti.Analysis.Complex.Poisson.Holomorphic
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.RingTheory.Binomial

/-!
# Affine functions of one uniform phase

For a uniform phase `z` (`TauCeti.Probability.phaseLaw`) and vectors `x`, `y` of a nonzero
complex normed space, the dilation `x + z • y ↦ x + ρ z • y` is contractive from `Lᵖ` to `L^q`,
`0 < p < q`, exactly when `ρ ^ 2 * q ≤ p`. This file proves that the condition is necessary, and
that at equal exponents `p = q` the dilation is contractive exactly when `|ρ| ≤ 1`.

On the complex line through a unit vector the affine function `1 + t z` has moments
`𝔼 |1 + t z| ^ p = 1 + p ^ 2 / 4 * t ^ 2 + O(t ^ 3)`
(`TauCeti.Probability.isBigO_integral_norm_one_add_mul_rpow_phaseLaw_sub`), so its `Lᵖ` norm is
`1 + p / 4 * t ^ 2 + o(t ^ 2)` (`TauCeti.Probability.isLittleO_eLpNorm_one_add_mul_phaseLaw_sub`).
Comparing these expansions at `ρ t` and `t` for small `t` gives the threshold
`TauCeti.Probability.sq_mul_le_of_eLpNorm_add_mul_smul_phaseLaw_le`.

The moment expansion comes from `|1 + t z| ^ 2 = 1 + u` with `u = 2 t Re z + t ^ 2`, the
binomial expansion of `(1 + u) ^ (p / 2)` to second order
(`Real.exists_abs_norm_one_add_ofReal_mul_rpow_sub_sum_le`), and the moments
`𝔼 Re z = 0` and `𝔼 (Re z) ^ 2 = 1 / 2`. The passage to the `Lᵖ` norm and the comparison of the
two expansions use `Asymptotics.IsLittleO.rpow_sub_one_add_mul` and
`Asymptotics.IsLittleO.sq_mul_le_of_le`. The argument adapts the sharpness proof of Bonami's
two-point inequality for a random sign (`TauCeti.isLittleO_twoPointNorm_one_sub` and
`TauCeti.twoPointNorm_mul_le_iff`) to a uniform phase.

At equal exponents the dilation contracts every `Lᵖ` norm, `0 < p ≤ ∞`, for `|ρ| ≤ 1`
(`TauCeti.Probability.eLpNorm_add_mul_smul_phaseLaw_le`). Even for `p < 1` this follows from the
domination of `‖x + w • y‖ ^ p` on the closed disc by the Poisson dilation of its boundary values
(`TauCeti.norm_add_smul_rpow_le_poissonDilation`), because Poisson dilation contracts `L¹`.
Together with the necessary threshold this gives
`TauCeti.Probability.forall_eLpNorm_add_mul_smul_phaseLaw_le_iff`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 6.6.4 and Theorem 6.6.5, pp. 50–51.
-/

public section

open Asymptotics Filter MeasureTheory Topology

namespace TauCeti.Probability

/-- A uniform phase is essentially bounded, having norm one almost surely. -/
private lemma memLp_top_id_phaseLaw : MemLp (id : ℂ → ℂ) ⊤ phaseLaw :=
  memLp_top_of_ae_norm_eq_one aestronglyMeasurable_id ae_norm_eq_one_phaseLaw

/-- A quadratic polynomial in the real part of a uniform phase is integrable. -/
private lemma integrable_add_mul_re_add_mul_re_sq_phaseLaw (α β γ : ℝ) :
    Integrable (fun z : ℂ ↦ α + β * z.re + γ * z.re ^ 2) phaseLaw := by
  have hre : MemLp (fun z : ℂ ↦ z.re) ⊤ phaseLaw := memLp_top_id_phaseLaw.re
  exact ((integrable_const α).add ((hre.integrable le_top).const_mul β)).add
    ((hre.mono_exponent (le_top : (2 : ENNReal) ≤ ⊤)).integrable_sq.const_mul γ)

/-- The mean of a quadratic polynomial in the real part of a uniform phase. -/
private lemma integral_add_mul_re_add_mul_re_sq_phaseLaw (α β γ : ℝ) :
    ∫ z, (α + β * z.re + γ * z.re ^ 2) ∂phaseLaw = α + γ / 2 := by
  have hre := integrable_add_mul_re_add_mul_re_sq_phaseLaw 0 1 0
  have hre2 := integrable_add_mul_re_add_mul_re_sq_phaseLaw 0 0 1
  simp only [zero_add, one_mul, zero_mul, add_zero] at hre hre2
  have hlin : Integrable (fun z : ℂ ↦ α + β * z.re) phaseLaw :=
    (integrable_const α).add (hre.const_mul β)
  rw [integral_add hlin (hre2.const_mul γ),
    integral_add (integrable_const α) (hre.const_mul β), integral_const_mul,
    integral_const_mul, integral_re_phaseLaw, integral_re_sq_phaseLaw]
  simp
  ring

/-- Pointwise second-order Taylor bound on the unit circle. With `u = 2 t Re z + t ^ 2`, the
quadratic Taylor polynomial `1 + (p / 2) u + p (p - 2) / 8 u ^ 2` of
`|1 + t z| ^ p = (1 + u) ^ (p / 2)` from
`Real.exists_abs_norm_one_add_ofReal_mul_rpow_sub_sum_le` is written as a polynomial in
`Re z`. -/
private lemma exists_abs_norm_one_add_mul_rpow_sub_le (p : ℝ) :
    ∃ C δ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ z : ℂ, ‖z‖ = 1 →
      |‖1 + (t : ℂ) * z‖ ^ p - ((1 + p / 2 * t ^ 2 + p * (p - 2) / 8 * t ^ 4) +
        (p * t + p * (p - 2) / 2 * t ^ 3) * z.re + (p * (p - 2) / 2 * t ^ 2) * z.re ^ 2)| ≤
        C * |t| ^ 3 := by
  obtain ⟨C, δ, hδ, hC⟩ := Real.exists_abs_norm_one_add_ofReal_mul_rpow_sub_sum_le p 3
  refine ⟨C, δ, hδ, fun t ht z hz ↦ ?_⟩
  convert hC t ht z hz.le using 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Ring.choose_zero_right, Ring.choose_one_right, TauCeti.Ring.choose_two_right, hz]
  ring

/-- **Second-order expansion of the moments of an affine function of a uniform phase.** For
every real exponent `p`, `𝔼 |1 + t z| ^ p = 1 + p ^ 2 / 4 * t ^ 2 + O(t ^ 3)` as `t → 0`. -/
theorem isBigO_integral_norm_one_add_mul_rpow_phaseLaw_sub (p : ℝ) :
    (fun t : ℝ ↦ ∫ z, ‖1 + (t : ℂ) * z‖ ^ p ∂phaseLaw - (1 + p ^ 2 / 4 * t ^ 2)) =O[𝓝 0]
      fun t ↦ t ^ 3 := by
  obtain ⟨C, δ, hδ, hC⟩ := exists_abs_norm_one_add_mul_rpow_sub_le p
  refine IsBigO.of_bound (C + |p * (p - 2) / 8|) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hδ)] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at ht
  -- Split the moment into the mean of the Taylor polynomial `g` and the remainder `R`.
  set g : ℂ → ℝ := fun z ↦ (1 + p / 2 * t ^ 2 + p * (p - 2) / 8 * t ^ 4) +
    (p * t + p * (p - 2) / 2 * t ^ 3) * z.re + (p * (p - 2) / 2 * t ^ 2) * z.re ^ 2 with hg
  set R := ∫ z, (‖1 + (t : ℂ) * z‖ ^ p - g z) ∂phaseLaw with hR
  have hrem (z : ℂ) (hz : ‖z‖ = 1) : ‖‖1 + (t : ℂ) * z‖ ^ p - g z‖ ≤ C * |t| ^ 3 :=
    (Real.norm_eq_abs _).trans_le (hC t ht.2 z hz)
  have hRle : |R| ≤ C * |t| ^ 3 := by
    simpa [probReal_univ] using
      norm_integral_le_of_norm_le_const (ae_norm_eq_one_phaseLaw.mono hrem)
  have hint : ∫ z, ‖1 + (t : ℂ) * z‖ ^ p ∂phaseLaw = ∫ z, g z ∂phaseLaw + R := by
    rw [hR, ← integral_add (integrable_add_mul_re_add_mul_re_sq_phaseLaw _ _ _)
      (.of_bound (by fun_prop) _ (ae_norm_eq_one_phaseLaw.mono hrem))]
    exact integral_congr_ae (.of_forall fun z ↦ (add_sub_cancel _ _).symm)
  have h43 : |t| ^ 4 ≤ |t| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg t) 3, ht.1]
  rw [hint, hg, integral_add_mul_re_add_mul_re_sq_phaseLaw, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_pow]
  calc _ = |p * (p - 2) / 8 * t ^ 4 + R| := by ring_nf
    _ ≤ |p * (p - 2) / 8| * |t| ^ 4 + C * |t| ^ 3 := by
      rw [← abs_pow, ← abs_mul]
      exact (abs_add_le _ _).trans (add_le_add le_rfl hRle)
    _ ≤ |p * (p - 2) / 8| * |t| ^ 3 + C * |t| ^ 3 := by gcongr
    _ = (C + |p * (p - 2) / 8|) * |t| ^ 3 := by ring

/-- The affine function `1 + t z` of a uniform phase is in every `Lᵖ`. -/
private lemma memLp_one_add_mul_phaseLaw (t : ℝ) (p : ENNReal) :
    MemLp (fun z : ℂ ↦ 1 + (t : ℂ) * z) p phaseLaw :=
  ((memLp_const 1).add (memLp_top_id_phaseLaw.const_mul (t : ℂ))).mono_exponent le_top

/-- **Second-order expansion of the `Lᵖ` norm of an affine function of a uniform phase.** For
`0 < p`, the `Lᵖ` norm of `1 + t z` is `1 + p / 4 * t ^ 2 + o(t ^ 2)` as `t → 0`. For `p < 1`
this is the `Lᵖ` quasinorm. -/
theorem isLittleO_eLpNorm_one_add_mul_phaseLaw_sub {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦ (eLpNorm (fun z : ℂ ↦ 1 + (t : ℂ) * z) (ENNReal.ofReal p) phaseLaw).toReal -
      (1 + p / 4 * t ^ 2)) =o[𝓝 0] fun t ↦ t ^ 2 := by
  -- The `p`-th moment is `1 + p ^ 2 / 4 * t ^ 2 + o(t ^ 2)`; take its `p`-th root.
  have hF := (isBigO_integral_norm_one_add_mul_rpow_phaseLaw_sub p).trans_isLittleO
    (isLittleO_pow_pow (by norm_num) : (fun t : ℝ ↦ t ^ 3) =o[𝓝 0] fun t ↦ t ^ 2)
  refine (hF.rpow_sub_one_add_mul
    ((isBigO_refl (fun t : ℝ ↦ t ^ 2) _).const_mul_left (p ^ 2 / 4))
    (by simpa using (continuous_pow 2).tendsto (0 : ℝ)) p⁻¹).congr_left fun t ↦ ?_
  rw [(memLp_one_add_mul_phaseLaw t _).eLpNorm_eq_integral_rpow_norm (by simpa using hp)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hp.le]
  field_simp

/-- **Necessity of the affine phase threshold.** If, on a complex seminormed space with a vector
of nonzero seminorm (for instance a nonzero normed space), the
dilation `x + z • y ↦ x + ρ z • y` of affine functions of a uniform phase `z` does not increase
norms from `Lᵖ` to `L^q`, `0 < p`, then `ρ ^ 2 * q ≤ p`. -/
theorem sq_mul_le_of_eLpNorm_add_mul_smul_phaseLaw_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [NontrivialTopology E] {p q ρ : ℝ} (hp : 0 < p)
    (h : ∀ x y : E, eLpNorm (fun z : ℂ ↦ x + ((ρ : ℂ) * z) • y) (ENNReal.ofReal q) phaseLaw ≤
      eLpNorm (fun z : ℂ ↦ x + z • y) (ENNReal.ofReal p) phaseLaw) :
    ρ ^ 2 * q ≤ p := by
  rcases le_or_gt q 0 with hq | hq
  · nlinarith [sq_nonneg ρ]
  -- Test `x = v` and `y = t • v` for a unit vector `v`: both sides are norms of `1 + s z`.
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have hline (s r : ℝ) (z : ℂ) :
      ‖v + ((s : ℂ) * z) • ((r : ℂ) • v)‖ = ‖1 + ((s * r : ℝ) : ℂ) * z‖ := by
    have hvec : v + ((s : ℂ) * z) • ((r : ℂ) • v) = (1 + ((s * r : ℝ) : ℂ) * z) • v := by
      rw [smul_smul, add_smul, one_smul]
      congr 2
      push_cast
      ring
    rw [hvec, norm_smul, hv, mul_one]
  have hle (t : ℝ) :
      (eLpNorm (fun z : ℂ ↦ 1 + ((ρ * t : ℝ) : ℂ) * z) (ENNReal.ofReal q) phaseLaw).toReal ≤
        (eLpNorm (fun z : ℂ ↦ 1 + (t : ℂ) * z) (ENNReal.ofReal p) phaseLaw).toReal := by
    have hL : eLpNorm (fun z : ℂ ↦ v + ((ρ : ℂ) * z) • ((t : ℂ) • v)) (ENNReal.ofReal q)
        phaseLaw = eLpNorm (fun z : ℂ ↦ 1 + ((ρ * t : ℝ) : ℂ) * z) (ENNReal.ofReal q) phaseLaw :=
      eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop)
        (.of_forall fun z ↦ eNorm_eq_iff_norm_eq.2 (hline ρ t z))
    have hR : eLpNorm (fun z : ℂ ↦ v + z • ((t : ℂ) • v)) (ENNReal.ofReal p) phaseLaw =
        eLpNorm (fun z : ℂ ↦ 1 + (t : ℂ) * z) (ENNReal.ofReal p) phaseLaw :=
      eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop)
        (.of_forall fun z ↦ eNorm_eq_iff_norm_eq.2 (by simpa using hline 1 t z))
    have hvt := h v ((t : ℂ) • v)
    rw [hL, hR] at hvt
    exact ENNReal.toReal_mono (memLp_one_add_mul_phaseLaw _ _).eLpNorm_ne_top hvt
  -- Compare the second-order expansions at `ρ t` and `t`.
  have := (isLittleO_eLpNorm_one_add_mul_phaseLaw_sub hp).sq_mul_le_of_le
    (isLittleO_eLpNorm_one_add_mul_phaseLaw_sub hq) (.of_forall hle)
  linarith

/-- On the additive circle, the `r`-th power of the `L^(s r)` norm of `x + ρ z • y`, `s ≥ 1`, is at
most that of `x + z • y`: the Poisson domination of `‖x + w • y‖ ^ r` and the `Lˢ` contractivity
of Poisson dilation. -/
private theorem eLpNorm_add_mul_toCircle_smul_rpow_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (x y : E) {s : ENNReal} (hs : 1 ≤ s) {r : ℝ} (hr : 0 < r) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    eLpNorm (fun t : UnitAddCircle ↦ x + ((ρ : ℂ) * AddCircle.toCircle t) • y)
        (s * ENNReal.ofReal r) AddCircle.haarAddCircle ^ r ≤
      eLpNorm (fun t : UnitAddCircle ↦ x + (AddCircle.toCircle t : ℂ) • y)
        (s * ENNReal.ofReal r) AddCircle.haarAddCircle ^ r := by
  rw [← eLpNorm_eNorm_rpow (fun t : UnitAddCircle ↦ x + ((ρ : ℂ) * AddCircle.toCircle t) • y)
    (by fun_prop) hr,
    ← eLpNorm_eNorm_rpow (fun t : UnitAddCircle ↦ x + (AddCircle.toCircle t : ℂ) • y)
      (by fun_prop) hr]
  calc
    _ ≤ eLpNorm (TauCeti.poissonDilation ρ fun t ↦ ‖x + (AddCircle.toCircle t : ℂ) • y‖ ^ r)
        s AddCircle.haarAddCircle :=
      eLpNorm_mono_eNorm (by fun_prop) fun t ↦ by
        rw [eNorm_eq_self, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
          ← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal ((TauCeti.norm_add_smul_rpow_le_poissonDilation x y hr.le
          hρ0 hρ1 t).trans (le_abs_self _))
    _ ≤ eLpNorm (fun t ↦ ‖x + (AddCircle.toCircle t : ℂ) • y‖ ^ r) s AddCircle.haarAddCircle :=
      TauCeti.eLpNorm_poissonDilation_le hρ0 hρ1
        (Continuous.aestronglyMeasurable (by fun_prop (disch := exact fun _ ↦ Or.inr hr.le))) hs
    _ = _ := by
      refine eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop) (.of_forall fun t ↦ ?_)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm, eNorm_eq_self]

/-- **Contractivity of the affine phase dilation at one exponent.** For vectors `x`, `y` of a
complex seminormed space, `|ρ| ≤ 1` and every exponent `p`, replacing a uniform phase `z` by
`ρ z` in `x + z • y` does not increase the `Lᵖ` norm. For `p < 1` this is the `Lᵖ` quasinorm. -/
theorem eLpNorm_add_mul_smul_phaseLaw_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (x y : E) (p : ENNReal) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    eLpNorm (fun z : ℂ ↦ x + ((ρ : ℂ) * z) • y) p phaseLaw ≤
      eLpNorm (fun z : ℂ ↦ x + z • y) p phaseLaw := by
  wlog hρ0 : 0 ≤ ρ generalizing ρ
  · -- The uniform phase law is invariant under `z ↦ -z`.
    have hneg := phaseLaw_map_const_mul (a := -1) (by simp)
    calc
      _ = eLpNorm (fun z : ℂ ↦ x + (((-ρ : ℝ) : ℂ) * z) • y) p phaseLaw := by
        conv_lhs => rw [← hneg]
        rw [eLpNorm_map_measure (by fun_prop) (by fun_prop)]
        congr 1
        ext z
        simp
      _ ≤ _ := this (by rwa [abs_neg]) (by linarith)
  have hρ1 : ρ ≤ 1 := (le_abs_self ρ).trans hρ
  have he : Measurable (AddCircle.fourier 1 : UnitAddCircle → ℂ) := by fun_prop
  rw [phaseLaw_def, eLpNorm_map_measure (by fun_prop) he.aemeasurable,
    eLpNorm_map_measure (by fun_prop) he.aemeasurable]
  simp only [Function.comp_def, AddCircle.fourier_one]
  rcases eq_or_ne p ⊤ with rfl | hp
  · simpa using eLpNorm_add_mul_toCircle_smul_rpow_le x y le_top one_pos hρ0 hρ1
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero (by fun_prop), eLpNorm_exponent_zero (by fun_prop)]
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have := eLpNorm_add_mul_toCircle_smul_rpow_le x y le_rfl hq hρ0 hρ1
  rwa [one_mul, ENNReal.ofReal_toReal hp, ENNReal.rpow_le_rpow_iff hq] at this

/-- **The affine phase threshold at equal exponents.** On a complex seminormed space with a vector
of nonzero seminorm (for instance a nonzero normed space) and for `0 < p`, the dilation
`x + z • y ↦ x + ρ z • y` of affine functions of a uniform phase `z` does not increase `Lᵖ` norms
exactly when `|ρ| ≤ 1`. -/
theorem forall_eLpNorm_add_mul_smul_phaseLaw_le_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [NontrivialTopology E] {p ρ : ℝ} (hp : 0 < p) :
    (∀ x y : E, eLpNorm (fun z : ℂ ↦ x + ((ρ : ℂ) * z) • y) (ENNReal.ofReal p) phaseLaw ≤
      eLpNorm (fun z : ℂ ↦ x + z • y) (ENNReal.ofReal p) phaseLaw) ↔ |ρ| ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h x y ↦ eLpNorm_add_mul_smul_phaseLaw_le x y _ h⟩
  have hsq := sq_mul_le_of_eLpNorm_add_mul_smul_phaseLaw_le hp h
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith

end TauCeti.Probability
