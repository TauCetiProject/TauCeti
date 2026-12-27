/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Interpolation between the gradient and a lower norm on balls

Let `E` be a real inner product space of finite dimension at least one, `1 ≤ p ≤ ∞` and
`1 ≤ q < ∞`. This file bounds the `L^q` norm of a Sobolev function on a ball `B = B(x₀, R)` by a
small multiple of its gradient and a large multiple of its `Lᵖ` norm, for every `0 < ε ≤ 1`:

`‖u‖_{L^q(B)} ≤ ε R ‖∇u‖_{L^q(B)} + C ε⁻ᵐ μ(B)^(1/q - 1/p) ‖u‖_{Lᵖ(B)}`,

with `C` and `m` depending only on `p`, `q` and the dimension
(`TauCeti.W1p.exists_lpNorm_value_ball_le`). The exponent `p` may be smaller than `q`. The
compactness argument for Ehrling's inequality gives a bound of this form with no information on how
the constant grows as `ε → 0`; here the growth is a power of `ε⁻¹`. This is what absorption
arguments over concentric balls need, where `ε` is a power of the difference of the radii.

For `p < q` the norm in `L^q` lies between those in `Lᵖ` and in `Lˢ` for some `s > q` with
`1/q - 1/s < 1/n`, and the Sobolev inequality on the ball
(`TauCeti.W1p.eLpNorm_value_le_of_ball_subset`) bounds the latter by `‖∇u‖_{L^q}` and `‖u‖_{L^q}`.
Young's inequality separates the two factors. For `q ≤ p` the inequality is Hölder's.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  equation (7.10) and Theorem 7.10.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal

/-- Young's inequality for the interpolation: `x ≤ z ^ (1 - τ) y ^ τ` and `y ≤ K g + x` bound `x`
by a small multiple of `g` and a large multiple of `z`. -/
private theorem le_mul_add_rpow_mul_of_le_rpow_mul_rpow {x y z g K τ ε : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hg : 0 ≤ g) (hK : 0 ≤ K) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hxyz : x ≤ z ^ (1 - τ) * y ^ τ) (hyg : y ≤ K * g + x) :
    x ≤ ε * g + 2 * (2 * K + 2) ^ (τ / (1 - τ)) * ε ^ (-(τ / (1 - τ))) * z := by
  have hτ : 0 < 1 - τ := sub_pos.2 hτ1
  set m := τ / (1 - τ)
  have hK2 : 0 < 2 * K + 2 := by positivity
  set η := ε / (2 * K + 2) with hηdef
  have hη : 0 < η := div_pos hε hK2
  have hηK : η * (2 * K + 2) = ε := div_mul_cancel₀ _ hK2.ne'
  have hηm : η ^ (-m) = (2 * K + 2) ^ m * ε ^ (-m) := by
    rw [hηdef, Real.div_rpow hε.le hK2.le, Real.rpow_neg hK2.le, div_inv_eq_mul, mul_comm]
  have hAM := Real.geom_mean_le_arith_mean2_weighted hτ.le hτ0 (p₁ := η ^ (-m) * z)
    (p₂ := η * y) (by positivity) (by positivity) (by ring)
  have hprod : (η ^ (-m) * z) ^ (1 - τ) * (η * y) ^ τ = z ^ (1 - τ) * y ^ τ := by
    rw [Real.mul_rpow (by positivity) hz, Real.mul_rpow hη.le hy, ← Real.rpow_mul hη.le,
      show -m * (1 - τ) = -τ by rw [neg_mul, div_mul_cancel₀ _ hτ.ne'], Real.rpow_neg hη.le]
    field_simp
  rw [hprod] at hAM
  have hP : 0 ≤ η ^ (-m) * z := by positivity
  have h1 : x ≤ η ^ (-m) * z + η * (K * g + x) := by
    have := mul_le_mul_of_nonneg_left hyg hη.le
    have : 0 ≤ η * y := by positivity
    nlinarith
  have hηx : η * x ≤ x / 2 := by nlinarith [mul_nonneg hη.le hK]
  have hηg : η * (K * g) ≤ ε / 2 * g := by nlinarith [mul_nonneg hη.le hg]
  rw [hηm] at h1
  linarith

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
/-- An exponent `s` above `q` within the range of the Sobolev embedding of `W^{1,q}`. -/
private theorem exists_gt_and_sub_lt_inv_finrank [Nontrivial E] {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hq_top : q ≠ ⊤) : ∃ s : ℝ≥0, q < s ∧ q.toReal⁻¹ - (s : ℝ)⁻¹ < (finrank ℝ E : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < (finrank ℝ E : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast finrank_pos)
  lift q to ℝ≥0 using hq_top
  have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans_le hq
  have hcont : Filter.Tendsto (fun s : ℝ => (q : ℝ)⁻¹ - s⁻¹) (nhdsWithin (q : ℝ) (Ioi (q : ℝ)))
      (nhds 0) := by
    have : ContinuousAt (fun s : ℝ => (q : ℝ)⁻¹ - s⁻¹) (q : ℝ) :=
      continuousAt_const.sub (continuousAt_inv₀ hq0.ne')
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hqs⟩ := ((hcont.eventually_lt_const hN).and self_mem_nhdsWithin).exists
  have hqs' : (q : ℝ) < s := hqs
  lift s to ℝ≥0 using (hq0.trans hqs').le
  exact ⟨s, by exact_mod_cast hqs', by simpa using hs⟩

omit [BorelSpace E] in
/-- For `p < q` there is an exponent `s` above `q` within the range of the Sobolev embedding of
`W^{1,q}`, and the `L^q` norm is interpolated between those in `Lᵖ` and `Lˢ` with a parameter
`τ < 1`. -/
private theorem exists_interpolation_exponent [Nontrivial E] {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hpq : p < q) (hq_top : q ≠ ⊤) :
    ∃ s : ℝ≥0, ∃ τ : ℝ, q ≤ s ∧ q.toReal⁻¹ - (s : ℝ)⁻¹ < (finrank ℝ E : ℝ)⁻¹ ∧ 0 ≤ τ ∧ τ < 1 ∧
      (q.toReal⁻¹ - p.toReal⁻¹) * (1 - τ) + (q.toReal⁻¹ - (s : ℝ)⁻¹) * τ = 0 ∧
      ∀ (ν : Measure E) (f : E → ℝ),
        eLpNorm f q ν ≤ eLpNorm f p ν ^ (1 - τ) * eLpNorm f s ν ^ τ := by
  obtain ⟨s, hqs, hsN⟩ := exists_gt_and_sub_lt_inv_finrank (E := E) (hp.trans hpq.le) hq_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_top : p ≠ ⊤ := (hpq.trans_le le_top).ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpqr : p.toReal < q.toReal := (ENNReal.toReal_lt_toReal hp_top hq_top).2 hpq
  have hqsr : q.toReal < s := by simpa using (ENNReal.toReal_lt_toReal hq_top (by simp)).2 hqs
  have hi1 : q.toReal⁻¹ < p.toReal⁻¹ := inv_strictAnti₀ hpr hpqr
  have hi2 : (s : ℝ)⁻¹ < q.toReal⁻¹ := inv_strictAnti₀ (hpr.trans hpqr) hqsr
  have hD : 0 < p.toReal⁻¹ - (s : ℝ)⁻¹ := by linarith
  refine ⟨s, (p.toReal⁻¹ - q.toReal⁻¹) / (p.toReal⁻¹ - (s : ℝ)⁻¹), hqs.le, hsN,
    div_nonneg (by linarith) hD.le, (div_lt_one hD).2 (by linarith), ?_, fun ν f => ?_⟩
  · have := div_mul_cancel₀ (p.toReal⁻¹ - q.toReal⁻¹) hD.ne'
    linarith
  · simpa only [ENNReal.toReal_inv, ENNReal.coe_toReal] using
      eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_le_of_le (f := f) (μ := ν) hp0 hpq.le hqs.le

/-- The Sobolev inequality on a ball,
`μ(B)^(1/q - 1/s) ‖u‖_{Lˢ(B)} ≤ K R ‖∇u‖_{L^q(B)} + ‖u‖_{L^q(B)}`, in terms of real norms. -/
private theorem memLp_and_rpow_mul_lpNorm_value_le [Nontrivial E] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq_top : q ≠ ⊤) {s : ℝ≥0} (hqs : q ≤ s)
    (hsN : q.toReal⁻¹ - (s : ℝ)⁻¹ < (finrank ℝ E : ℝ)⁻¹) {Omega : Opens E} {x₀ : E} {R : ℝ}
    (hR : 0 < R) (hball : ball x₀ R ⊆ (Omega : Set E)) (u : W1p mu Omega q) :
    MemLp (W1p.value u) s (mu.restrict (ball x₀ R)) ∧
      mu.real (ball x₀ R) ^ (q.toReal⁻¹ - (s : ℝ)⁻¹) *
          lpNorm (W1p.value u) s (mu.restrict (ball x₀ R)) ≤
        max (sobolevPoincareConst (finrank ℝ E) (q.toReal⁻¹ - (s : ℝ)⁻¹)) 0 *
            (R * lpNorm (W1p.gradient u) q (mu.restrict (ball x₀ R))) +
          lpNorm (W1p.value u) q (mu.restrict (ball x₀ R)) := by
  have hres : mu.restrict (ball x₀ R) ≤ mu.restrict (Omega : Set E) :=
    Measure.restrict_mono hball le_rfl
  have huq : MemLp (W1p.value u) q (mu.restrict (ball x₀ R)) := (Lp.memLp _).mono_measure hres
  have hgq : MemLp (W1p.gradient u) q (mu.restrict (ball x₀ R)) :=
    (Lp.memLp _).mono_measure hres
  have hv : 0 < mu.real (ball x₀ R) :=
    ENNReal.toReal_pos (measure_ball_pos mu x₀ hR).ne' measure_ball_lt_top.ne
  set δ := q.toReal⁻¹ - (s : ℝ)⁻¹
  have hG := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top
    (r := sobolevPoincareConst (finrank ℝ E) δ * R)) hgq.eLpNorm_ne_top
  obtain ⟨hus, hle⟩ := memLp_and_lpNorm_le_of_eLpNorm_le
    (zero_lt_one.trans_le ((Fact.out : 1 ≤ q).trans hqs)).ne'
    (ENNReal.mul_ne_top (mu.addHaar_ball_rpow_ne_top x₀ hR (-δ))
      (ENNReal.add_ne_top.2 ⟨hG, huq.eLpNorm_ne_top⟩))
    (W1p.eLpNorm_value_le_of_ball_subset (mu := mu) hq_top le_rfl hqs rfl hsN hR hball u)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_add hG huq.eLpNorm_ne_top,
    ENNReal.toReal_mul, toReal_eLpNorm, toReal_eLpNorm, ENNReal.toReal_ofReal',
    ← measureReal_def] at hle
  refine ⟨hus, (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_⟩
  rw [← mul_assoc, ← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero, one_mul, ← mul_assoc,
    max_mul_of_nonneg _ _ hR.le, zero_mul]

/-- **Interpolation between the gradient and a lower norm on balls.** Let `1 ≤ p ≤ ∞` and
`1 ≤ q < ∞`. There are `C, m ≥ 0`, depending only on `p`, `q` and the dimension of `E`, such that
every `u ∈ W^{1,q}(Ω)` satisfies, for every ball `B = B(x₀, R) ⊆ Ω` with `u ∈ Lᵖ(B)` and every
`0 < ε ≤ 1`,

`‖u‖_{L^q(B)} ≤ ε R ‖∇u‖_{L^q(B)} + C ε⁻ᵐ μ(B)^(1/q - 1/p) ‖u‖_{Lᵖ(B)}`. -/
theorem W1p.exists_lpNorm_value_ball_le [Nontrivial E] {p q : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]
    [hq1 : Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    ∃ C m : ℝ, 0 ≤ C ∧ 0 ≤ m ∧ ∀ {Omega : Opens E} {x₀ : E} {R : ℝ}, 0 < R →
      ball x₀ R ⊆ (Omega : Set E) → ∀ u : W1p mu Omega q,
      MemLp (W1p.value u) p (mu.restrict (ball x₀ R)) → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        lpNorm (W1p.value u) q (mu.restrict (ball x₀ R)) ≤
          ε * (R * lpNorm (W1p.gradient u) q (mu.restrict (ball x₀ R))) +
            C * ε ^ (-m) * (mu.real (ball x₀ R) ^ (q.toReal⁻¹ - p.toReal⁻¹) *
              lpNorm (W1p.value u) p (mu.restrict (ball x₀ R))) := by
  rcases le_or_gt q p with hqp | hpq
  · -- Hölder's inequality.
    refine ⟨1, 0, zero_le_one, le_rfl, fun {Omega x₀ R} hR _ u hup {ε} hε _ => ?_⟩
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp hup.aestronglyMeasurable
    rw [Measure.restrict_apply_univ] at h
    have hV := mu.addHaar_ball_rpow_ne_top x₀ hR (1 / q.toReal - 1 / p.toReal)
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hup.eLpNorm_ne_top hV) h
    rw [ENNReal.toReal_mul, toReal_eLpNorm, toReal_eLpNorm, ← ENNReal.toReal_rpow, one_div,
      one_div, mul_comm, ← measureReal_def] at h'
    simpa using h'.trans (le_add_of_nonneg_left
      (mul_nonneg hε.le (mul_nonneg hR.le lpNorm_nonneg)))
  obtain ⟨s, τ, hqs, hsN, hτ0, hτ1, hexp, hint⟩ :=
    exists_interpolation_exponent (E := E) hp1.out hpq hq_top
  set K := max (sobolevPoincareConst (finrank ℝ E) (q.toReal⁻¹ - (s : ℝ)⁻¹)) 0
  refine ⟨2 * (2 * K + 2) ^ (τ / (1 - τ)), τ / (1 - τ), by positivity,
    div_nonneg hτ0 (by linarith), fun {Omega x₀ R} hR hball u hup {ε} hε hε1 => ?_⟩
  have hv : 0 < mu.real (ball x₀ R) :=
    ENNReal.toReal_pos (measure_ball_pos mu x₀ hR).ne' measure_ball_lt_top.ne
  obtain ⟨hus, hSob⟩ := memLp_and_rpow_mul_lpNorm_value_le (mu := mu) hq_top hqs hsN hR hball u
  have hInt := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hτ1.le) hup.eLpNorm_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hτ0 hus.eLpNorm_ne_top)) (hint _ (W1p.value u))
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, toReal_eLpNorm,
    toReal_eLpNorm, toReal_eLpNorm] at hInt
  refine le_mul_add_rpow_mul_of_le_rpow_mul_rpow lpNorm_nonneg
    (mul_nonneg (by positivity) lpNorm_nonneg) (mul_nonneg (by positivity) lpNorm_nonneg)
    (mul_nonneg hR.le lpNorm_nonneg) (le_max_right _ _) hτ0 hτ1 hε hε1 (hInt.trans_eq ?_) hSob
  -- The powers of the volume cancel.
  rw [Real.mul_rpow (by positivity) lpNorm_nonneg, Real.mul_rpow (by positivity) lpNorm_nonneg,
    ← Real.rpow_mul hv.le, ← Real.rpow_mul hv.le, mul_mul_mul_comm, ← Real.rpow_add hv, hexp,
    Real.rpow_zero, one_mul]

end TauCeti
