/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.MassFunction
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.CompletelyMonotone.Laplace.Continuity
import TauCeti.Analysis.CompletelyMonotone.Laplace.Convolution
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Karamata's Tauberian theorem

Let `μ` be a measure on `ℝ≥0`, possibly of infinite total mass, whose exponential kernel `e^{-sp}`
is integrable for every `s > 0`, and let `U x = μ [0, x]` be its mass function. Karamata's theorem
compares the growth of `U` at `∞` with that of the Laplace transform `∫ e^{-sp} dμ` at `0`. If `G`
is regularly varying at `∞` with index `ρ ≥ 0`, then `∫ e^{-p/x} dμ / G x → c` as `x → ∞` if and
only if `U x / G x → c / Γ(1 + ρ)`. The limit `c = 0` is included, and `G` need not be measurable.
With `G x = x ^ ρ L x` and `s = 1 / x` this is the usual form with a slowly varying factor `L`.

The two halves are stated separately, for every index; if `ρ < 0` then both limits are `0`. The
equivalence needs `ρ ≥ 0`, since `1 + ρ` can be a pole of `Γ`, where Mathlib's `Γ` is `0`.

The passage from `U` to the transform (the *Abelian* half) is dominated convergence in
`∫ e^{-p/x} dμ = ∫_0^∞ U(x v) e^{-v} dv`. The bound comes from doubling: `G (2 y) ≤ 2 ^ m G y` for
large `y` and some `m`, so `U (x v) / G x` grows at most polynomially in `v`, uniformly in `x`.

For the converse (the *Tauberian* half), rescale `μ` by `x` and divide it by `G x`. The Laplace
transform of the rescaled measure at `t` tends to `c t ^ (-ρ)`, which is the transform of the
measure with mass function `c v ^ ρ / Γ(1 + ρ)`, so the mass functions converge at `v = 1` by the
continuity theorem `TauCeti.tendsto_massFunction_of_tendsto_laplaceTransform_nat`.

## Main results

* `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_inv_div`: the Abelian half.
* `TauCeti.IsRegularlyVarying.tendsto_massFunction_div`: the Tauberian half.
* `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_inv_div_iff`: both, for a regularly varying
  comparison function.
* `TauCeti.tendsto_laplaceTransform_div_iff`: both, for `s ^ (-ρ) L(1/s)` and `x ^ ρ L x` with `L`
  slowly varying.
* `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_inv_div_massFunction`: for `c ≠ 0`,
  `∫ e^{-p/x} dμ / U x → Γ(1 + ρ)`.

## References

* J. Karamata, *Über die Hardy–Littlewoodschen Umkehrungen des Abelschen Stetigkeitssatzes*,
  Math. Z. **32** (1930), 319–320.
* J. Korevaar, *Tauberian Theory: A Century of Developments* (2004), Theorem IV.8.1 and (8.3),
  p. 193.

The doubling bound in the Abelian half follows B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>), file
`CKMA/Analysis/Asymptotics/Expansions/RegularVariation.lean`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace TauCeti

/-! ### The measure with mass function `v ^ ρ / Γ(1 + ρ)` -/

/-- Integration against the measure on `ℝ≥0` with density `p ^ (ρ - 1) / Γ(ρ)`. -/
private theorem integral_withDensity_rpow_div_Gamma {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ}
    (hf : Measurable f) :
    (IntegrableOn (fun u ↦ u ^ (ρ - 1) / Real.Gamma ρ * f u) (Ioi 0) →
      Integrable (fun p : ℝ≥0 ↦ f p) (nnvolume.withDensity fun p ↦
        ENNReal.ofReal ((p : ℝ) ^ (ρ - 1) / Real.Gamma ρ))) ∧
    ∫ p : ℝ≥0, f p ∂(nnvolume.withDensity fun p ↦
        ENNReal.ofReal ((p : ℝ) ^ (ρ - 1) / Real.Gamma ρ)) =
      ∫ u in Ioi 0, u ^ (ρ - 1) / Real.Gamma ρ * f u := by
  have hm : Measurable fun p : ℝ≥0 ↦ ENNReal.ofReal ((p : ℝ) ^ (ρ - 1) / Real.Gamma ρ) := by
    fun_prop
  have hg : Measurable fun u : ℝ ↦ u ^ (ρ - 1) / Real.Gamma ρ * f u := by fun_prop
  have he (p : ℝ≥0) : (ENNReal.ofReal ((p : ℝ) ^ (ρ - 1) / Real.Gamma ρ)).toReal • f p =
      (p : ℝ) ^ (ρ - 1) / Real.Gamma ρ * f p := by
    rw [ENNReal.toReal_ofReal
      (div_nonneg (Real.rpow_nonneg p.coe_nonneg _) (Real.Gamma_pos_of_pos hρ).le), smul_eq_mul]
  constructor
  · intro h
    rw [integrable_withDensity_iff_integrable_smul' hm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [he]
    rw [← integrableOn_Ici_iff_integrableOn_Ioi, IntegrableOn, ← map_coe_nnvolume] at h
    exact h.comp_measurable (by fun_prop)
  · rw [integral_withDensity_eq_integral_toReal_smul hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [he]
    rw [← integral_Ici_eq_integral_Ioi, ← map_coe_nnvolume,
      integral_map (by fun_prop) hg.aestronglyMeasurable]

/-- For `ρ ≥ 0` there is a measure on `ℝ≥0` with Laplace transform `t ^ (-ρ)` and mass function
`v ^ ρ / Γ(1 + ρ)`. -/
private theorem exists_measure_massFunction_eq_rpow {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ ν : Measure ℝ≥0, RepresentsLaplaceOnIoi ν (fun t ↦ t ^ (-ρ)) ∧
      ∀ v > 0, massFunction ν v = v ^ ρ / Real.Gamma (1 + ρ) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · exact ⟨Measure.dirac 0, representsLaplaceOnIoi_iff.2
      ⟨fun t _ ↦ integrable_dirac (by simp), fun t _ ↦ by simp⟩, fun v hv ↦ by simp [hv.le]⟩
  have hΓ := Real.Gamma_pos_of_pos hρ
  refine ⟨nnvolume.withDensity fun p ↦ ENNReal.ofReal ((p : ℝ) ^ (ρ - 1) / Real.Gamma ρ),
    representsLaplaceOnIoi_iff.2 ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, fun v hv ↦ ?_⟩
  · refine (integral_withDensity_rpow_div_Gamma hρ (f := fun u ↦ Real.exp (-(t * u)))
      (by fun_prop)).1 ?_
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ρ - 1) (by linarith) one_pos ht
    refine IntegrableOn.congr_fun (h.div_const (Real.Gamma ρ)) (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
    ring
  · rw [laplaceTransform_apply, (integral_withDensity_rpow_div_Gamma hρ
      (f := fun u ↦ Real.exp (-(t * u))) (by fun_prop)).2]
    simp_rw [div_mul_eq_mul_div, integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi hρ ht]
    rw [mul_div_cancel_right₀ _ hΓ.ne', one_div, Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  · have h := (integral_withDensity_rpow_div_Gamma hρ
      (measurable_one.indicator measurableSet_Iic : Measurable ((Iic v).indicator (1 : ℝ → ℝ)))).2
    have hl (p : ℝ≥0) : (Iic v).indicator (1 : ℝ → ℝ) p =
        {p : ℝ≥0 | (p : ℝ) ≤ v}.indicator 1 p := by simp [indicator_apply]
    have hr (u : ℝ) : u ^ (ρ - 1) / Real.Gamma ρ * (Iic v).indicator (1 : ℝ → ℝ) u =
        (Iic v).indicator (fun u ↦ u ^ (ρ - 1) / Real.Gamma ρ) u := by simp [indicator_apply]
    simp_rw [hl, hr] at h
    rw [integral_indicator_one (measurableSet_le (by fun_prop) measurable_const),
      setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hv.le, intervalIntegral.integral_div,
      integral_rpow (.inl (by linarith)), sub_add_cancel, Real.zero_rpow hρ.ne', sub_zero] at h
    rw [massFunction_def, h, add_comm 1 ρ, Real.Gamma_add_one hρ.ne', div_div]

/-! ### Negative index -/

/-- A nonnegative function that does not decrease under doubling is not comparable with a regularly
varying function of negative index: the limit of the quotient can only be `0`. -/
private theorem eq_zero_of_tendsto_div_of_neg {V G : ℝ → ℝ} {ρ a : ℝ}
    (hG : IsRegularlyVarying ρ G) (hρ : ρ < 0) (hV0 : ∀ x, 0 ≤ V x)
    (hV : ∀ᶠ x in atTop, V x ≤ V (x * 2)) (h : Tendsto (fun x ↦ V x / G x) atTop (𝓝 a)) :
    a = 0 := by
  have ha : 0 ≤ a :=
    ge_of_tendsto h (hG.eventually_pos.mono fun x hx ↦ div_nonneg (hV0 x) hx.le)
  have h2 : Tendsto (fun x : ℝ ↦ x * 2) atTop atTop := tendsto_id.atTop_mul_const two_pos
  have hle : a ≤ a * 2 ^ ρ := by
    refine le_of_tendsto_of_tendsto h ((h.comp h2).mul (hG.tendsto_div 2 two_pos)) ?_
    filter_upwards [hV, hG.eventually_pos, h2.eventually hG.eventually_pos] with x hx hGx hGx2
    rw [Function.comp_apply, div_mul_div_cancel₀ hGx2.ne']
    gcongr
  have hlt : (2 : ℝ) ^ ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hρ
  nlinarith

/-! ### The Abelian half -/

/-- A nondecreasing function bounded by one with a doubling bound grows at most polynomially: if
`U` is nondecreasing, `U y ≤ A * G y` and `G (2 * y) ≤ 2 ^ m * G y` for `y ≥ X`, then
`U (x * v) ≤ A * (1 + (2 * v) ^ m) * G x` for `x ≥ X` and `v > 0`. -/
private theorem le_mul_of_doubling {U G : ℝ → ℝ} (hU : Monotone U) {A X : ℝ} (hA : 0 ≤ A)
    (hX : 0 < X) {m : ℕ} (hG : ∀ y ≥ X, 0 < G y) (hUG : ∀ y ≥ X, U y ≤ A * G y)
    (hdouble : ∀ y ≥ X, G (y * 2) ≤ 2 ^ m * G y) {x v : ℝ} (hx : X ≤ x) (hv : 0 < v) :
    U (x * v) ≤ A * (1 + (2 * v) ^ m) * G x := by
  have hx0 := hX.trans_le hx
  have hGx := hG x hx
  rcases le_total v 1 with hv1 | hv1
  · calc U (x * v) ≤ U x := hU (mul_le_of_le_one_right hx0.le hv1)
      _ ≤ A * 1 * G x := by simpa using hUG x hx
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨k, hk, hkv⟩ := exists_nat_pow_near hv1 one_lt_two
  have hxk (k : ℕ) : X ≤ x * 2 ^ k :=
    hx.trans (le_mul_of_one_le_right hx0.le (one_le_pow₀ one_le_two))
  have hind (k : ℕ) : G (x * 2 ^ k) ≤ (2 ^ k) ^ m * G x := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc G (x * 2 ^ (k + 1)) = G (x * 2 ^ k * 2) := by rw [pow_succ, mul_assoc]
        _ ≤ 2 ^ m * G (x * 2 ^ k) := hdouble _ (hxk k)
        _ ≤ 2 ^ m * ((2 ^ k) ^ m * G x) := by gcongr
        _ = _ := by ring
  calc U (x * v) ≤ U (x * 2 ^ (k + 1)) := hU (by gcongr)
    _ ≤ A * ((2 ^ (k + 1)) ^ m * G x) := (hUG _ (hxk _)).trans (by gcongr; exact hind _)
    _ ≤ A * ((2 * v) ^ m * G x) := by
      gcongr
      rw [pow_succ']
      gcongr
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact le_add_of_nonneg_left zero_le_one

/-- The Laplace transform at `x⁻¹` as an integral of the rescaled mass function. -/
private theorem laplaceTransform_inv_eq_integral {μ : Measure ℝ≥0} {x : ℝ} (hx : 0 < x)
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(x⁻¹ * (p : ℝ)))) μ) :
    laplaceTransform μ x⁻¹ = ∫ v in Ioi (0 : ℝ), massFunction μ (x * v) * Real.exp (-v) := by
  have h := integral_comp_mul_left_Ioi
    (fun v ↦ massFunction μ v * Real.exp (-(x⁻¹ * v))) 0 hx
  simp only [inv_mul_cancel_left₀ hx.ne', mul_zero, smul_eq_mul] at h
  rw [h, laplaceTransform_eq_mul_integral_massFunction (inv_pos.2 hx) hμ]

variable {μ : Measure ℝ≥0} {ρ : ℝ} {G : ℝ → ℝ}

/-- If `μ [0, x] / G x` converges and `G` is regularly varying, then `μ [0, x v] / G x` is bounded
by a polynomial in `v`, for all large `x`. -/
private theorem exists_massFunction_mul_le [IsLocallyFiniteMeasure μ]
    (hG : IsRegularlyVarying ρ G) {a : ℝ}
    (h : Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 a)) :
    ∃ m : ℕ, ∀ᶠ x in atTop, ∀ v > 0,
      massFunction μ (x * v) ≤ (a + 1) * (1 + (2 * v) ^ m) * G x := by
  obtain ⟨m, hm⟩ := exists_nat_gt ρ
  have h2 : (2 : ℝ) ^ ρ < 2 ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hm
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((hG.eventually_pos.and
    ((hG.tendsto_div 2 two_pos).eventually_lt_const h2)).and
      (h.eventually_lt_const (lt_add_one a)))
  have ha : 0 < a + 1 := (hX X le_rfl).2.trans_le' <|
    div_nonneg (massFunction_nonneg _ _) (hX X le_rfl).1.1.le
  have hX' (y : ℝ) (hy : max X 1 ≤ y) := hX y (le_of_max_le_left hy)
  refine ⟨m, (eventually_ge_atTop (max X 1)).mono fun x hx v hv ↦ ?_⟩
  exact le_mul_of_doubling (monotone_massFunction μ) ha.le (by positivity)
    (fun y hy ↦ (hX' y hy).1.1) (fun y hy ↦ ((div_lt_iff₀ (hX' y hy).1.1).1 (hX' y hy).2).le)
    (fun y hy ↦ ((div_lt_iff₀ (hX' y hy).1.1).1 (hX' y hy).1.2).le) hx hv

/-- **The Abelian half of Karamata's theorem.** If `G` is regularly varying with index `ρ` and
`μ [0, x] / G x → a` as `x → ∞`, then `∫ e^{-p/x} dμ / G x → a Γ(1 + ρ)`. For `ρ < 0` both limits
are `0`. -/
theorem IsRegularlyVarying.tendsto_laplaceTransform_inv_div (hG : IsRegularlyVarying ρ G)
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ)
    {a : ℝ} (h : Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 a)) :
    Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 (a * Real.Gamma (1 + ρ))) := by
  have : IsLocallyFiniteMeasure μ := Measure.isLocallyFiniteMeasure_of_integrable_of_continuous
    (by fun_prop) (fun p : ℝ≥0 ↦ Real.exp_pos (-(1 * (p : ℝ)))) (hμ 1 one_pos)
  obtain ⟨m, hm⟩ := exists_massFunction_mul_le hG h
  have hlim : a * Real.Gamma (1 + ρ) = ∫ v in Ioi (0 : ℝ), a * v ^ ρ * Real.exp (-v) := by
    rcases lt_or_ge ρ 0 with hρ | hρ
    · simp [eq_zero_of_tendsto_div_of_neg hG hρ (massFunction_nonneg μ)
        ((eventually_ge_atTop 0).mono fun _ hx ↦
          monotone_massFunction μ (le_mul_of_one_le_right hx one_le_two)) h]
    simp_rw [mul_assoc, integral_const_mul]
    rw [Real.Gamma_eq_integral (by linarith)]
    simp [mul_comm]
  rw [hlim]
  have heq : ∀ᶠ x in atTop, ∫ v in Ioi (0 : ℝ), massFunction μ (x * v) * Real.exp (-v) / G x =
      laplaceTransform μ x⁻¹ / G x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [integral_div, laplaceTransform_inv_eq_integral hx (hμ _ (inv_pos.2 hx))]
  refine Tendsto.congr' heq (tendsto_integral_filter_of_dominated_convergence
    (fun v ↦ (a + 1) * (1 + (2 * v) ^ m) * Real.exp (-v)) (.of_forall fun x ↦ ?_) ?_ ?_ ?_)
  · exact ((((measurable_massFunction μ).comp (measurable_const_mul x)).mul
      (by fun_prop)).div_const _).aestronglyMeasurable
  · filter_upwards [hm, hG.eventually_pos] with x hx hGx
    refine (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ ?_
    rw [Real.norm_of_nonneg (div_nonneg
      (mul_nonneg (massFunction_nonneg _ _) (Real.exp_pos _).le) hGx.le), div_le_iff₀ hGx,
      mul_right_comm _ (Real.exp (-v))]
    gcongr
    exact hx v hv
  · have h₁ := Real.GammaIntegral_convergent (s := m + 1) (by positivity)
    have h₀ := Real.GammaIntegral_convergent one_pos
    refine IntegrableOn.congr_fun ((h₀.add (h₁.const_mul (2 ^ m))).const_mul (a + 1))
      (fun v _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, sub_self, Real.rpow_zero, add_sub_cancel_right, Real.rpow_natCast]
    ring
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) ↦ ?_
    have hxv : Tendsto (fun x : ℝ ↦ x * v) atTop atTop := tendsto_id.atTop_mul_const hv
    refine (((h.comp hxv).mul (hG.tendsto_div v hv)).mul_const (Real.exp (-v))).congr' ?_
    filter_upwards [hxv.eventually hG.eventually_pos] with x hx
    simp only [Function.comp_apply, div_mul_div_cancel₀ hx.ne', div_mul_eq_mul_div]

/-! ### The Tauberian half -/

/-- The Laplace transform at `x⁻¹` does not decrease when `x` is doubled. -/
private theorem laplaceTransform_inv_le_mul_two
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) {x : ℝ}
    (hx : 0 < x) : laplaceTransform μ x⁻¹ ≤ laplaceTransform μ (x * 2)⁻¹ := by
  rw [laplaceTransform_apply, laplaceTransform_apply]
  refine integral_mono (hμ _ (by positivity)) (hμ _ (by positivity)) fun p ↦ ?_
  gcongr
  exact le_mul_of_one_le_right hx.le one_le_two

/-- For a negative index the limit of `∫ e^{-p/x} dμ / G x` can only be `0`. -/
private theorem eq_zero_of_tendsto_laplaceTransform_inv_div (hG : IsRegularlyVarying ρ G)
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) (hρ : ρ < 0)
    {c : ℝ} (h : Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 c)) : c = 0 :=
  eq_zero_of_tendsto_div_of_neg (V := fun x ↦ laplaceTransform μ x⁻¹) hG hρ
    (fun _ ↦ laplaceTransform_nonneg μ _)
    ((eventually_gt_atTop 0).mono fun _ hx ↦ laplaceTransform_inv_le_mul_two hμ hx) h

/-- The Tauberian half for a negative index, where both limits are `0`. -/
private theorem tendsto_massFunction_div_of_neg (hG : IsRegularlyVarying ρ G)
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) (hρ : ρ < 0)
    {c : ℝ} (h : Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 (c / Real.Gamma (1 + ρ))) := by
  obtain rfl := eq_zero_of_tendsto_laplaceTransform_inv_div hG hμ hρ h
  rw [zero_div]
  refine squeeze_zero' (hG.eventually_pos.mono fun x hx ↦
    div_nonneg (massFunction_nonneg μ x) hx.le) ?_ (by simpa using h.const_mul (Real.exp 1))
  filter_upwards [hG.eventually_pos, eventually_gt_atTop 0] with x hGx hx
  rw [← mul_div_assoc]
  gcongr
  exact massFunction_le_exp_one_mul_laplaceTransform_inv (hμ _ (inv_pos.2 hx))

/-- **The Tauberian half of Karamata's theorem.** If `G` is regularly varying with index `ρ` and
`∫ e^{-p/x} dμ / G x → c` as `x → ∞`, then `μ [0, x] / G x → c / Γ(1 + ρ)`. For `ρ < 0` both
limits are `0`. -/
theorem IsRegularlyVarying.tendsto_massFunction_div (hG : IsRegularlyVarying ρ G)
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ)
    {c : ℝ} (h : Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 (c / Real.Gamma (1 + ρ))) := by
  have hc : 0 ≤ c := ge_of_tendsto h <| hG.eventually_pos.mono fun x hx ↦
    div_nonneg (laplaceTransform_nonneg μ _) hx.le
  rcases lt_or_ge ρ 0 with hρ | hρ
  · exact tendsto_massFunction_div_of_neg hG hμ hρ h
  obtain ⟨ν, hν, hνm⟩ := exists_measure_massFunction_eq_rpow hρ
  -- the measure `μ` rescaled by `x`, with mass divided by `G x`
  let μ' (x : ℝ) : Measure ℝ≥0 := ENNReal.ofReal (G x)⁻¹ • μ.map (x⁻¹.toNNReal * ·)
  have hμ' {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
      Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) (μ' x) := by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine (integrable_map_measure (by fun_prop) (by fun_prop)).2 ?_
    refine (hμ (t * x⁻¹) (by positivity)).congr (.of_forall fun p ↦ ?_)
    simp [Real.coe_toNNReal _ (inv_pos.2 hx).le, mul_assoc]
  have hlap {t : ℝ} (ht : 0 < t) : Tendsto (fun x ↦ laplaceTransform (μ' x) t) atTop
      (𝓝 (laplaceTransform (ENNReal.ofReal c • ν) t)) := by
    have hxt : Tendsto (fun x : ℝ ↦ x * t⁻¹) atTop atTop :=
      tendsto_id.atTop_mul_const (inv_pos.2 ht)
    have hl := (h.comp hxt).mul (hG.tendsto_div t⁻¹ (inv_pos.2 ht))
    rw [laplaceTransform_smul_measure, ENNReal.toReal_ofReal hc, ← hν.eq_laplaceTransform ht,
      Real.rpow_neg ht.le, ← Real.inv_rpow ht.le]
    refine hl.congr' ?_
    filter_upwards [hxt.eventually hG.eventually_pos, hG.eventually_pos, eventually_gt_atTop 0]
      with x hx₁ hx₂ hx₃
    simp only [Function.comp_apply, div_mul_div_cancel₀ hx₁.ne', mul_inv, inv_inv, μ',
      laplaceTransform_smul_measure, laplaceTransform_map_const_mul,
      ENNReal.toReal_ofReal (inv_pos.2 hx₂).le, Real.coe_toNNReal _ (inv_pos.2 hx₃).le]
    exact div_eq_inv_mul _ _
  have hmassν {v : ℝ} (hv : 0 < v) :
      massFunction (ENNReal.ofReal c • ν) v = c * (v ^ ρ / Real.Gamma (1 + ρ)) := by
    rw [massFunction_smul_measure, hνm v hv, ENNReal.toReal_ofReal hc]
  have hcont : ContinuousAt (massFunction (ENNReal.ofReal c • ν)) 1 := by
    have h₁ : ContinuousAt (fun v : ℝ ↦ c * (v ^ ρ / Real.Gamma (1 + ρ))) 1 := by
      fun_prop (disch := simp)
    exact h₁.congr ((eventually_gt_nhds one_pos).mono fun v hv ↦ (hmassν hv).symm)
  have key := tendsto_massFunction_of_tendsto_laplaceTransform_nat (μ := μ') (l := atTop)
    ((eventually_gt_atTop 0).mono fun x hx ↦ by simpa using hμ' hx one_pos)
    (by simpa using (hν.integrable one_pos).smul_measure ENNReal.ofReal_ne_top)
    (fun k ↦ hlap k.cast_add_one_pos) hcont
  rw [hmassν one_pos, Real.one_rpow, mul_one_div] at key
  refine key.congr' ?_
  filter_upwards [hG.eventually_pos, eventually_gt_atTop 0] with x hx₁ hx₂
  rw [massFunction_smul_measure, massFunction_map_const_mul _ (Real.toNNReal_pos.2 (inv_pos.2 hx₂)),
    Real.coe_toNNReal _ (inv_pos.2 hx₂).le, ENNReal.toReal_ofReal (inv_pos.2 hx₁).le, inv_inv,
    mul_one, div_eq_inv_mul]

/-! ### Karamata's theorem -/

/-- **Karamata's Tauberian theorem**, for a regularly varying comparison function: if `G` is
regularly varying with index `ρ ≥ 0`, then `∫ e^{-p/x} dμ / G x → c` as `x → ∞` if and only if
`μ [0, x] / G x → c / Γ(1 + ρ)`. -/
theorem IsRegularlyVarying.tendsto_laplaceTransform_inv_div_iff (hG : IsRegularlyVarying ρ G)
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) (hρ : 0 ≤ ρ)
    (c : ℝ) : Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 c) ↔
      Tendsto (fun x ↦ massFunction μ x / G x) atTop (𝓝 (c / Real.Gamma (1 + ρ))) := by
  refine ⟨hG.tendsto_massFunction_div hμ, fun h ↦ ?_⟩
  simpa [div_mul_cancel₀ _ (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ρ)).ne'] using
    hG.tendsto_laplaceTransform_inv_div hμ h

/-- **Karamata's Tauberian theorem.** Let `μ` be a measure on `ℝ≥0` whose exponential kernel is
integrable at every positive parameter, let `ρ ≥ 0`, and let `L` be slowly varying, that is
regularly varying with index `0`; `L` need not be measurable. Then
`∫ e^{-sp} dμ / (s ^ (-ρ) L(1/s)) → c` as `s ↓ 0` if and only if
`μ [0, x] / (x ^ ρ L x) → c / Γ(1 + ρ)` as `x → ∞`. -/
theorem tendsto_laplaceTransform_div_iff
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ) (hρ : 0 ≤ ρ)
    {L : ℝ → ℝ} (hL : IsRegularlyVarying 0 L) (c : ℝ) :
    Tendsto (fun s ↦ laplaceTransform μ s / (s ^ (-ρ) * L s⁻¹)) (𝓝[>] 0) (𝓝 c) ↔
      Tendsto (fun x ↦ massFunction μ x / (x ^ ρ * L x)) atTop
        (𝓝 (c / Real.Gamma (1 + ρ))) := by
  have hG : IsRegularlyVarying ρ fun x ↦ x ^ ρ * L x := by
    simpa using (isRegularlyVarying_rpow ρ).mul hL
  rw [← hG.tendsto_laplaceTransform_inv_div_iff hμ hρ, ← inv_atTop₀, ← Filter.map_inv,
    tendsto_map'_iff]
  refine tendsto_congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
  simp [Real.inv_rpow hx.le, Real.rpow_neg hx.le]

/-- If the Laplace transform at `1/x` is asymptotic to `c G x` with `c ≠ 0` and `G` regularly
varying with index `ρ`, then its ratio to the mass function at `x` tends to `Γ(1 + ρ)`. The
hypotheses force `ρ ≥ 0`. -/
theorem IsRegularlyVarying.tendsto_laplaceTransform_inv_div_massFunction
    (hG : IsRegularlyVarying ρ G)
    (hμ : ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * (p : ℝ)))) μ)
    {c : ℝ} (hc : c ≠ 0) (h : Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / G x) atTop (𝓝 c)) :
    Tendsto (fun x ↦ laplaceTransform μ x⁻¹ / massFunction μ x) atTop
      (𝓝 (Real.Gamma (1 + ρ))) := by
  have hρ : 0 ≤ ρ :=
    not_lt.1 fun hρ ↦ hc (eq_zero_of_tendsto_laplaceTransform_inv_div hG hμ hρ h)
  have hΓ := (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + ρ)).ne'
  have h' := h.div (hG.tendsto_massFunction_div hμ h) (div_ne_zero hc hΓ)
  rw [div_div_cancel₀ hc] at h'
  refine h'.congr' (hG.eventually_pos.mono fun x hx ↦ ?_)
  exact div_div_div_cancel_right₀ hx.ne' _ _

end TauCeti
