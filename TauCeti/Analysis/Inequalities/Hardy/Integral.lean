/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Hardy's integral inequalities with power weights

For `p ≥ 1`, a real `ε` and every almost everywhere measurable `f : ℝ → ℝ≥0∞` on `(0, ∞)`:

* if `ε < 1 - 1/p`,
  `∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx ≤ (1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx`;
* if `ε > 1 - 1/p`,
  `∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx ≤ (ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx`.

The case `ε = 0` of the first is Hardy's integral inequality
`∫₀^∞ (F/x)^p ≤ (p/(p - 1))^p ∫₀^∞ f^p` for `F(x) = ∫₀ˣ f`, and the case `ε = 1` of the second is
`∫₀^∞ (∫ₓ^∞ f)^p ≤ p^p ∫₀^∞ (x f)^p`. The values are in `ℝ≥0∞`, so no integrability hypothesis is
needed. Applied to the derivative of a function, they give the inequalities

* `∫₀^∞ (‖F(x)‖/x)^p dx ≤ (p/(p - 1))^p ∫₀^∞ ‖F'‖^p` for `p > 1` and `F` absolutely continuous on
  every compact subinterval of `(0, ∞)` with `F(x) → 0` as `x → 0⁺`;
* `∫₀^∞ ‖G‖^p ≤ p^p ∫₀^∞ ‖x G'‖^p` for `p ≥ 1` and `G` absolutely continuous on every compact
  subinterval of `(0, ∞)` with `G(x) → 0` as `x → ∞`,

for functions valued in a finite-dimensional real normed space.

## Main results

* `TauCeti.hardy_rpow_weight_le`: Hardy's inequality with a power weight.
* `TauCeti.hardy_tail_rpow_weight_le`: its tail form.
* `TauCeti.hardy_deriv_le`: Hardy's inequality for a function vanishing at `0⁺` and its derivative.
* `TauCeti.hardy_deriv_tail_le`: the companion inequality for a function vanishing at `∞`.

## Method

Both weighted inequalities are the case `q = p` of the weighted Hardy inequalities in
`L^q(dt / t)` (`TauCeti.eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le` with `θ = 1 - 1/p - ε` and
`TauCeti.eLpNorm_rpow_mul_setLIntegral_Ici_le` with `θ = ε - 1 + 1/p`), raised to the power `p`,
with `dt / t` rewritten as `t⁻¹ dt` on `(0, ∞)` (`TauCeti.lintegral_multHaar_eq_setLIntegral`).
For the inequalities with derivatives, the fundamental theorem of calculus for absolutely
continuous functions gives `‖F(x)‖ ≤ ∫₀ˣ ‖F'‖` and `‖G(x)‖ ≤ ∫ₓ^∞ ‖G'‖` in the limit
(`TauCeti.eNorm_le_lintegral_Ioc_deriv_of_tendsto_nhdsGT` and
`TauCeti.eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop`), and the weighted inequalities with
`ε = 0` and `ε = 1` conclude.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorems 327, 328 and 330, pp. 240–246.
* A. A. Balinsky, W. D. Evans and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Universitext, Springer, 2015, Theorem 1.2.1, p. 3, and Corollary 1.2.2, p. 5.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

/-- A bound between `L^p(dt / t)` seminorms, raised to the power `p`, as a bound between
weighted integrals over `(0, ∞)`. -/
private theorem setLIntegral_rpow_le_of_eLpNorm_multHaar_le {p : ℝ} (hp : 0 < p)
    {g h : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (H : eLpNorm g (ENNReal.ofReal p) multHaar ≤ c * eLpNorm h (ENNReal.ofReal p) multHaar)
    (hg : AEStronglyMeasurable g multHaar) (hh : AEStronglyMeasurable h multHaar) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal t⁻¹ * g t ^ p ≤
      c ^ p * ∫⁻ t in Ioi 0, ENNReal.ofReal t⁻¹ * h t ^ p := by
  have key {u : ℝ → ℝ≥0∞} (hu : AEStronglyMeasurable u multHaar) :
      eLpNorm u (ENNReal.ofReal p) multHaar ^ p = ∫⁻ t in Ioi 0, ENNReal.ofReal t⁻¹ * u t ^ p := by
    rw [← lintegral_multHaar_eq_setLIntegral]
    simpa [ENNReal.ofReal, hp.le] using
      eLpNorm_nnreal_pow_eq_lintegral (p := p.toNNReal) (by simpa using hp) hu
  rw [← key hg, ← key hh, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact ENNReal.rpow_le_rpow H hp.le

/-- The weight `t⁻¹ (t^a)^p` of `dt / t` at a point `t > 0`, as the single power `t^b` with
`b = a p - 1`. -/
private theorem ofReal_inv_mul_rpow_ofReal_rpow_mul {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 0 ≤ p)
    {a b : ℝ} (hab : a * p - 1 = b) (F : ℝ≥0∞) :
    ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (t ^ a) * F) ^ p = F ^ p * ENNReal.ofReal (t ^ b) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
    ← Real.rpow_mul ht.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_neg_one, ← Real.rpow_add ht, mul_comm, ← hab, neg_add_eq_sub]

/-- A bound `‖t^a g(t)‖_{L^p(dt / t)} ≤ c⁻¹ ‖t^b f(t)‖_{L^p(dt / t)}` as the bound
`∫₀^∞ g^p x^α dx ≤ c^(-p) ∫₀^∞ f^p x^β dx` with `α = a p - 1` and `β = b p - 1`. -/
private theorem setLIntegral_rpow_weight_le_of_eLpNorm_multHaar_le {p c a b α β : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hα : a * p - 1 = α) (hβ : b * p - 1 = β) {g f : ℝ → ℝ≥0∞}
    (hg : Measurable g) (hf : AEMeasurable f multHaar)
    (H : eLpNorm (fun t ↦ ENNReal.ofReal (t ^ a) * g t) (ENNReal.ofReal p) multHaar ≤
      ENNReal.ofReal c⁻¹ *
        eLpNorm (fun t ↦ ENNReal.ofReal (t ^ b) * f t) (ENNReal.ofReal p) multHaar) :
    ∫⁻ x in Ioi 0, g x ^ p * ENNReal.ofReal (x ^ α) ≤
      ENNReal.ofReal (c ^ (-p)) * ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ β) := by
  have h := setLIntegral_rpow_le_of_eLpNorm_multHaar_le hp H
    ((measurable_id.pow_const _).ennreal_ofReal.mul hg).aestronglyMeasurable
    ((measurable_id.pow_const _).ennreal_ofReal.aemeasurable.mul hf).aestronglyMeasurable
  rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hc.le) hp.le, Real.inv_rpow hc.le,
    ← Real.rpow_neg hc.le] at h
  refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_)
    (h.trans_eq (congr_arg _ (setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_)))
  · exact (ofReal_inv_mul_rpow_ofReal_rpow_mul hx hp.le hα _).symm
  · exact ofReal_inv_mul_rpow_ofReal_rpow_mul hx hp.le hβ _

/-- **Hardy's inequality with a power weight** (Hardy–Littlewood–Pólya, Theorem 330;
Balinsky–Evans–Lewis, Theorem 1.2.1, (1.2.1)): for `p ≥ 1` and `ε < 1 - 1/p`,
`∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx ≤ (1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx`. -/
theorem hardy_rpow_weight_le {p ε : ℝ} (hp : 1 ≤ p) (hε : ε < 1 - p⁻¹) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, (∫⁻ t in Ioc 0 x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) ≤
      ENNReal.ofReal ((1 - p⁻¹ - ε) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc : 0 < 1 - p⁻¹ - ε := by linarith
  have hmono : Monotone fun t ↦ ∫⁻ s in Ioc 0 t, f s :=
    fun _ _ hst ↦ lintegral_mono_set (Ioc_subset_Ioc_right hst)
  exact setLIntegral_rpow_weight_le_of_eLpNorm_multHaar_le hp0 hc (by field_simp; ring)
    (by field_simp; ring) hmono.measurable (hf.mono_ac multHaar_absolutelyContinuous_volume_Ioi)
    (eLpNorm_rpow_neg_mul_setLIntegral_Ioc_le hc (ENNReal.one_le_ofReal.2 hp) hf)

/-- **The tail form of Hardy's inequality with a power weight** (Balinsky–Evans–Lewis,
Theorem 1.2.1, (1.2.2); Hardy–Littlewood–Pólya, Theorem 330): for `p ≥ 1` and `ε > 1 - 1/p`,
`∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx ≤ (ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx`. -/
theorem hardy_tail_rpow_weight_le {p ε : ℝ} (hp : 1 ≤ p) (hε : 1 - p⁻¹ < ε) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, (∫⁻ t in Ici x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) ≤
      ENNReal.ofReal ((ε - 1 + p⁻¹) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc : 0 < ε - 1 + p⁻¹ := by linarith
  have hanti : Antitone fun t ↦ ∫⁻ s in Ici t, f s :=
    fun _ _ hst ↦ lintegral_mono_set (Ici_subset_Ici.2 hst)
  exact setLIntegral_rpow_weight_le_of_eLpNorm_multHaar_le hp0 hc (by field_simp; ring)
    (by field_simp; ring) hanti.measurable (hf.mono_ac multHaar_absolutelyContinuous_volume_Ioi)
    (eLpNorm_rpow_mul_setLIntegral_Ici_le hc (ENNReal.one_le_ofReal.2 hp) hf)

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Hardy's inequality for a function vanishing at `0⁺`** (Balinsky–Evans–Lewis,
Corollary 1.2.2, (1.2.4); Hardy–Littlewood–Pólya, Theorem 327): for `p > 1` and `F` absolutely
continuous on every compact subinterval of `(0, ∞)` with `F(x) → 0` as `x → 0⁺`,
`∫₀^∞ (‖F(x)‖ / x)^p dx ≤ (p / (p - 1))^p ∫₀^∞ ‖F'(x)‖^p dx`. -/
theorem hardy_deriv_le {p : ℝ} (hp : 1 < p) {F : ℝ → E}
    (hF : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval F a b)
    (hF0 : Tendsto F (𝓝[>] 0) (𝓝 0)) :
    ∫⁻ x in Ioi 0, (‖F x‖ₑ / ENNReal.ofReal x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi 0, ‖deriv F x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h := hardy_rpow_weight_le hp.le (ε := 0) (by linarith [inv_lt_one_of_one_lt₀ hp])
    (f := fun t ↦ ‖deriv F t‖ₑ) (aestronglyMeasurable_deriv F _).eNorm
  have hc : (1 - p⁻¹ - 0) ^ (-p) = (p / (p - 1)) ^ p := by
    have h1 : 0 < 1 - p⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hp]
    rw [sub_zero, Real.rpow_neg h1.le, ← Real.inv_rpow h1.le]
    congr 1
    field_simp
  simp only [hc, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at h
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_) h
  rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv, ENNReal.ofReal_rpow_of_pos hx,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← Real.rpow_neg hx.le,
    show p * (0 - 1) = -p by ring]
  gcongr
  exact eNorm_le_lintegral_Ioc_deriv_of_tendsto_nhdsGT hx (fun a ha ↦ hF a x ha.1 ha.2.le) hF0

/-- **Hardy's inequality for a function vanishing at `∞`** (Balinsky–Evans–Lewis,
Corollary 1.2.2, (1.2.5); Hardy–Littlewood–Pólya, Theorem 328): for `p ≥ 1` and `G` absolutely
continuous on every compact subinterval of `(0, ∞)` with `G(x) → 0` as `x → ∞`,
`∫₀^∞ ‖G(x)‖^p dx ≤ p^p ∫₀^∞ ‖x G'(x)‖^p dx`. -/
theorem hardy_deriv_tail_le {p : ℝ} (hp : 1 ≤ p) {G : ℝ → E}
    (hG : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval G a b)
    (hG0 : Tendsto G atTop (𝓝 0)) :
    ∫⁻ x in Ioi 0, ‖G x‖ₑ ^ p ≤ ENNReal.ofReal (p ^ p) * ∫⁻ x in Ioi 0, ‖x • deriv G x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h := hardy_tail_rpow_weight_le hp (ε := 1) (by linarith [inv_pos.2 hp0])
    (f := fun t ↦ ‖deriv G t‖ₑ) (aestronglyMeasurable_deriv G _).eNorm
  simp only [sub_self, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, one_mul,
    zero_add, Real.rpow_neg (inv_nonneg.2 hp0.le), Real.inv_rpow hp0.le, inv_inv] at h
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_) (h.trans_eq ?_)
  · gcongr
    exact eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop (fun b hb ↦ hG x b hx hb) hG0
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [eNorm_smul, Real.eNorm_of_nonneg hx.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hx.le hp0.le, mul_comm]

end Deriv

end TauCeti
