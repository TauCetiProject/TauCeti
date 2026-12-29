/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Inequalities.Hardy.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Hardy's integral inequalities for derivatives

Hardy's inequalities with power weights (`TauCeti.hardy_rpow_weight_le` and
`TauCeti.hardy_tail_rpow_weight_le`, for `p ≥ 1` and a real `ε`)

* `∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx ≤ (1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx` if `ε < 1 - 1/p`,
* `∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx ≤ (ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx` if `ε > 1 - 1/p`,

give, at `ε = 0` and `ε = 1` and applied to the derivative of a function, the inequalities

* `∫₀^∞ (‖F(x)‖/x)^p dx ≤ (p/(p - 1))^p ∫₀^∞ ‖F'‖^p` for `p > 1` and `F` absolutely continuous on
  every compact subinterval of `(0, ∞)` with `F(x) → 0` as `x → 0⁺`;
* `∫₀^∞ ‖G‖^p ≤ p^p ∫₀^∞ ‖x G'‖^p` for `p ≥ 1` and `G` absolutely continuous on every compact
  subinterval of `(0, ∞)` with `G(x) → 0` as `x → ∞`,

for functions valued in a finite-dimensional real normed space.

## Main results

* `TauCeti.hardy_deriv_le`: Hardy's inequality for a function vanishing at `0⁺` and its derivative.
* `TauCeti.hardy_deriv_tail_le`: the companion inequality for a function vanishing at `∞`.
* `TauCeti.hardy_deriv_Ioi_le`, `TauCeti.hardy_eLpNorm_Ioi_inv_smul_sub_le`: Hardy's inequality
  on a half-line `(b, ∞)` with `b ≥ 0` for the increment `F(x) - F(b)`, in `ℝ≥0∞` and in `Lᵖ`
  form.
* `TauCeti.hardy_deriv_Ioi_sub_left_le`: the inequality on `(b, ∞)`, for any real `b`, with the
  distance `x - b` to the end in place of `x`; it is the limit of
  `TauCeti.hardy_deriv_Ioc_sub_left_le` on `(b, b + n]`, and implies the previous one.
* `TauCeti.hardy_eLpNorm_Ioi_inv_smul_le`: the `Lᵖ` form for `F` itself, with the boundary value
  `F(b)`.

## Method

The fundamental theorem of calculus for absolutely continuous functions gives
`‖F(x)‖ ≤ ∫₀ˣ ‖F'‖` and `‖G(x)‖ ≤ ∫ₓ^∞ ‖G'‖` in the limit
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
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_)
    (hardy_le hp (f := fun t ↦ ‖deriv F t‖ₑ) (aestronglyMeasurable_deriv F _).eNorm)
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
    zero_add, Real.rpow_neg_eq_inv_rpow, inv_inv] at h
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_) (h.trans_eq ?_)
  · gcongr
    exact eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop (fun b hb ↦ hG x b hx hb) hG0
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [eNorm_smul, Real.eNorm_of_nonneg hx.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg hx.le hp0.le, mul_comm]

/-- **Hardy's inequality for the distance to the end of a half-line**: for `p > 1`, `b ∈ ℝ` and
`F` absolutely continuous on every interval `[b, x]`,
`∫_b^∞ (‖F(x) - F(b)‖ / (x - b))^p dx ≤ (p / (p - 1))^p ∫_b^∞ ‖F'(x)‖^p dx`. -/
theorem hardy_deriv_Ioi_sub_left_le {p : ℝ} (hp : 1 < p) {b : ℝ} {F : ℝ → E}
    (hF : ∀ x, b ≤ x → AbsolutelyContinuousOnInterval F b x) :
    ∫⁻ x in Ioi b, (‖F x - F b‖ₑ / ENNReal.ofReal (x - b)) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi b, ‖deriv F x‖ₑ ^ p := by
  -- Monotone convergence over the intervals `(b, b + n]`, on each of which
  -- `TauCeti.hardy_deriv_Ioc_sub_left_le` applies.
  have hU : ⋃ n : ℕ, Ioc b (b + n) = Ioi b :=
    iUnion_Ioc_eq_Ioi_self_iff.2 fun x _ ↦ let ⟨n, hn⟩ := exists_nat_ge (x - b); ⟨n, by linarith⟩
  have hd : Directed (· ⊆ ·) fun n : ℕ ↦ Ioc b (b + n) :=
    Monotone.directed_le fun m n hmn ↦ Ioc_subset_Ioc_right (by gcongr)
  rw [← hU, setLIntegral_iUnion_of_directed _ hd]
  refine iSup_le fun n ↦ (hardy_deriv_Ioc_sub_left_le hp (hF _ (by simp))).trans ?_
  gcongr
  exact subset_iUnion (fun n : ℕ ↦ Ioc b (b + n)) n

/-- **Hardy's inequality on a half-line** (Hardy–Littlewood–Pólya, Theorem 327): for `p > 1`,
`b ≥ 0` and `F` absolutely continuous on every interval `[b, x]`,
`∫_b^∞ (‖F(x) - F(b)‖ / x)^p dx ≤ (p / (p - 1))^p ∫_b^∞ ‖F'(x)‖^p dx`. -/
theorem hardy_deriv_Ioi_le {p : ℝ} (hp : 1 < p) {b : ℝ} (hb : 0 ≤ b) {F : ℝ → E}
    (hF : ∀ x, b ≤ x → AbsolutelyContinuousOnInterval F b x) :
    ∫⁻ x in Ioi b, (‖F x - F b‖ₑ / ENNReal.ofReal x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi b, ‖deriv F x‖ₑ ^ p := by
  refine le_trans (lintegral_mono fun x ↦ ?_) (hardy_deriv_Ioi_sub_left_le hp hF)
  gcongr
  exact sub_le_self x hb

/-- **Hardy's inequality on a half-line, in `Lᵖ` form**: for `1 < p < ∞`, `b ≥ 0` and `F`
absolutely continuous on every interval `[b, x]`,
`‖x ↦ x⁻¹ • (F(x) - F(b))‖_{Lᵖ(b, ∞)} ≤ p / (p - 1) ‖F'‖_{Lᵖ(b, ∞)}`. -/
theorem hardy_eLpNorm_Ioi_inv_smul_sub_le {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {b : ℝ}
    (hb : 0 ≤ b) {F : ℝ → E} (hF : ∀ x, b ≤ x → AbsolutelyContinuousOnInterval F b x) :
    eLpNorm (fun x ↦ x⁻¹ • (F x - F b)) p (volume.restrict (Ioi b)) ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
        eLpNorm (deriv F) p (volume.restrict (Ioi b)) := by
  have hp₁ : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp
  have hp₀ : 0 < p.toReal := zero_lt_one.trans hp₁
  have hpne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hFc := (continuousOn_Ici_of_absolutelyContinuousOnInterval hF).mono Ioi_subset_Ici_self
  have hm : AEStronglyMeasurable (fun x ↦ x⁻¹ • (F x - F b)) (volume.restrict (Ioi b)) :=
    ((continuousOn_inv₀.mono (show Ioi b ⊆ {0}ᶜ from fun x (hx : b < x) ↦
      mem_compl_singleton_iff.2 (hb.trans_lt hx).ne')).smul
      (hFc.sub continuousOn_const)).aestronglyMeasurable measurableSet_Ioi
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne hp' hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne hp' (aestronglyMeasurable_deriv F _)]
  have hL : ∫⁻ x in Ioi b, ‖x⁻¹ • (F x - F b)‖ₑ ^ p.toReal =
      ∫⁻ x in Ioi b, (‖F x - F b‖ₑ / ENNReal.ofReal x) ^ p.toReal := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : b < x) ↦ ?_
    have hx₀ : 0 < x := hb.trans_lt hx
    rw [eNorm_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 hx₀.le), ENNReal.ofReal_inv_of_pos hx₀,
      mul_comm, div_eq_mul_inv]
  rw [hL]
  calc (∫⁻ x in Ioi b, (‖F x - F b‖ₑ / ENNReal.ofReal x) ^ p.toReal) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal ((p.toReal / (p.toReal - 1)) ^ p.toReal) *
          ∫⁻ x in Ioi b, ‖deriv F x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (hardy_deriv_Ioi_le hp₁ hb hF) (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]

/-- **Hardy's inequality on a half-line with a boundary value**: for `1 < p < ∞`, `b ≥ 0` and `F`
absolutely continuous on every interval `[b, x]`,
`‖x ↦ x⁻¹ • F(x)‖_{Lᵖ(b, ∞)} ≤ ‖F(b)‖ ‖x ↦ x⁻¹‖_{Lᵖ(b, ∞)} + p / (p - 1) ‖F'‖_{Lᵖ(b, ∞)}`. For
`b > 0` the factor `‖x ↦ x⁻¹‖_{Lᵖ(b, ∞)}` is finite. -/
theorem hardy_eLpNorm_Ioi_inv_smul_le {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {b : ℝ}
    (hb : 0 ≤ b) {F : ℝ → E} (hF : ∀ x, b ≤ x → AbsolutelyContinuousOnInterval F b x) :
    eLpNorm (fun x ↦ x⁻¹ • F x) p (volume.restrict (Ioi b)) ≤
      ‖F b‖ₑ * eLpNorm (fun x : ℝ ↦ x⁻¹) p (volume.restrict (Ioi b)) +
        ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
          eLpNorm (deriv F) p (volume.restrict (Ioi b)) := by
  have hsplit : (fun x ↦ x⁻¹ • F x) = (fun x ↦ x⁻¹ • F b) + fun x ↦ x⁻¹ • (F x - F b) := by
    ext x
    simp [← smul_add]
  rw [hsplit]
  refine (eLpNorm_add_le hp.le).trans
    (add_le_add ?_ (hardy_eLpNorm_Ioi_inv_smul_sub_le hp hp' hb hF))
  rw [← ofReal_norm]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x : ℝ ↦ x⁻¹ • F b)
    (measurable_inv.aestronglyMeasurable.smul aestronglyMeasurable_const)
    (Eventually.of_forall fun x ↦ by rw [norm_smul, mul_comm]) p

end Deriv

end TauCeti
