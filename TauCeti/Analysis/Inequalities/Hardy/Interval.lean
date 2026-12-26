/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Rpow
import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Hardy's inequality on a bounded interval

For `p > 1`, `a ∈ ℝ` and a function `F` absolutely continuous on `[0, a]` with `F(0) = 0`,
valued in a finite-dimensional real normed space,

`∫₀^a (‖F(x)‖ / x)^p dx ≤ (p / (p - 1))^p ∫₀^a ‖F'(x)‖^p dx`,

and the constant `(p / (p - 1))^p` is best possible. At `p = 2` this is the bound
`∫₀^a f(ρ)² ρ⁻² dρ ≤ 4 ∫₀^a f'(ρ)² dρ` for real `f`, which bounds the singular weight `ρ⁻²`
near the end of an interval where a function vanishes. Integrated along rays it is the
one-dimensional ingredient of the bound of `∫_B |w(y)|² (1 - |y|)⁻² dy` by the Dirichlet energy
for `w` vanishing on the boundary of a ball (Brezis–Marcus), in the form used by Kenig and Merle.

Unlike `TauCeti.hardy_deriv_le` on `(0, ∞)`, only absolute continuity on the closed interval
`[0, a]` is assumed, and both sides are integrals over `(0, a]`.

## Main results

* `TauCeti.hardy_deriv_Ioc_le`: Hardy's inequality on `(0, a]`, in `ℝ≥0∞`;
  `TauCeti.hardy_deriv_Ioc_sub_le` is the same on `(b, a]` with `b ≥ 0` for the increment
  `F(x) - F(b)`.
* `TauCeti.hardy_integrableOn_Ioc_div_sq` and `TauCeti.hardy_setIntegral_Ioc_div_sq_le`: for
  real `f` with `f'²` integrable on `(0, a]`, the function `(f(x) / x)²` is integrable there and
  `∫₀^a (f(x) / x)² dx ≤ 4 ∫₀^a f'(x)² dx`.
* `TauCeti.hardy_deriv_Ioc_sharp` and `TauCeti.isLeast_hardy_deriv_Ioc_constant`: the constant is
  best possible for every `a > 0`, as shown by `F(x) = x^β` with `β ↓ 1 - 1/p`.

* `TauCeti.exists_sq_mul_one_sub_rpow_le` bounds growth at an endpoint where the function need
  not vanish, given a weighted `L²` bound on its derivative.

## Method

The fundamental theorem of calculus for absolutely continuous functions gives
`‖F(x)‖ ≤ ∫₀ˣ ‖F'‖` for `0 < x ≤ a`, and Hardy's inequality
`TauCeti.hardy_le` (the case `ε = 0` of `TauCeti.hardy_rpow_weight_le`), applied to `‖F'‖` cut
off outside `(0, a]`, concludes.
For `F(x) = x^β` with `β > 1 - 1/p`, both sides are multiples of `∫₀^a x^((β - 1)p) dx`, with
ratio `β^(-p) → (p / (p - 1))^p`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorems 327 and 330, pp. 240–245.
* H. Brezis and M. Marcus, *Hardy's inequalities revisited*, Ann. Scuola Norm. Sup. Pisa Cl. Sci.
  (4) 25 (1997), 217–237.
* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical focusing non-linear wave equation*, Acta Math. 201 (2008), 147–212,
  Lemma 6.1 ii).
-/

public section

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace TauCeti

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Hardy's inequality on a bounded interval for an increment** (Hardy–Littlewood–Pólya,
Theorem 327): for `p > 1`, `b ≥ 0` and `F` absolutely continuous on `[b, a]`,
`∫_b^a (‖F(x) - F(b)‖ / x)^p dx ≤ (p / (p - 1))^p ∫_b^a ‖F'(x)‖^p dx`. -/
theorem hardy_deriv_Ioc_sub_le {p : ℝ} (hp : 1 < p) {a b : ℝ} (hb : 0 ≤ b) {F : ℝ → E}
    (hF : AbsolutelyContinuousOnInterval F b a) :
    ∫⁻ x in Ioc b a, (‖F x - F b‖ₑ / ENNReal.ofReal x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioc b a, ‖deriv F x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  -- Hardy's inequality on `(0, ∞)` for `‖F'‖` cut off outside `(b, a]`.
  set g : ℝ → ℝ≥0∞ := (Ioc b a).indicator fun t ↦ ‖deriv F t‖ₑ with hg
  have h := hardy_le hp (f := g)
    ((aestronglyMeasurable_deriv F _).eNorm.indicator measurableSet_Ioc)
  have hgp : (fun x ↦ g x ^ p) = (Ioc b a).indicator fun x ↦ ‖deriv F x‖ₑ ^ p := by
    ext x
    by_cases hx : x ∈ Ioc b a <;> simp [hg, hx, ENNReal.zero_rpow_of_pos hp0]
  have hsub : Ioc b a ⊆ Ioi 0 := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hb)
  rw [hgp, setLIntegral_indicator measurableSet_Ioc, inter_eq_left.2 hsub] at h
  refine le_trans ?_ ((lintegral_mono_set hsub).trans h)
  refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
  -- On `(b, a]`, `‖F x - F b‖ ≤ ∫_b^x ‖F'‖`, and `∫_b^x ‖F'‖ = ∫_b^x g ≤ ∫_0^x g`.
  have hFx : ‖F x - F b‖ₑ ≤ ∫⁻ t in Ioc 0 x, g t := by
    have h' := (hF.mono (uIcc_subset_uIcc_left (Ioc_subset_Icc_self.trans Icc_subset_uIcc
      hx))).eNorm_sub_le_lintegral_deriv
    rw [uIcc_of_le hx.1.le, ← restrict_Ioc_eq_restrict_Icc] at h'
    refine h'.trans (le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_)
      (lintegral_mono_set (Ioc_subset_Ioc_left hb)))
    rw [hg, indicator_of_mem (Ioc_subset_Ioc_right hx.2 ht)]
  gcongr

/-- **Hardy's inequality on a bounded interval** (Hardy–Littlewood–Pólya, Theorem 327): for
`p > 1` and `F` absolutely continuous on `[0, a]` with `F(0) = 0`,
`∫₀^a (‖F(x)‖ / x)^p dx ≤ (p / (p - 1))^p ∫₀^a ‖F'(x)‖^p dx`. -/
theorem hardy_deriv_Ioc_le {p : ℝ} (hp : 1 < p) {a : ℝ} {F : ℝ → E}
    (hF : AbsolutelyContinuousOnInterval F 0 a) (hF0 : F 0 = 0) :
    ∫⁻ x in Ioc 0 a, (‖F x‖ₑ / ENNReal.ofReal x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioc 0 a, ‖deriv F x‖ₑ ^ p := by
  simpa only [hF0, sub_zero] using hardy_deriv_Ioc_sub_le hp le_rfl hF

end Deriv

/-- The case `p = 2` of `TauCeti.hardy_deriv_Ioc_le` for a real function, with the integrands
written through `ENNReal.ofReal`. -/
private theorem hardy_lintegral_Ioc_div_sq_le {a : ℝ} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 a) (hf0 : f 0 = 0) :
    ∫⁻ x in Ioc 0 a, ENNReal.ofReal ((f x / x) ^ 2) ≤
      4 * ∫⁻ x in Ioc 0 a, ENNReal.ofReal (deriv f x ^ 2) := by
  have h : ∫⁻ x in Ioc 0 a, (‖f x‖ₑ / ENNReal.ofReal x) ^ 2 ≤
      4 * ∫⁻ x in Ioc 0 a, ‖deriv f x‖ₑ ^ 2 := by
    have h4 : ENNReal.ofReal ((2 / (2 - 1)) ^ (2 : ℝ)) = 4 := by norm_num
    simpa only [h4, ENNReal.rpow_two] using hardy_deriv_Ioc_le one_lt_two hf hf0
  refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_)
    (h.trans_eq (congrArg _ (setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_)))
  · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_div_of_pos hx.1,
      ← ENNReal.ofReal_pow (div_nonneg (abs_nonneg _) hx.1.le), div_pow, div_pow,
      sq_abs]
  · rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- For real `f` absolutely continuous on `[0, a]` with `f(0) = 0` and `f'²` integrable on
`(0, a]`, the function `(f(x) / x)²` is integrable on `(0, a]`. -/
theorem hardy_integrableOn_Ioc_div_sq {a : ℝ} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 a) (hf0 : f 0 = 0)
    (hf' : IntegrableOn (fun x ↦ deriv f x ^ 2) (Ioc 0 a)) :
    IntegrableOn (fun x ↦ (f x / x) ^ 2) (Ioc 0 a) := by
  have hcont : ContinuousOn (fun x ↦ (f x / x) ^ 2) (Ioc 0 a) :=
    ((hf.continuousOn.mono (Ioc_subset_Icc_self.trans Icc_subset_uIcc)).div continuousOn_id
      fun x hx ↦ hx.1.ne').pow 2
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ioc, ?_⟩
  have hfin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg _)).1
    hf'.hasFiniteIntegral
  refine (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg _)).2 ?_
  exact (hardy_lintegral_Ioc_div_sq_le hf hf0).trans_lt (ENNReal.mul_lt_top (by simp) hfin)

/-- **Hardy's inequality on a bounded interval with the constant `4`**: for real `f` absolutely
continuous on `[0, a]` with `f(0) = 0` and `f'²` integrable on `(0, a]`,
`∫₀^a (f(x) / x)² dx ≤ 4 ∫₀^a f'(x)² dx`. -/
theorem hardy_setIntegral_Ioc_div_sq_le {a : ℝ} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 a) (hf0 : f 0 = 0)
    (hf' : IntegrableOn (fun x ↦ deriv f x ^ 2) (Ioc 0 a)) :
    ∫ x in Ioc 0 a, (f x / x) ^ 2 ≤ 4 * ∫ x in Ioc 0 a, deriv f x ^ 2 := by
  have hfin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ sq_nonneg _)).1
    hf'.hasFiniteIntegral
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _)
      (hardy_integrableOn_Ioc_div_sq hf hf0 hf').aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _)
      hf'.aestronglyMeasurable, ← ENNReal.toReal_ofNat 4, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top (by simp) hfin).ne
    (hardy_lintegral_Ioc_div_sq_le hf hf0)

/-- For `F(x) = x^β` with `β > 0` and `r = (β - 1) p > -1`, both sides of Hardy's inequality on
`(0, a]` are multiples of `I = ∫₀^a x^r dx ∈ (0, ∞)`: the right integral is `β^p I` and the left
one is `I`. -/
private theorem exists_lintegral_Ioc_rpow_hardy {p β a : ℝ} (hp0 : 0 < p) (hβ0 : 0 < β)
    (hr : -1 < (β - 1) * p) (ha : 0 < a) :
    ∃ I : ℝ≥0∞, I ≠ 0 ∧ I ≠ ⊤ ∧
      ∫⁻ x in Ioc 0 a, ‖deriv (fun x : ℝ ↦ x ^ β) x‖ₑ ^ p = ENNReal.ofReal (β ^ p) * I ∧
      ∫⁻ x in Ioc 0 a, (‖x ^ β‖ₑ / ENNReal.ofReal x) ^ p = I := by
  set r : ℝ := (β - 1) * p
  have hI : ∫⁻ x in Ioc 0 a, ENNReal.ofReal (x ^ r) = ENNReal.ofReal (a ^ (r + 1) / (r + 1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le ha.le,
      integral_rpow (.inl hr), Real.zero_rpow (by linarith), sub_zero]
    · exact (intervalIntegral.intervalIntegrable_rpow' hr).1
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ Real.rpow_nonneg hx.1.le _
  have hderiv : ∀ x ∈ Ioc 0 a, ‖deriv (fun x : ℝ ↦ x ^ β) x‖ₑ ^ p =
      ENNReal.ofReal (β ^ p) * ENNReal.ofReal (x ^ r) := fun x hx ↦ by
    have hx0 := hx.1
    rw [Real.deriv_rpow_const, Real.eNorm_eq_ofReal (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le, ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow hβ0.le (by positivity), ← Real.rpow_mul hx0.le]
  have hval : ∀ x ∈ Ioc 0 a, (‖x ^ β‖ₑ / ENNReal.ofReal x) ^ p = ENNReal.ofReal (x ^ r) :=
    fun x hx ↦ by
      have hx0 := hx.1
      rw [Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_div_of_pos hx0,
        ← Real.rpow_sub_one hx0.ne', ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
        ← Real.rpow_mul hx0.le]
  refine ⟨ENNReal.ofReal (a ^ (r + 1) / (r + 1)),
    (ENNReal.ofReal_pos.2 (div_pos (Real.rpow_pos_of_pos ha _) (by linarith))).ne',
    ENNReal.ofReal_ne_top, ?_, ?_⟩
  · rw [setLIntegral_congr_fun measurableSet_Ioc hderiv,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI]
  · rw [setLIntegral_congr_fun measurableSet_Ioc hval, hI]

/-- **The constant in Hardy's inequality on a bounded interval is best possible.** For `p > 1`,
`a > 0` and every `c < (p / (p - 1))^p` there is a real `F`, absolutely continuous on `[0, a]` with
`F(0) = 0` and `∫₀^a |F'|^p < ∞`, such that `c ∫₀^a |F'|^p < ∫₀^a (|F(x)| / x)^p dx`. -/
theorem hardy_deriv_Ioc_sharp {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : 0 < a) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal ((p / (p - 1)) ^ p)) :
    ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F 0 a ∧ F 0 = 0 ∧
      ∫⁻ x in Ioc 0 a, ‖deriv F x‖ₑ ^ p ≠ ⊤ ∧
      c * ∫⁻ x in Ioc 0 a, ‖deriv F x‖ₑ ^ p <
        ∫⁻ x in Ioc 0 a, (‖F x‖ₑ / ENNReal.ofReal x) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set β₀ : ℝ := 1 - p⁻¹ with hβ₀_def
  have hβ₀ : 0 < β₀ := sub_pos.2 (inv_lt_one_of_one_lt₀ hp)
  -- The test function `x ^ β` has ratio `β ^ (-p)`, close to `(p / (p - 1)) ^ p` for `β ↓ β₀`.
  have hcβ₀ : c.toReal * β₀ ^ p < 1 := by
    have hK : p / (p - 1) * β₀ = 1 := by
      rw [hβ₀_def]; field_simp [(sub_pos.2 hp).ne']
    calc c.toReal * β₀ ^ p < (p / (p - 1)) ^ p * β₀ ^ p :=
          mul_lt_mul_of_pos_right (ENNReal.toReal_lt_of_lt_ofReal hc) (Real.rpow_pos_of_pos hβ₀ p)
      _ = 1 := by
          rw [← Real.mul_rpow (div_pos hp0 (sub_pos.2 hp)).le hβ₀.le, hK, Real.one_rpow]
  have hev : ∀ᶠ β in 𝓝[>] β₀, c.toReal * β ^ p < 1 ∧ β₀ < β :=
    (eventually_nhdsWithin_of_eventually_nhds (((continuous_const.mul
      (Real.continuous_rpow_const hp0.le)).tendsto β₀).eventually (gt_mem_nhds hcβ₀))).and
      self_mem_nhdsWithin
  obtain ⟨β, hcβ, hβ⟩ := hev.exists
  have hβ0 : 0 < β := hβ₀.trans hβ
  have hr : -1 < (β - 1) * p := by
    have hβ₀p : (β₀ - 1) * p = -1 := by rw [hβ₀_def]; field_simp; ring
    exact hβ₀p ▸ mul_lt_mul_of_pos_right (sub_lt_sub_right hβ 1) hp0
  obtain ⟨I, hI0, hItop, hR, hL⟩ := exists_lintegral_Ioc_rpow_hardy hp0 hβ0 hr ha
  refine ⟨fun x ↦ x ^ β, Real.absolutelyContinuousOnInterval_rpow_const (.inl hβ0.le),
    Real.zero_rpow hβ0.ne', hR ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hItop, ?_⟩
  rw [hR, hL, ← mul_assoc]
  have hc' : c * ENNReal.ofReal (β ^ p) < 1 := by
    rw [← ENNReal.ofReal_toReal hc.ne_top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_lt_one.2 hcβ
  simpa using ENNReal.mul_lt_mul_left hI0 hItop hc'

/-- **The best constant in Hardy's inequality on a bounded interval.** For `p > 1` and `a > 0`,
`(p / (p - 1))^p` is the least `C ∈ [0, ∞]` such that
`∫₀^a (|F(x)| / x)^p dx ≤ C ∫₀^a |F'|^p` for every real `F` absolutely continuous on `[0, a]` with
`F(0) = 0`. -/
theorem isLeast_hardy_deriv_Ioc_constant {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : 0 < a) :
    IsLeast {C : ℝ≥0∞ | ∀ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F 0 a → F 0 = 0 →
      ∫⁻ x in Ioc 0 a, (‖F x‖ₑ / ENNReal.ofReal x) ^ p ≤
        C * ∫⁻ x in Ioc 0 a, ‖deriv F x‖ₑ ^ p} (ENNReal.ofReal ((p / (p - 1)) ^ p)) := by
  refine ⟨fun F hF hF0 ↦ hardy_deriv_Ioc_le hp hF hF0, fun C hC ↦ le_of_not_gt fun hlt ↦ ?_⟩
  obtain ⟨F, hF, hF0, -, hFlt⟩ := hardy_deriv_Ioc_sharp hp ha hlt
  exact (hC F hF hF0).not_gt hFlt

open Real in
/-- Let `G` have derivative `G'` on `[0, 1)`.
If `G' ^ 2 * (1 - t) ^ (σ + 1)` has an integrable majorant on `(0, 1)` and `0 < σ`, then
`G ^ 2 * (1 - t) ^ σ` is bounded on `[0, 1)`. -/
theorem exists_sq_mul_one_sub_rpow_le {σ : ℝ} (hσ : 0 < σ) {G G' φ : ℝ → ℝ}
    (hG : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt G (G' t) t) (hφ : IntegrableOn φ (Ioo 0 1))
    (hle : ∀ t ∈ Ioo (0 : ℝ) 1, G' t ^ 2 * (1 - t) ^ (σ + 1) ≤ φ t) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ Ico (0 : ℝ) 1, G x ^ 2 * (1 - x) ^ σ ≤ M := by
  have hφ0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ φ t := fun t ht ↦
    (mul_nonneg (sq_nonneg _) (rpow_nonneg (by linarith [ht.2]) _)).trans (hle t ht)
  refine ⟨G 0 ^ 2 + σ⁻¹ * ∫ t in Ioo 0 1, φ t, add_nonneg (sq_nonneg _)
    (mul_nonneg (inv_nonneg.2 hσ.le) (setIntegral_nonneg measurableSet_Ioo hφ0)), fun x hx ↦ ?_⟩
  have hsub : Ioo 0 x ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hx.2.le
  have hder (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : HasDerivAt (fun t ↦ G t ^ 2 * (1 - t) ^ σ)
      (2 * G t * G' t * (1 - t) ^ σ - G t ^ 2 * (σ * (1 - t) ^ (σ - 1))) t := by
    have h := ((hG t ht).pow 2).mul
      (((hasDerivAt_id t).const_sub 1).rpow_const (p := σ) (.inl (sub_pos.2 ht.2).ne'))
    refine h.congr_deriv ?_
    simp only [id, Pi.pow_apply]
    push_cast
    ring
  have hint : IntegrableOn (fun t ↦ σ⁻¹ * φ t) (Icc 0 x) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).2 ((hφ.mono_set hsub).const_mul _)
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hx.1
    (fun t ht ↦ (hder t ⟨ht.1, ht.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hder t ⟨ht.1.le, ht.2.trans hx.2⟩).hasDerivWithinAt) hint fun t ht ↦ ?_
  · rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo,
      integral_const_mul] at key
    have hmono := mul_le_mul_of_nonneg_left (setIntegral_mono_set hφ
      ((ae_restrict_mem measurableSet_Ioo).mono hφ0) (ae_of_all _ hsub)) (inv_nonneg.2 hσ.le)
    simp only [sub_zero, one_rpow, mul_one] at key
    linarith
  · -- `2 G G' s ^ σ ≤ σ G² s ^ (σ - 1) + σ⁻¹ G'² s ^ (σ + 1)` with `s = 1 - t`.
    have hs : 0 < 1 - t := by linarith [ht.2, hx.2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hle t (hsub ht)) (inv_nonneg.2 hσ.le))
    have hy := mul_le_mul_of_nonneg_right
      (two_mul_le_add_mul_sq (a := G t) (b := G' t) (div_pos hσ hs)) (rpow_nonneg hs.le σ)
    rw [rpow_add_one hs.ne', rpow_sub_one hs.ne']
    rw [inv_div] at hy
    simp only [div_eq_mul_inv] at hy ⊢
    linarith only [hy]

end TauCeti
