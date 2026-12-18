/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.WeylFractionalIntegral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# The Weyl integral of complex order

For a complex order `α` and a function `f : ℝ → E` with values in a complex normed space, the
Weyl (right-sided Liouville) integral is

`I^α_- f(x) = Γ(α)⁻¹ ∫_0^∞ t^(α - 1) f(x + t) dt`,

with the principal complex power of the positive real `t`. It is meant for `0 < Re α`. Two
conventions of Mathlib show in the values: `Complex.Gamma` is `0` at `0, -1, -2, …`, so at these
orders the integral is `0`, and an integral that does not converge absolutely is `0` as well.
At real order the operator is Tau Ceti's `TauCeti.weylFractionalIntegral`.

## Main definitions

* `TauCeti.weylIntegral α f x`: the Weyl integral `I^α_- f(x)`.

## Main results

* `TauCeti.weylIntegral_zero_left`, `TauCeti.weylIntegral_zero_right`,
  `TauCeti.weylIntegral_const_smul`: the integral of order `0`, of the zero function, and of a
  multiple.
* `TauCeti.weylIntegral_eq_integral_Ioi`: `I^α_- f(x) = Γ(α)⁻¹ ∫_x^∞ (y - x)^(α - 1) f(y) dy`.
* `TauCeti.weylIntegral_ofReal_eq_weylFractionalIntegral`: at real order the Weyl integral is
  `TauCeti.weylFractionalIntegral`.
* `TauCeti.ae_integrableOn_weylIntegrand`: for `0 < Re α`, `0 ≤ a` and
  `∫_a^∞ y^(Re α - 1) ‖f(y)‖ dy < ∞`, the integral defining `I^α_- f(x)` converges absolutely
  for almost every `x > a`.
* `TauCeti.weylIntegral_weylIntegral`: the semigroup law `I^α_- I^β_- f(x) = I^(α+β)_- f(x)` for
  `0 < Re α`, `0 < Re β`, at every `x` with `∫_0^∞ t^(Re α + Re β - 1) ‖f(x + t)‖ dt < ∞`.
* `TauCeti.weylIntegral_cpow_neg`: the power pair `I^α_- y^(-μ) = Γ(μ - α)/Γ(μ) x^(α - μ)` for
  `0 < Re α < Re μ` and `0 ≤ x`.
* `TauCeti.weylIntegral_cexp_neg_mul`: the exponential pair `I^α_- e^(-a y) = a^(-α) e^(-a x)`
  for `0 < Re α` and `0 < Re a`.

## References

* B. Rubin, *Introduction to Radon Transforms: With Elements of Fractional Calculus and Harmonic
  Analysis*, 2nd ed., Cambridge University Press, 2027, (2.2.2), p. 40, Lemma 2.12, p. 41, and
  (2.2.8), p. 42.
* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, 3rd ed., CRC Press,
  2014, Definition 8.5.1, p. 381, and (8.5.3), (8.5.4), (8.5.7), p. 382.
* I. N. Sneddon, *The Use of Integral Transforms*, McGraw-Hill, 1972, (4-2-24), p. 271.
* B. Braams, `lean-SFIT`, <https://github.com/bjbraams/lean-SFIT>,
  `SFIT/FractionalIntegral/Weyl.lean` and `SFIT/FractionalIntegral/WeylConvergence.lean`, from
  which the statements and the proofs of the convergence criterion and the pairs are adapted.
-/

public section

noncomputable section

open MeasureTheory Set Filter Complex
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Definition -/

/-- The **Weyl integral** of complex order `α`, `I^α_- f(x) = Γ(α)⁻¹ ∫_0^∞ t^(α - 1) f(x + t) dt`.
It is meant for `0 < Re α`; at the orders `0, -1, -2, …` it is `0`, because `Complex.Gamma` is
`0` there, and it is `0` wherever the integral does not converge absolutely. -/
def weylIntegral (α : ℂ) (f : ℝ → E) (x : ℝ) : E :=
  (Complex.Gamma α)⁻¹ • ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) • f (x + t)

/-- The defining formula of `TauCeti.weylIntegral`. -/
theorem weylIntegral_def (α : ℂ) (f : ℝ → E) (x : ℝ) :
    weylIntegral α f x =
      (Complex.Gamma α)⁻¹ • ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) • f (x + t) :=
  (rfl)

/-- The Weyl integral as an integral over `(x, ∞)`,
`I^α_- f(x) = Γ(α)⁻¹ ∫_x^∞ (y - x)^(α - 1) f(y) dy`. -/
theorem weylIntegral_eq_integral_Ioi (α : ℂ) (f : ℝ → E) (x : ℝ) :
    weylIntegral α f x =
      (Complex.Gamma α)⁻¹ • ∫ y in Ioi x, ((y - x : ℝ) : ℂ) ^ (α - 1) • f y := by
  rw [weylIntegral_def, ← (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x) _ (Ioi x), preimage_const_add_Ioi, sub_self]
  simp only [add_sub_cancel_left]

/-- The Weyl integral of order `0` is `0`, because `Complex.Gamma 0 = 0`. -/
@[simp]
theorem weylIntegral_zero_left (f : ℝ → E) (x : ℝ) : weylIntegral 0 f x = 0 := by
  simp [weylIntegral_def]

/-- The Weyl integral of the zero function is `0`. -/
@[simp]
theorem weylIntegral_zero_right (α : ℂ) (x : ℝ) : weylIntegral α (0 : ℝ → E) x = 0 := by
  simp [weylIntegral_def]

/-- The Weyl integral commutes with multiplication by a complex scalar. -/
theorem weylIntegral_const_smul (α c : ℂ) (f : ℝ → E) (x : ℝ) :
    weylIntegral α (c • f) x = c • weylIntegral α f x := by
  simp only [weylIntegral_def, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- At real order `a`, the Weyl integral is Tau Ceti's real-order Weyl fractional integral
`TauCeti.weylFractionalIntegral a f c`, at every point `c` and for every `f`. -/
theorem weylIntegral_ofReal_eq_weylFractionalIntegral (a : ℝ) (f : ℝ → E) (c : ℝ) :
    weylIntegral (a : ℂ) f c = weylFractionalIntegral a f c := by
  rw [weylIntegral_eq_integral_Ioi, weylFractionalIntegral_def, Gamma_ofReal, ← ofReal_inv,
    Complex.coe_smul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_cpow (sub_pos.2 hw).le, Complex.coe_smul]

/-! ### Convergence -/

/-- For `a > 0`, a finite weighted integral `∫_a^∞ y^(r - 1) ρ(y) dy` makes `ρ` integrable on
every interval `(a, b]`, where the weight is bounded below. -/
private theorem setLIntegral_Ioc_lt_top {r a : ℝ} (ha : 0 < a) {ρ : ℝ → ℝ≥0∞}
    (hw : ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (r - 1)) * ρ y < ⊤) (b : ℝ) :
    ∫⁻ y in Ioc a b, ρ y < ⊤ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun y : ℝ ↦ y ^ (1 - r))
    (s := Icc a b) (continuousOn_id.rpow_const fun y hy ↦ Or.inl (ha.trans_le hy.1).ne')
  have hle : ∀ y ∈ Ioc a b, ρ y ≤ ENNReal.ofReal C * (ENNReal.ofReal (y ^ (r - 1)) * ρ y) := by
    intro y hy
    have hy0 : 0 < y := ha.trans hy.1
    calc ρ y = ENNReal.ofReal (y ^ (1 - r) * y ^ (r - 1)) * ρ y := by
          rw [← Real.rpow_add hy0, show 1 - r + (r - 1) = 0 by ring, Real.rpow_zero,
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (y ^ (r - 1)) * ρ y) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hy0.le _), mul_assoc]
          gcongr
          exact (Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)).symm.trans_le
            (hC y (Ioc_subset_Icc_self hy))
  calc ∫⁻ y in Ioc a b, ρ y
      ≤ ∫⁻ y in Ioc a b, ENNReal.ofReal C * (ENNReal.ofReal (y ^ (r - 1)) * ρ y) :=
        setLIntegral_mono' measurableSet_Ioc hle
    _ ≤ ENNReal.ofReal C * ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (r - 1)) * ρ y := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact Ioc_subset_Ioi_self
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw

/-- The part `0 < t ≤ 1` of the scalar Weyl integrand is finite for almost every `x > a`, when
`a ≥ 0`, `ρ` is measurable and the weighted integral `∫_a^∞ y^(r - 1) ρ(y) dy` is finite. -/
private theorem ae_lintegral_Ioc_lt_top {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) {ρ : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ) (hw : ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (r - 1)) * ρ y < ⊤) :
    ∀ᵐ x ∂volume.restrict (Ioi a),
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (r - 1)) * ρ (x + t) < ⊤ := by
  -- cover `(a, ∞)` by the intervals `(a + 1 / (n + 1), a + n + 1]`
  have hU : ⋃ n : ℕ, Ioc (a + 1 / (n + 1)) (a + n + 1) = Ioi a := by
    ext y
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun ⟨n, hn, _⟩ ↦ (le_add_of_nonneg_right (by positivity)).trans_lt hn, fun hy ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
    obtain ⟨k, hk⟩ := exists_nat_ge (y - a)
    refine ⟨max m k, ?_, ?_⟩
    · have : 1 / ((max m k : ℕ) + 1 : ℝ) ≤ 1 / (m + 1) := by gcongr; exact_mod_cast le_max_left m k
      linarith
    · have : (k : ℝ) ≤ max m k := by exact_mod_cast le_max_right m k
      linarith
  rw [← hU, ae_restrict_iUnion_iff]
  intro n
  set a' : ℝ := a + 1 / (n + 1)
  set N : ℝ := a + n + 1
  have ha' : a ≤ a' := le_add_of_nonneg_right (by positivity)
  have hloc := setLIntegral_Ioc_lt_top (ha.trans_lt (lt_add_of_pos_right a (by positivity)))
    ((lintegral_mono_set (Ioi_subset_Ioi ha')).trans_lt hw) (N + 1)
  have hker : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (r - 1)) < ⊤ := by
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith : -1 < r - 1)
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at h
    exact h.lintegral_lt_top
  -- each section in `t ∈ (0, 1]` is controlled by the integral of `ρ` over `(a', N + 1]`
  have hsec : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ x in Ioc a' N, ENNReal.ofReal (t ^ (r - 1)) * ρ (x + t) ≤
      ENNReal.ofReal (t ^ (r - 1)) * ∫⁻ y in Ioc a' (N + 1), ρ y := by
    intro t ht
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr _ * ?_
    calc ∫⁻ x in Ioc a' N, ρ (x + t) = ∫⁻ y in Ioc (a' + t) (N + t), ρ y := by
          have h := (measurePreserving_add_right volume t).setLIntegral_comp_preimage_emb
            (measurableEmbedding_addRight t) ρ (Ioc (a' + t) (N + t))
          rwa [preimage_add_const_Ioc, add_sub_cancel_right, add_sub_cancel_right] at h
      _ ≤ ∫⁻ y in Ioc a' (N + 1), ρ y :=
          lintegral_mono_set (Ioc_subset_Ioc (by linarith [ht.1]) (by linarith [ht.2]))
  have hmeas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (r - 1)) * ρ (p.1 + p.2) := by
    fun_prop
  have hfin : ∫⁻ x in Ioc a' N, ∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (t ^ (r - 1)) * ρ (x + t) < ⊤ :=
    calc _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in Ioc a' N, ENNReal.ofReal (t ^ (r - 1)) * ρ (x + t) :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (r - 1)) * ∫⁻ y in Ioc a' (N + 1), ρ y :=
          setLIntegral_mono' measurableSet_Ioc hsec
      _ = (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (r - 1))) *
            ∫⁻ y in Ioc a' (N + 1), ρ y := lintegral_mul_const' _ _ hloc.ne
      _ < ⊤ := ENNReal.mul_lt_top hker hloc
  exact ae_lt_top' hmeas.lintegral_prod_right'.aemeasurable hfin.ne

/-- The part `t > 1` of the scalar Weyl integrand is finite for every `x > a ≥ 0`, when the
weighted integral `∫_a^∞ y^(r - 1) ρ(y) dy` is finite. -/
private theorem lintegral_Ioi_one_lt_top {r a : ℝ} (ha : 0 ≤ a) {ρ : ℝ → ℝ≥0∞}
    (hw : ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (r - 1)) * ρ y < ⊤) {x : ℝ} (hx : a < x) :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (r - 1)) * ρ (x + t) < ⊤ := by
  have hx0 : 0 < x := ha.trans_lt hx
  -- for `t ≥ 1`, `t ^ (r - 1) ≤ (x + 1) ^ |r - 1| * (x + t) ^ (r - 1)`
  have hle : ∀ t ∈ Ioi (1 : ℝ), ENNReal.ofReal (t ^ (r - 1)) * ρ (x + t) ≤
      ENNReal.ofReal ((x + 1) ^ |r - 1|) * (ENNReal.ofReal ((x + t) ^ (r - 1)) * ρ (x + t)) := by
    intro t ht
    have ht0 : 0 < t := one_pos.trans ht
    have hxt : 0 < x + t := by linarith
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    rcases le_total 1 r with hr | hr
    · exact (Real.rpow_le_rpow ht0.le (by linarith) (by linarith)).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by linarith) (abs_nonneg _)))
    · rw [abs_of_nonpos (by linarith), neg_sub]
      calc t ^ (r - 1) = (x + 1) ^ (1 - r) * ((x + 1) * t) ^ (r - 1) := by
            rw [Real.mul_rpow (by positivity) ht0.le, ← mul_assoc, ← Real.rpow_add (by positivity),
              show 1 - r + (r - 1) = 0 by ring, Real.rpow_zero, one_mul]
        _ ≤ (x + 1) ^ (1 - r) * (x + t) ^ (r - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hxt
              (by nlinarith [mul_le_mul_of_nonneg_left ht.le hx0.le])
              (by linarith)) (by positivity)
  calc ∫⁻ t in Ioi 1, ENNReal.ofReal (t ^ (r - 1)) * ρ (x + t)
      ≤ ∫⁻ t in Ioi 1, ENNReal.ofReal ((x + 1) ^ |r - 1|) *
          (ENNReal.ofReal ((x + t) ^ (r - 1)) * ρ (x + t)) :=
        setLIntegral_mono' measurableSet_Ioi hle
    _ = ENNReal.ofReal ((x + 1) ^ |r - 1|) *
          ∫⁻ y in Ioi (x + 1), ENNReal.ofReal (y ^ (r - 1)) * ρ y := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← (measurePreserving_add_left volume x).setLIntegral_comp_preimage_emb
            (measurableEmbedding_addLeft x) (fun y ↦ ENNReal.ofReal (y ^ (r - 1)) * ρ y)
            (Ioi (x + 1)), preimage_const_add_Ioi, add_sub_cancel_left]
    _ ≤ ENNReal.ofReal ((x + 1) ^ |r - 1|) *
          ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (r - 1)) * ρ y := by
        gcongr _ * ?_
        exact lintegral_mono_set (Ioi_subset_Ioi (by linarith))
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw

/-- **Convergence of the Weyl integral** (Rubin, Lemma 2.12). Let `0 < Re α` and `0 ≤ a`. If
`y ↦ y ^ (Re α - 1) f(y)` is integrable on `(a, ∞)`, then for almost every `x > a` the integral
`∫_0^∞ t^(α - 1) f(x + t) dt` defining `I^α_- f(x)` converges absolutely. -/
theorem ae_integrableOn_weylIntegrand {α : ℂ} (hα : 0 < α.re) {a : ℝ} (ha : 0 ≤ a)
    {f : ℝ → E} (hf : IntegrableOn (fun y ↦ y ^ (α.re - 1) • f y) (Ioi a)) :
    ∀ᵐ x ∂volume.restrict (Ioi a),
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) • f (x + t)) (Ioi 0) := by
  set r := α.re
  -- `f` is a.e. strongly measurable on `(a, ∞)`: divide by the positive weight `y ^ (r - 1)`
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioi a)) := by
    refine (((by fun_prop : Measurable fun y : ℝ ↦ y ^ (1 - r)).aestronglyMeasurable).smul
      hf.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Pi.smul_apply', smul_smul, ← Real.rpow_add (ha.trans_lt hy),
      show 1 - r + (r - 1) = 0 by ring, Real.rpow_zero, one_smul]
  obtain ⟨F, hF, hfF⟩ := (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 hfm
  have hfF' : ∀ x, a ≤ x → ∀ᵐ t ∂volume.restrict (Ioi 0), f (x + t) = F (x + t) := by
    intro x hx
    filter_upwards [ae_restrict_of_ae
      ((measurePreserving_add_left volume x).quasiMeasurePreserving.ae_eq_comp hfF),
      ae_restrict_mem measurableSet_Ioi] with t ht ht0
    have hxt : x + t ∈ Ioi a := by simp only [mem_Ioi] at ht0 ⊢; linarith
    simpa only [Function.comp_apply, indicator_of_mem hxt] using ht
  -- the weighted integral of `‖F‖ₑ` over `(a, ∞)` is finite
  have hw : ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (r - 1)) * ‖F y‖ₑ < ⊤ := by
    refine lt_of_eq_of_lt (setLIntegral_congr_fun_ae measurableSet_Ioi ?_)
      (hasFiniteIntegral_iff_eNorm.1 hf.2)
    filter_upwards [hfF] with y hy hya
    rw [eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg (ha.trans_lt hya).le _), ← hy,
      indicator_of_mem hya]
  filter_upwards [ae_lintegral_Ioc_lt_top hα ha hF.eNorm hw, ae_restrict_mem measurableSet_Ioi]
    with x hhead hxa
  have hint : ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (r - 1)) * ‖F (x + t)‖ₑ < ⊤ := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (lintegral_union_le _ _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨hhead, lintegral_Ioi_one_lt_top ha hw hxa⟩)
  have hmeas : Measurable fun t : ℝ ↦ (t : ℂ) ^ (α - 1) := by fun_prop
  refine Integrable.congr (f := fun t : ℝ ↦ (t : ℂ) ^ (α - 1) • F (x + t))
    ⟨hmeas.aestronglyMeasurable.smul
      (hF.comp_measurable (measurable_const_add x)).aestronglyMeasurable, ?_⟩
    ((hfF' x hxa.le).mono fun t ht ↦ by simp only [ht])
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_) hint
  rw [eNorm_smul, ← ofReal_norm, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]

/-! ### The semigroup law -/

/-- The Beta kernel `t ^ (α - 1) (u - t) ^ (β - 1)` on the triangle `0 < t < u` of the plane,
extended by `0`. -/
private def weylKernel (α β : ℂ) (p : ℝ × ℝ) : ℂ :=
  {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}.indicator
    (fun q ↦ (q.1 : ℂ) ^ (α - 1) * ((q.2 - q.1 : ℝ) : ℂ) ^ (β - 1)) p

/-- The kernel is measurable on the plane. -/
private theorem measurable_weylKernel (α β : ℂ) : Measurable (weylKernel α β) :=
  Measurable.indicator (by fun_prop)
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd))

/-- A section of the kernel is the Beta kernel on `(0, u)`, extended by `0`. -/
private theorem weylKernel_mk (α β : ℂ) (t u : ℝ) :
    weylKernel α β (t, u) =
      (Ioo 0 u).indicator (fun t ↦ (t : ℂ) ^ (α - 1) * ((u - t : ℝ) : ℂ) ^ (β - 1)) t := by
  simp only [weylKernel, indicator_apply, mem_ofPred_eq, mem_Ioo]

/-- The sections of the kernel are integrable, with the real Beta integral as integral of the
norm. -/
private theorem integral_norm_weylKernel {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {u : ℝ}
    (hu : 0 < u) :
    Integrable (fun t ↦ weylKernel α β (t, u)) (volume.restrict (Ioi 0)) ∧
      ∫ t in Ioi 0, ‖weylKernel α β (t, u)‖ =
        ProbabilityTheory.beta α.re β.re * u ^ (α.re + β.re - 1) := by
  have hnorm : EqOn (fun t : ℝ ↦ ‖(t : ℂ) ^ (α - 1) * ((u - t : ℝ) : ℂ) ^ (β - 1)‖)
      (fun t ↦ (t - 0) ^ (α.re - 1) * (u - t) ^ (β.re - 1)) (Ioo 0 u) := fun t ht ↦ by
    simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
      norm_cpow_eq_rpow_re_of_pos (sub_pos.2 ht.2), sub_re, one_re, sub_zero]
  have hres : (volume.restrict (Ioi (0 : ℝ))).restrict (Ioo 0 u) = volume.restrict (Ioo 0 u) := by
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self]
  simp only [weylKernel_mk, norm_indicator_eq_indicator_norm]
  refine ⟨?_, ?_⟩
  · rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, hres]
    refine (integrableOn_Ioo_sub_rpow_mul_sub_rpow hα hβ 0 u).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hnorm ht).le
  · rw [integral_indicator measurableSet_Ioo, hres, setIntegral_congr_fun measurableSet_Ioo hnorm,
      integral_Ioo_sub_rpow_mul_sub_rpow hα hβ hu, sub_zero]

/-- The sections of the kernel integrate to the complex Beta integral. -/
private theorem integral_weylKernel (α β : ℂ) {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi 0, weylKernel α β (t, u) = (u : ℂ) ^ (α + β - 1) * betaIntegral α β := by
  simp only [weylKernel_mk]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 Ioo_subset_Ioi_self, ← betaIntegral_scaled α β hu,
    intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo]
  simp only [ofReal_sub]

/-- For `t > 0`, `t ^ (α - 1)` times the inner integral of order `β` at `x + t` is the integral
of the kernel section at `t` against `f (x + ·)`. -/
private theorem smul_integral_eq_integral_weylKernel_smul (α β : ℂ) (f : ℝ → E) (x : ℝ)
    {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (α - 1) • ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (β - 1) • f (x + t + s) =
      ∫ u in Ioi (0 : ℝ), weylKernel α β (t, u) • f (x + u) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (f := fun u ↦ weylKernel α β (t, u) • f (x + u)) measurableSet_Ioi (Ioi_subset_Ioi ht.le)
      fun u hu ↦ by
        rw [weylKernel_mk, indicator_of_notMem (fun h : t ∈ Ioo 0 u ↦ hu.2 h.2), zero_smul],
    ← (measurePreserving_add_left volume t).setIntegral_preimage_emb (measurableEmbedding_addLeft t)
      (fun u ↦ weylKernel α β (t, u) • f (x + u)) (Ioi t),
    preimage_const_add_Ioi, sub_self, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [weylKernel_mk, indicator_of_mem (show t ∈ Ioo 0 (t + s) from ⟨ht, lt_add_of_pos_right t hs⟩),
    add_sub_cancel_left, mul_smul, add_assoc]

/-- Under the hypotheses of the semigroup law, the kernel integrand is integrable on the
quadrant. -/
private theorem integrable_weylKernel_smul {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {x : ℝ}
    {f : ℝ → E} (hm : AEStronglyMeasurable f (volume.restrict (Ioi x)))
    (hf : IntegrableOn (fun t ↦ t ^ (α.re + β.re - 1) * ‖f (x + t)‖) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ ↦ weylKernel α β p • f (x + p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm' : AEStronglyMeasurable (fun u ↦ f (x + u)) (volume.restrict (Ioi 0)) := by
    have h := hm.comp_measurePreserving
      ((measurePreserving_add_left volume x).restrict_preimage measurableSet_Ioi)
    rwa [preimage_const_add_Ioi, sub_self] at h
  refine (integrable_prod_iff' ((measurable_weylKernel α β).aestronglyMeasurable.smul
    hm'.comp_snd)).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (integral_norm_weylKernel hα hβ hu).1.smul_const (f (x + u))
  · refine (hf.const_mul (ProbabilityTheory.beta α.re β.re)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [Pi.smul_apply', norm_smul, integral_mul_const, (integral_norm_weylKernel hα hβ hu).2]
    ring

/-- **The semigroup law of the Weyl integral**. For `0 < Re α`, `0 < Re β`, a point `x`, and `f`
a.e. strongly measurable on `(x, ∞)` with `∫_0^∞ t^(Re α + Re β - 1) ‖f(x + t)‖ dt < ∞`,
`I^α_- I^β_- f(x) = I^(α+β)_- f(x)`. -/
theorem weylIntegral_weylIntegral {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {x : ℝ}
    {f : ℝ → E} (hm : AEStronglyMeasurable f (volume.restrict (Ioi x)))
    (hf : IntegrableOn (fun t ↦ t ^ (α.re + β.re - 1) * ‖f (x + t)‖) (Ioi 0)) :
    weylIntegral α (weylIntegral β f) x = weylIntegral (α + β) f x := by
  by_cases hE : CompleteSpace E
  swap
  -- in an incomplete space every Bochner integral is `0`
  · simp only [weylIntegral_def, integral_of_not_completeSpace hE, smul_zero]
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hG := integrable_weylKernel_smul hα hβ hm hf
  have hαβ : 0 < (α + β).re := by rw [add_re]; positivity
  -- integrate the kernel integrand first in `u`, then in `t`
  have h1 : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) • weylIntegral β f (x + t) =
      (Complex.Gamma β)⁻¹ • ∫ p, weylKernel α β p • f (x + p.2) ∂μ.prod μ := by
    rw [integral_prod _ hG, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [weylIntegral_def, smul_comm, smul_integral_eq_integral_weylKernel_smul α β f x ht]
  -- integrate first in `t`, then in `u`
  have h2 : ∫ p, weylKernel α β p • f (x + p.2) ∂μ.prod μ =
      (Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β)) •
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (α + β - 1) • f (x + u) := by
    rw [integral_prod_symm _ hG, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    -- reduce the projections `(t, u).2` to `u`
    dsimp only
    rw [integral_smul_const, integral_weylKernel α β hu, Gamma_mul_Gamma_eq_betaIntegral hα hβ,
      smul_smul, mul_div_cancel_left₀ _ (Gamma_ne_zero_of_re_pos hαβ), mul_comm]
  rw [weylIntegral_def, weylIntegral_def, h1, h2, smul_smul, smul_smul]
  congr 1
  field_simp [Gamma_ne_zero_of_re_pos hα, Gamma_ne_zero_of_re_pos hβ]

/-! ### Pairs -/

/-- **The power pair**: for `0 < Re α < Re μ` and `0 ≤ x`,
`I^α_- y^(-μ) = Γ(μ - α)/Γ(μ) x^(α - μ)`. At `x = 0` both sides are `0`. -/
theorem weylIntegral_cpow_neg {α μ : ℂ} (hα : 0 < α.re) (hαμ : α.re < μ.re) {x : ℝ}
    (hx : 0 ≤ x) :
    weylIntegral α (fun y ↦ (y : ℂ) ^ (-μ)) x =
      Complex.Gamma (μ - α) / Complex.Gamma μ * (x : ℂ) ^ (α - μ) := by
  simp only [weylIntegral_def, smul_eq_mul]
  rcases hx.lt_or_eq with hx | rfl
  · have h := integral_cpow_mul_add_cpow hα (show 0 < (μ - α).re by rw [sub_re]; linarith) hx
    rw [add_sub_cancel, neg_sub] at h
    rw [h]
    field_simp [Gamma_ne_zero_of_re_pos hα]
  · -- at `x = 0` the integrand is `t ^ (α - μ - 1)`, which is not integrable near `0`
    have hne : α - μ ≠ 0 := fun h ↦ by
      have := congrArg re h
      rw [sub_re, zero_re] at this
      linarith
    rw [ofReal_zero, zero_cpow hne, mul_zero, integral_undef, mul_zero]
    intro hint
    have h : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - μ - 1)) (Ioo 0 1) :=
      (IntegrableOn.mono_set hint Ioo_subset_Ioi_self).congr_fun
        (fun t ht ↦ by
          simp only [zero_add]
          rw [← cpow_add _ _ (ofReal_ne_zero.2 ht.1.ne'), show α - 1 + -μ = α - μ - 1 by ring])
        measurableSet_Ioo
    rw [intervalIntegral.integrableOn_Ioo_cpow_iff zero_lt_one] at h
    simp only [sub_re, one_re] at h
    linarith

/-- **The exponential pair**: for `0 < Re α`, `0 < Re a` and every `x`,
`I^α_- e^(-a y) = a^(-α) e^(-a x)`, with the principal branch of `a^(-α)`. -/
theorem weylIntegral_cexp_neg_mul {α a : ℂ} (hα : 0 < α.re) (ha : 0 < a.re) (x : ℝ) :
    weylIntegral α (fun y ↦ cexp (-(a * y))) x = a ^ (-α) * cexp (-(a * x)) := by
  have h : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) • cexp (-(a * ((x + t : ℝ) : ℂ))) =
      cexp (-(a * x)) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * cexp (-(a * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [smul_eq_mul, ofReal_add, mul_add, neg_add, Complex.exp_add]
    ring
  rw [weylIntegral_def, smul_eq_mul, h, integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hα ha]
  field_simp [Gamma_ne_zero_of_re_pos hα]

end TauCeti
