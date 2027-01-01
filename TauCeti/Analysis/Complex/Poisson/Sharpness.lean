/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Fourier
import TauCeti.MeasureTheory.Function.LpSeminorm.Perturbation
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw

/-!
# Necessary exponents for Poisson hypercontractivity

Contractivity of Poisson dilation from `Lᵖ` to `L^q` on any nonzero real Banach
space forces `ρ² (q - 1) ≤ p - 1`, for positive finite exponents and `0 ≤ ρ ≤ 1`.
It suffices to test continuous functions. In truncated subtraction the same condition is
necessary for all extended exponents. In particular, when `p = 1 < q`,
only the averaging radius zero is contractive.

The test is `1 + t Re(e₁)`, where `e₁` is the first Fourier character. The real part
has mean zero and second moment `1 / 2`, so the norm has quadratic term
`(p - 1) t² / 4`. Poisson dilation multiplies this eigenfunction by `ρ`.
The expansion is the bounded-perturbation formula in
`MeasureTheory.MemLp.isLittleO_eLpNorm_one_add_mul_sub`.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on
  the circle*, J. Funct. Anal. **37** (1980), 218–234.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.6.3, p. 50.
-/

public section

open Asymptotics Filter MeasureTheory Topology
open scoped ENNReal

namespace TauCeti

/-- Even on continuous scalar data, Poisson contractivity between two positive finite
moments forces the sharp quadratic condition on the exponents and radius. -/
private theorem sq_mul_sub_le_of_eLpNorm_poissonDilation_le_real {p q ρ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ f : UnitAddCircle → ℝ, Continuous f →
      eLpNorm (poissonDilation ρ f) (ENNReal.ofReal q) AddCircle.haarAddCircle ≤
        eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle) :
    ρ ^ 2 * (q - 1) ≤ p - 1 := by
  have hc : Continuous (fun x : UnitAddCircle ↦ (AddCircle.fourier 1 x).re) := by fun_prop
  have hX : MemLp (fun x : UnitAddCircle ↦ (AddCircle.fourier 1 x).re) ∞
      AddCircle.haarAddCircle := hc.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hm : (∫ x : UnitAddCircle, (AddCircle.fourier 1 x).re ∂AddCircle.haarAddCircle) = 0 := by
    have hi := Probability.integral_re_phaseLaw
    rw [Probability.phaseLaw_def, integral_map (by fun_prop) (by fun_prop)] at hi
    exact hi
  have hs : (∫ x : UnitAddCircle, (AddCircle.fourier 1 x).re ^ 2 ∂AddCircle.haarAddCircle) =
      1 / 2 := by
    have hi := Probability.integral_re_sq_phaseLaw
    rw [Probability.phaseLaw_def, integral_map (by fun_prop) (by fun_prop)] at hi
    exact hi
  apply hX.sq_mul_sub_le_of_eLpNorm_one_add_mul_le hm
    (by rw [hs]; norm_num) hp hq
  apply Filter.Eventually.of_forall
  intro t
  have hf : Continuous (fun x : UnitAddCircle ↦ 1 + t * (AddCircle.fourier 1 x).re) := by
    fun_prop
  have he : poissonDilation ρ (fun x : UnitAddCircle ↦ 1 + t * (AddCircle.fourier 1 x).re) =
      fun x ↦ 1 + (ρ * t) * (AddCircle.fourier 1 x).re := by
    rw [← Pi.add_def, poissonDilation_add hρ0 hρ1 (integrable_const 1)
      ((hX.integrable le_top).const_mul t)]
    have hmul : (fun x : UnitAddCircle ↦ t * (AddCircle.fourier 1 x).re) =
        t • (fun x : UnitAddCircle ↦ (AddCircle.fourier 1 x).re) := by
      ext x
      simp
    rw [poissonDilation_const hρ0 hρ1, hmul, poissonDilation_smul,
      poissonDilation_re_fourier hρ0 hρ1]
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.natAbs_one, pow_one]
    ring
  simpa only [he] using h _ hf

/-- On a nonzero real Banach space, Poisson contractivity between positive finite
moments forces `ρ² (q - 1) ≤ p - 1`. Continuous functions already suffice as tests.
Complex Banach spaces use their underlying real scalar action. -/
theorem sq_mul_sub_le_of_eLpNorm_poissonDilation_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {p q ρ : ℝ} (hp : 0 < p) (hq : 0 < q) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ f : UnitAddCircle → E, Continuous f →
      eLpNorm (poissonDilation ρ f) (ENNReal.ofReal q) AddCircle.haarAddCircle ≤
        eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle) :
    ρ ^ 2 * (q - 1) ≤ p - 1 := by
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  have hv' : ‖v‖ₑ = 1 := by rw [← ofReal_norm, hv]; simp
  apply sq_mul_sub_le_of_eLpNorm_poissonDilation_le_real hp hq hρ0 hρ1
  intro f hf
  have hf' := hf.aestronglyMeasurable (μ := AddCircle.haarAddCircle)
  have hd := aestronglyMeasurable_poissonDilation hρ0 hρ1 hf'
  simpa only [poissonDilation_smul_const, hf'.eLpNorm_smul_const,
    hd.eLpNorm_smul_const, hv', mul_one] using h (fun x ↦ f x • v) (hf.smul continuous_const)

/-- The first-mode obstruction in extended exponents. For finite input exponent
and infinite output exponent, any positive radius violates this inequality. -/
theorem ofReal_sq_mul_sub_le_of_eLpNorm_poissonDilation_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {p q : ℝ≥0∞} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h : ∀ f : UnitAddCircle → E, Continuous f →
      eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle ≤
        eLpNorm f p AddCircle.haarAddCircle) :
    ENNReal.ofReal (ρ ^ 2) * (q - 1) ≤ p - 1 := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · simp
  -- Raising the input exponent to at least one leaves the truncated difference unchanged.
  have ha : 0 < max p.toReal 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hpa : p ≤ ENNReal.ofReal (max p.toReal 1) := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_toReal hp']
    exact le_max_left _ _
  have ht (b : ℝ) (hb : 0 < b) (hbq : ENNReal.ofReal b ≤ q) :
      ρ ^ 2 * (b - 1) ≤ max p.toReal 1 - 1 := by
    refine sq_mul_sub_le_of_eLpNorm_poissonDilation_le (E := E)
      ha hb hρ0 hρ1 fun f hf ↦ ?_
    exact (eLpNorm_le_eLpNorm_of_exponent_le hbq).trans
      ((h f hf).trans (eLpNorm_le_eLpNorm_of_exponent_le hpa))
  rcases eq_or_ne q ∞ with rfl | hq'
  · by_cases hr : ρ = 0
    · simp [hr]
    have hpos := sq_pos_of_ne_zero hr
    have hh := ht (max p.toReal 1 / ρ ^ 2 + 1) (by positivity) le_top
    rw [add_sub_cancel_right, mul_div_cancel₀ _ hpos.ne'] at hh
    linarith
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hh := ENNReal.ofReal_le_ofReal (ht q.toReal (ENNReal.toReal_pos hq hq')
    ENNReal.ofReal_toReal_le)
  have hsub : max p 1 - 1 = p - 1 := by
    rcases le_total p 1 with h | h
    · rw [max_eq_right h, tsub_self, tsub_eq_zero_of_le h]
    · rw [max_eq_left h]
  simpa only [ENNReal.ofReal_mul (sq_nonneg ρ), ENNReal.ofReal_sub _ zero_le_one,
    ENNReal.ofReal_max, ENNReal.ofReal_toReal hp', ENNReal.ofReal_toReal hq',
    ENNReal.ofReal_one, hsub] using hh

/-- For `q > 1`, including `q = ∞`, Poisson dilation contracts `L¹` into `L^q` on a
nonzero Banach space exactly at radius zero, where it is averaging. -/
theorem forall_eLpNorm_poissonDilation_le_iff_of_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {q : ℝ≥0∞} {ρ : ℝ} (hq : 1 < q) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (∀ f : UnitAddCircle → E, AEStronglyMeasurable f AddCircle.haarAddCircle →
      eLpNorm (poissonDilation ρ f) q AddCircle.haarAddCircle ≤
        eLpNorm f 1 AddCircle.haarAddCircle) ↔ ρ = 0 := by
  constructor
  · intro h
    obtain ⟨r, _, hr1, hrq⟩ := ENNReal.lt_iff_exists_real_btwn.mp hq
    have hr : 1 < r := by simpa using hr1
    have ht := sq_mul_sub_le_of_eLpNorm_poissonDilation_le zero_lt_one (zero_lt_one.trans hr)
      hρ0 hρ1 (fun f hf ↦ by
        simpa only [ENNReal.ofReal_one] using
          (eLpNorm_le_eLpNorm_of_exponent_le hrq.le).trans
            (h f hf.aestronglyMeasurable))
    have hsq : ρ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_left (by simpa using ht) (sub_pos.mpr hr)
    nlinarith [sq_nonneg ρ]
  · rintro rfl f hf
    exact eLpNorm_poissonDilation_zero_le hf le_rfl (zero_lt_one.trans hq).ne'

end TauCeti
