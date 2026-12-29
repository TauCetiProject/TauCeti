/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.LaplaceTransform.Watson.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Relations
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.EulerIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Large-argument expansion of Kummer's function

Let `𝐌(a, b, z)` be Olver's regularized Kummer function `Complex.regularizedHGFun {a} {b} z`, so
that `M(a, b, z) = Γ(b) 𝐌(a, b, z)`. For all complex `a`, `b` and every `δ > 0`,

`𝐌(a, b, z) ∼ e^z z^{a - b} / Γ(a) ∑ (1 - a)ₛ (b - a)ₛ / s! z^{-s}`

as `z → ∞` in the sector `|ph z| ≤ π/2 - δ` (DLMF 13.7.1). For `0 < re a < re b` this is Watson's
lemma for Euler's integral, reflected in `t ↦ 1 - t`. The normalized function
`f(a, b) = e^{-z} z^{b - a} 𝐌(a, b, z)` satisfies the contiguous relations

`f(a, b - 1) = f(a, b) + z⁻¹ ((b - 1) f(a, b) - (b - a) f(a, b + 1))`,
`f(a - 1, b) = z (f(a, b) - f(a, b + 1))`,

which extend the expansion first to all `b` and then to all `a`. In the second relation the leading
coefficients `1/Γ(a)` cancel.

If `a` is a nonpositive integer, then `1/Γ(a) = 0`, all coefficients vanish, and the expansion only
says that the polynomial `𝐌(a, b, z)` is smaller than every term. The equivalence with the leading
term (DLMF 13.2.23) needs `a ∉ {0, -1, …}`: for `a = -1`, `b = 1` the function is `1 - z`.

## Main results

* `Complex.hasAsymptoticExpansion_regularizedHGFun_singleton`: the expansion in the sector.
* `Complex.hasAsymptoticExpansion_regularizedHGFun_singleton_ofReal`: the expansion on the positive
  axis.
* `Complex.isBigO_regularizedHGFun_singleton_sub_sum`: the remainder after `N` terms.
* `Complex.tendsto_exp_neg_mul_cpow_mul_regularizedHGFun_singleton`: the limit `1/Γ(a)` of
  `e^{-z} z^{b - a} 𝐌(a, b, z)`.
* `Complex.isEquivalent_regularizedHGFun_singleton`: `𝐌(a, b, z) ∼ e^z z^{a - b} / Γ(a)` for `a` not
  a nonpositive integer (DLMF 13.2.23).

## References

* NIST Digital Library of Mathematical Functions, §13.2(iv), <https://dlmf.nist.gov/13.2.iv>, and
  §13.7(i), <https://dlmf.nist.gov/13.7.i>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (7.9), p. 174.
* R. Beals, R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  (6.1.8)–(6.1.9), p. 192.

The proof follows B. Braams, `lean-DLMF`, files `DLMF/Confluent/Asymptotics/RightHalfPlane.lean` and
`DLMF/Confluent/Asymptotics/LargeArgument.lean` (<https://github.com/bjbraams/lean-DLMF>), with the
contiguous relations applied to the normalized function.
-/

public section

open Asymptotics Bornology Filter Finset MeasureTheory Set
open scoped Nat Real Topology

namespace Complex

/-! ### Two operations on expansions in powers -/

section Powers

variable {ι : Type*} {l : Filter ι} {w f : ι → ℂ} {c : ℕ → ℂ}

/-- Multiplication by the variable shifts the coefficients up. -/
private theorem hasAsymptoticExpansion_pow_mul_self (hw : Tendsto w l (𝓝 0))
    (hf : HasAsymptoticExpansion l (fun n x => w x ^ n) c f) :
    HasAsymptoticExpansion l (fun n x => w x ^ n) (fun n => Nat.casesOn n 0 c)
      fun x => w x * f x := by
  refine .of_isBigO fun N => ?_
  cases N with
  | zero =>
    have h : f =O[l] fun _ => (1 : ℂ) := by
      simpa only [pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero] using hf.isBigO 0
    simpa only [pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero, mul_one]
      using (hw.isBigO_one ℂ).mul h
  | succ N =>
    refine ((isBigO_refl w l).mul (hf.isBigO N)).congr (fun x => ?_) fun x => (pow_succ' _ _).symm
    simp only [sum_range_succ', smul_eq_mul, Nat.rec_zero, mul_zero, add_zero, mul_sub, mul_sum,
      pow_succ', mul_assoc]

/-- If the leading coefficient vanishes, division by the variable shifts the coefficients down. -/
private theorem hasAsymptoticExpansion_pow_inv_mul (hw : ∀ᶠ x in l, w x ≠ 0)
    (hf : HasAsymptoticExpansion l (fun n x => w x ^ n) c f) (hc : c 0 = 0) :
    HasAsymptoticExpansion l (fun n x => w x ^ n) (fun n => c (n + 1))
      fun x => (w x)⁻¹ * f x := by
  refine .of_isBigO fun N => ?_
  refine ((isBigO_refl (fun x => (w x)⁻¹) l).mul (hf.isBigO (N + 1))).congr'
    (hw.mono fun x hx => ?_) (hw.mono fun x hx => ?_)
  · simp only [sum_range_succ', smul_eq_mul, hc, mul_zero, add_zero, mul_sub, mul_sum, pow_succ',
      mul_assoc, inv_mul_cancel_left₀ hx]
  · simp only [pow_succ', inv_mul_cancel_left₀ hx]

end Powers

/-! ### The coefficients -/

/-- The coefficients `(1 - a)ₛ (b - a)ₛ / (s! Γ(a))` of the expansion. -/
private noncomputable def kummerLargeCoeff (a b : ℂ) (s : ℕ) : ℂ :=
  (ascPochhammer ℂ s).eval (1 - a) * (ascPochhammer ℂ s).eval (b - a) / (s ! * Gamma a)

/-- The leading coefficient is `1/Γ(a)`. -/
private theorem kummerLargeCoeff_zero (a b : ℂ) : kummerLargeCoeff a b 0 = (Gamma a)⁻¹ := by
  simp [kummerLargeCoeff]

/-- The effect on the coefficients of lowering `a`. -/
private theorem kummerLargeCoeff_sub_one_left (a b : ℂ) (s : ℕ) :
    kummerLargeCoeff (a - 1) b s =
      kummerLargeCoeff a b (s + 1) - kummerLargeCoeff a (b + 1) (s + 1) := by
  have hs : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 s.factorial_ne_zero
  have hs' : (s + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero s
  have hG : (Gamma (a - 1))⁻¹ = (a - 1) * (Gamma a)⁻¹ := by
    simpa using one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a - 1)
  simp only [kummerLargeCoeff, ← div_div, div_eq_mul_inv _ (Gamma _), hG]
  rw [TauCeti.ascPochhammer_succ_eval_left s (1 - a),
    TauCeti.ascPochhammer_succ_eval_left s (b - a), ascPochhammer_succ_eval s (b + 1 - a),
    show 1 - (a - 1) = 1 - a + 1 by ring,
    show b - (a - 1) = b - a + 1 by ring, show b + 1 - a = b - a + 1 by ring, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The effect on the coefficients of lowering `b`. -/
private theorem kummerLargeCoeff_sub_one_right (a b : ℂ) (s : ℕ) :
    kummerLargeCoeff a (b - 1) (s + 1) = kummerLargeCoeff a b (s + 1) +
      ((b - 1) * kummerLargeCoeff a b s - (b - a) * kummerLargeCoeff a (b + 1) s) := by
  have hs : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 s.factorial_ne_zero
  have hs' : (s + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero s
  have h : (b - a) * (ascPochhammer ℂ s).eval (b - a + 1) =
      (ascPochhammer ℂ s).eval (b - a) * (b - a + s) := by
    rw [← TauCeti.ascPochhammer_succ_eval_left, ascPochhammer_succ_eval]
  simp only [kummerLargeCoeff, ← div_div, div_eq_mul_inv _ (Gamma _)]
  rw [TauCeti.ascPochhammer_succ_eval_left s (b - 1 - a), ascPochhammer_succ_eval s (b - a),
    ascPochhammer_succ_eval s (1 - a), show b - 1 - a + 1 = b - a by ring,
    show b + 1 - a = b - a + 1 by ring, Nat.factorial_succ]
  push_cast
  field_simp
  linear_combination (Gamma a)⁻¹ * (ascPochhammer ℂ s).eval (1 - a) * (s + 1) * h

/-! ### The normalized function -/

/-- The normalized function `e^{-z} z^{b - a} 𝐌(a, b, z)`, whose expansion is in powers of `1/z`. -/
private noncomputable def kummerLargeFun (a b z : ℂ) : ℂ :=
  exp (-z) * z ^ (b - a) * regularizedHGFun {a} {b} z

/-- The contiguous relation that lowers `a`. -/
private theorem kummerLargeFun_sub_one_left (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    kummerLargeFun (a - 1) b z = z⁻¹⁻¹ * (kummerLargeFun a b z - kummerLargeFun a (b + 1) z) := by
  have h := regularizedHGFun_add_one_singleton_sub (a - 1) b z
  rw [sub_add_cancel] at h
  rw [kummerLargeFun, kummerLargeFun, kummerLargeFun, show b - (a - 1) = b - a + 1 by ring,
    show b + 1 - a = b - a + 1 by ring, cpow_add _ _ hz, cpow_one, inv_inv]
  linear_combination -exp (-z) * z ^ (b - a) * z * h

/-- The contiguous relation that lowers `b`. -/
private theorem kummerLargeFun_sub_one_right (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    kummerLargeFun a (b - 1) z = kummerLargeFun a b z +
      z⁻¹ * ((b - 1) * kummerLargeFun a b z - (b - a) * kummerLargeFun a (b + 1) z) := by
  have h := regularizedHGFun_singleton_contiguous_lower a b z
  rw [kummerLargeFun, kummerLargeFun, kummerLargeFun, show b - 1 - a = b - a - 1 by ring,
    show b + 1 - a = b - a + 1 by ring, cpow_add _ _ hz, cpow_sub _ _ hz, cpow_one]
  field_simp
  linear_combination z ^ (b - a) * h

/-- The function `t ^ (b - a - 1) (1 - t) ^ (a - 1)` on `(0, 1)`, extended by zero, has the binomial
expansion at `0`. -/
private theorem isBigO_indicator_cpow_mul_one_sub_cpow_sub_sum (a b : ℂ) (N : ℕ) :
    (fun t : ℝ => (Iio (1 : ℝ)).indicator
        (fun t : ℝ => (t : ℂ) ^ (b - a - 1) * (1 - (t : ℂ)) ^ (a - 1)) t -
        ∑ s ∈ Finset.range N, (ascPochhammer ℂ s).eval (1 - a) / s ! * (t : ℂ) ^ (b - a + s - 1))
      =O[𝓝[>] 0] fun t => t ^ ((b - a + N).re - 1) := by
  have h0 : Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝 0) (𝓝 (-((0 : ℝ) : ℂ))) :=
      (continuous_ofReal.neg).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  have hpow : (fun t : ℝ => (t : ℂ) ^ (b - a - 1)) =O[𝓝[>] 0] fun t => t ^ ((b - a).re - 1) := by
    simpa using (TauCeti.isTheta_ofReal_cpow_rpow (l := 𝓝[>] 0) self_mem_nhdsWithin
      (b - a - 1)).isBigO
  refine (hpow.mul
    ((TauCeti.isBigO_one_add_cpow_sub_sum (a - 1) N).comp_tendsto h0).norm_right).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with t (ht : 0 < t) ht1
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    simp only [Function.comp_apply, indicator_of_mem ht1, ← sub_eq_add_neg, mul_sub,
      Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    have hs : (s ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 s.factorial_ne_zero
    rw [show b - a + s - 1 = b - a - 1 + s by ring, cpow_add _ _ ht0, cpow_natCast, neg_pow,
      show 1 - a = -(a - 1) by ring, ← TauCeti.Ring.factorial_mul_choose_mul_neg_one_pow]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Function.comp_apply, norm_pow, norm_neg, norm_real, Real.norm_of_nonneg ht.le,
      ← Real.rpow_natCast, ← Real.rpow_add ht, add_re, natCast_re]
    ring_nf

/-- The expansion for `0 < re a < re b`, by Watson's lemma for the reflected Euler integral. -/
private theorem hasAsymptoticExpansion_kummerLargeFun_of_re {a b : ℂ} (ha : 0 < a.re)
    (hab : a.re < b.re) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ})
      (fun s z => z⁻¹ ^ s) (kummerLargeCoeff a b) (kummerLargeFun a b) := by
  have hba : 0 < (b - a).re := by simpa using hab
  set q : ℝ → ℂ := (Iio (1 : ℝ)).indicator
    fun t : ℝ => (t : ℂ) ^ (b - a - 1) * (1 - (t : ℂ)) ^ (a - 1) with hq
  have hint : IntegrableOn (fun t => Real.exp (-0 * t) • q t) (Ioi 0) := by
    simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
    rw [hq, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, ← IntegrableOn,
      ← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact betaIntegral_convergent hba ha
  have h := hasAsymptoticExpansion_laplace_sector_of_re_pos (α := fun s : ℕ => b - a + s)
    (c := fun s => (ascPochhammer ℂ s).eval (1 - a) / s !) (σ := 0)
    (fun s => by rw [add_re, natCast_re]; positivity) hδ hint
    (isBigO_indicator_cpow_mul_one_sub_cpow_sub_sum a b)
  refine (((h.smul_left fun z => (Gamma a * Gamma (b - a))⁻¹ * z ^ (b - a)).smul_scale
    (κ := fun _ => (Gamma a * Gamma (b - a))⁻¹) fun s => ?_).congr_coeff fun s => ?_).congr' ?_
  · filter_upwards [mem_inf_of_left (eventually_ne_cobounded 0)] with z hz
    rw [neg_add, cpow_add _ _ hz, cpow_neg z s, cpow_natCast, mul_assoc, ← mul_assoc (z ^ (b - a)),
      ← cpow_add _ _ hz, add_neg_cancel, cpow_zero, one_mul, inv_pow]
  · have hG : Gamma (b - a) ≠ 0 := Gamma_ne_zero_of_re_pos hba
    rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul (ne_neg_natCast_of_re_pos hba), smul_eq_mul,
      kummerLargeCoeff]
    field_simp
  · refine .of_forall fun z => ?_
    have hI : ∫ t in Ioi (0 : ℝ), exp (-(z * t)) * q t = ∫ t : ℝ in 0..1,
        (t : ℂ) ^ (b - a - 1) * (1 - (t : ℂ)) ^ (a - 1) * exp (-(z * t)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      by_cases ht : t ∈ Iio (1 : ℝ) <;> simp [hq, ht, mul_comm]
    simp only [smul_eq_mul]
    rw [hI, kummerLargeFun, regularizedHGFun_singleton_eq_exp_mul_integral ha hab, exp_neg]
    linear_combination -((Gamma a * Gamma (b - a))⁻¹ * z ^ (b - a) * ∫ t : ℝ in 0..1,
      (t : ℂ) ^ (b - a - 1) * (1 - (t : ℂ)) ^ (a - 1) * exp (-(z * t))) *
        inv_mul_cancel₀ (exp_ne_zero z)

/-- The expansion for all parameters: the contiguous relations lower first `b`, then `a`. -/
private theorem hasAsymptoticExpansion_kummerLargeFun (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ})
      (fun s z => z⁻¹ ^ s) (kummerLargeCoeff a b) (kummerLargeFun a b) := by
  have hz : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π / 2 - δ}, z ≠ 0 :=
    mem_inf_of_left (eventually_ne_cobounded 0)
  have hw : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π / 2 - δ}) (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left inf_le_left
  -- lowering `b`, for `re a > 0`
  have hb {a : ℂ} (ha : 0 < a.re) (b : ℂ) : HasAsymptoticExpansion
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}) (fun s z => z⁻¹ ^ s) (kummerLargeCoeff a b)
        (kummerLargeFun a b) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (a.re - b.re)
    induction n generalizing b with
    | zero => exact hasAsymptoticExpansion_kummerLargeFun_of_re ha (by simpa using hn) hδ
    | succ n ih =>
      have h₁ := ih (b + 1) (by rw [add_re, one_re]; push_cast at hn; linarith)
      have h₂ := ih (b + 1 + 1) (by simp only [add_re, one_re]; push_cast at hn; linarith)
      refine ((h₁.add (hasAsymptoticExpansion_pow_mul_self hw
        ((h₁.const_smul b).sub (h₂.const_smul (b + 1 - a))))).congr_coeff fun s => ?_).congr'
          (hz.mono fun z hz => ?_)
      · cases s with
        | zero => simp [kummerLargeCoeff_zero]
        | succ s => simpa using (kummerLargeCoeff_sub_one_right a (b + 1) s).symm
      · simpa using (kummerLargeFun_sub_one_right a (b + 1) hz).symm
  -- lowering `a`
  obtain ⟨n, hn⟩ := exists_nat_gt (-a.re)
  induction n generalizing a b with
  | zero => exact hb (by simpa using hn) b
  | succ n ih =>
    have hn' : -(a + 1).re < n := by rw [add_re, one_re]; push_cast at hn; linarith
    refine ((hasAsymptoticExpansion_pow_inv_mul (hz.mono fun _ => inv_ne_zero)
      ((ih (a + 1) b hn').sub (ih (a + 1) (b + 1) hn')) ?_).congr_coeff fun s => ?_).congr'
        (hz.mono fun z hz => ?_)
    · simp [kummerLargeCoeff_zero]
    · simpa using (kummerLargeCoeff_sub_one_left (a + 1) b s).symm
    · simpa using (kummerLargeFun_sub_one_left (a + 1) b hz).symm

/-! ### The expansion -/

/-- **The large-argument expansion of Kummer's function** (DLMF 13.7.1, regularized): for all
complex `a`, `b` and every `δ > 0`,
`𝐌(a, b, z) ∼ e^z z^{a - b} / Γ(a) ∑ (1 - a)ₛ (b - a)ₛ / s! z^{-s}` as `z → ∞` in
`|ph z| ≤ π/2 - δ`, with principal powers. If `a` is a nonpositive integer, all coefficients vanish
and the statement is that the polynomial `𝐌(a, b, z)` is `O(e^z z^{a - b - N})` for every `N`. -/
theorem hasAsymptoticExpansion_regularizedHGFun_singleton (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ})
      (fun s z => exp z * z ^ (a - b - s))
      (fun s => (ascPochhammer ℂ s).eval (1 - a) * (ascPochhammer ℂ s).eval (b - a) /
        (s ! * Gamma a))
      (regularizedHGFun {a} {b}) := by
  have hz : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π / 2 - δ}, z ≠ 0 :=
    mem_inf_of_left (eventually_ne_cobounded 0)
  refine (((hasAsymptoticExpansion_kummerLargeFun a b hδ).smul_left
    fun z => exp z * z ^ (a - b)).congr_scale fun s => hz.mono fun z hz => ?_).congr'
      (hz.mono fun z hz => ?_)
  · dsimp only
    rw [cpow_sub _ (s : ℂ) hz, cpow_natCast, inv_pow]
    ring
  · have hp : z ^ (a - b) * z ^ (b - a) = 1 := by
      rw [← cpow_add _ _ hz, sub_add_sub_cancel, sub_self, cpow_zero]
    have he : exp z * exp (-z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    simp only [smul_eq_mul, kummerLargeFun]
    linear_combination regularizedHGFun {a} {b} z * (z ^ (a - b) * z ^ (b - a) * he + hp)

/-- **The large-argument expansion of Kummer's function on the positive axis** (DLMF 13.7.1,
regularized): the expansion of `Complex.hasAsymptoticExpansion_regularizedHGFun_singleton` as
`x → +∞`. -/
theorem hasAsymptoticExpansion_regularizedHGFun_singleton_ofReal (a b : ℂ) :
    HasAsymptoticExpansion atTop (fun s (x : ℝ) => exp x * (x : ℂ) ^ (a - b - s))
      (fun s => (ascPochhammer ℂ s).eval (1 - a) * (ascPochhammer ℂ s).eval (b - a) /
        (s ! * Gamma a))
      fun x : ℝ => regularizedHGFun {a} {b} x :=
  (hasAsymptoticExpansion_regularizedHGFun_singleton a b (half_pos Real.pi_pos)).comp_tendsto
    (tendsto_inf.2 ⟨RCLike.tendsto_ofReal_atTop_cobounded ℂ, tendsto_principal.2 <|
      (eventually_ge_atTop 0).mono fun x hx => by simp [arg_ofReal_of_nonneg hx]⟩)

/-- **The remainder in the large-argument expansion of Kummer's function** (DLMF 13.7.1,
regularized): `𝐌(a, b, z) = e^z z^{a - b} / Γ(a) ∑_{s < N} (1 - a)ₛ (b - a)ₛ / s! z^{-s}
+ O(e^z z^{a - b - N})` as `z → ∞` in `|ph z| ≤ π/2 - δ`, for all complex `a`, `b` and every `N`.
Multiplication by `Γ(b)` gives the statement for `M(a, b, z)`. -/
theorem isBigO_regularizedHGFun_singleton_sub_sum (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z => regularizedHGFun {a} {b} z - exp z * z ^ (a - b) / Gamma a *
        ∑ s ∈ Finset.range N, (ascPochhammer ℂ s).eval (1 - a) * (ascPochhammer ℂ s).eval (b - a) /
          s ! * z⁻¹ ^ s)
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}] fun z => exp z * z ^ (a - b - N) := by
  refine ((hasAsymptoticExpansion_regularizedHGFun_singleton a b hδ).isBigO N).congr' ?_
    EventuallyEq.rfl
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded 0)] with z hz
  rw [Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [cpow_sub _ (s : ℂ) hz, cpow_natCast, inv_pow, smul_eq_mul, ← div_div]
  ring

/-! ### The leading term -/

/-- **The leading behaviour of Kummer's function** (DLMF 13.2.23): for all complex `a`, `b`,
`e^{-z} z^{b - a} 𝐌(a, b, z) → 1/Γ(a)` as `z → ∞` in `|ph z| ≤ π/2 - δ`. The limit is `0` if `a`
is a nonpositive integer. -/
theorem tendsto_exp_neg_mul_cpow_mul_regularizedHGFun_singleton (a b : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun z => exp (-z) * z ^ (b - a) * regularizedHGFun {a} {b} z)
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}) (𝓝 (Gamma a)⁻¹) := by
  rw [← kummerLargeCoeff_zero a b]
  exact (hasAsymptoticExpansion_kummerLargeFun a b hδ).tendsto_coeff_zero_of_pow
    (tendsto_inv₀_cobounded.mono_left inf_le_left)

/-- **The leading behaviour of Kummer's function** (DLMF 13.2.23), as an asymptotic equivalence: if
`a` is not a nonpositive integer, then `𝐌(a, b, z) ∼ e^z z^{a - b} / Γ(a)` as `z → ∞` in
`|ph z| ≤ π/2 - δ`. -/
theorem isEquivalent_regularizedHGFun_singleton {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (b : ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    regularizedHGFun {a} {b} ~[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}]
      fun z => exp z * z ^ (a - b) / Gamma a := by
  have hG : Gamma a ≠ 0 := Gamma_ne_zero ha
  have hz : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 {z : ℂ | |arg z| ≤ π / 2 - δ}, z ≠ 0 :=
    mem_inf_of_left (eventually_ne_cobounded 0)
  refine (isEquivalent_iff_tendsto_one (hz.mono fun z hz => div_ne_zero (mul_ne_zero (exp_ne_zero z)
    fun h => hz ((cpow_eq_zero_iff _ _).1 h).1) hG)).2 ?_
  have h := (tendsto_exp_neg_mul_cpow_mul_regularizedHGFun_singleton a b hδ).mul_const (Gamma a)
  rw [inv_mul_cancel₀ hG] at h
  refine h.congr fun z => ?_
  rw [Pi.div_apply, exp_neg, ← neg_sub a b, cpow_neg, div_div_eq_mul_div, div_eq_mul_inv _ (_ * _),
    mul_inv]
  ring

end Complex
