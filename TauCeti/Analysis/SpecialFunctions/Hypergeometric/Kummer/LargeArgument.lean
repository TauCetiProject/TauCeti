/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Asymptotics.Expansion.PowerSeries
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.LaplaceTransform.Watson.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Relations
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.EulerIntegral
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Large-argument expansion of Kummer's function

Let `𝐌(a, b, z)` be Olver's regularized Kummer function `Complex.regularizedHGFun {a} {b} z`.
For `b ∉ {0, -1, …}`, `M(a, b, z) = Γ(b) 𝐌(a, b, z)`. For all complex `a`, `b` and every `δ > 0`,

`𝐌(a, b, z) ∼ e^z z^{a - b} / Γ(a) ∑ (1 - a)ₛ (b - a)ₛ / s! z^{-s}`

as `z → ∞` in the sector `|ph z| ≤ π/2 - δ`.
This extends the positive-axis expansion of DLMF 13.7.1 for `a ∉ {0, -1, …}` to the sector
and to all `a`. For `0 < re a < re b` it follows from Watson's lemma for Euler's integral,
reflected in `t ↦ 1 - t`. The normalized function
`f(a, b) = e^{-z} z^{b - a} 𝐌(a, b, z)` satisfies the contiguous relations

`f(a, b - 1) = f(a, b) + z⁻¹ ((b - 1) f(a, b) - (b - a) f(a, b + 1))`,
`f(a - 1, b) = z (f(a, b) - f(a, b + 1))`,

which extend the expansion first to all `b` and then to all `a`. In the second relation the leading
coefficients `1/Γ(a)` cancel.

If `a` is a nonpositive integer, then `1/Γ(a) = 0`, all coefficients vanish, and the expansion only
says that the polynomial `𝐌(a, b, z)` is `O(e^z z^{a - b - N})` for every `N`. The equivalence
with the leading term (DLMF 13.2.23) needs `a ∉ {0, -1, …}`.
For `a = -1`, `b = 1` the function is `1 - z`.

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
  have h := ascPochhammer_eval_succ s (b - a)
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
    rw [hq, integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet, Iio_inter_Ioi,
      ← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact betaIntegral_convergent hba ha
  have h := hasAsymptoticExpansion_laplace_sector_of_re_pos (α := fun s : ℕ => b - a + s)
    (c := fun s => (ascPochhammer ℂ s).eval (1 - a) / s !) (σ := 0)
    (fun s => by rw [add_re, natCast_re]; positivity) hδ hint
    (fun N => by
      have h := isBigO_cpow_mul_one_sub_cpow_sub_sum (b - a) (a - 1) N
      rw [neg_sub] at h
      refine h.congr' ?_ EventuallyEq.rfl
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht
      simp only [hq, indicator_of_mem ht])
  refine (((h.smul_left fun z => (Gamma a * Gamma (b - a))⁻¹ * z ^ (b - a)).smul_scale
    (κ := fun _ => (Gamma a * Gamma (b - a))⁻¹) fun s => ?_).congr_coeff fun s => ?_).congr' ?_
  · filter_upwards [mem_inf_of_left (eventually_ne_cobounded 0)] with z hz
    rw [mul_assoc, ← cpow_add _ _ hz, show b - a + -(b - a + s) = -(s : ℂ) by ring]
    simp [cpow_neg, inv_pow]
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
      rw [Set.indicator_mul_left, mul_comm, hq]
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
      have h := (h₁.const_smul b).sub (h₂.const_smul (b + 1 - a))
      refine ((h₁.add (h.mul_self_pow hw)).congr_coeff fun s => ?_).congr'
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
    have h := (ih (a + 1) b hn').sub (ih (a + 1) (b + 1) hn')
    refine ((h.inv_mul_pow (hz.mono fun _ => inv_ne_zero) ?_).congr_coeff fun s => ?_).congr'
        (hz.mono fun z hz => ?_)
    · simp [kummerLargeCoeff_zero]
    · simpa using (kummerLargeCoeff_sub_one_left (a + 1) b s).symm
    · simpa using (kummerLargeFun_sub_one_left (a + 1) b hz).symm

/-! ### The expansion -/

/-- **The large-argument expansion of Kummer's function** (extending DLMF 13.7.1 to a sector)
for all complex `a`, `b` and every `δ > 0`,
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
    (by simpa only [sub_self] using tendsto_ofReal_atTop_cobounded_sector le_rfl)

/-- **The remainder in the large-argument expansion of Kummer's function** (extending DLMF 13.7.1
to a sector): `𝐌(a, b, z) = e^z z^{a - b} / Γ(a) ∑_{s < N} (1 - a)ₛ (b - a)ₛ / s! z^{-s}
+ O(e^z z^{a - b - N})` as `z → ∞` in `|ph z| ≤ π/2 - δ`, for all complex `a`, `b` and every `N`.
For `b ∉ {0, -1, …}`, multiplication by `Γ(b)` gives the statement for `M(a, b, z)`. -/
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
  refine isEquivalent_of_tendsto_one ?_
  have h := (tendsto_exp_neg_mul_cpow_mul_regularizedHGFun_singleton a b hδ).mul_const (Gamma a)
  rw [inv_mul_cancel₀ hG] at h
  refine h.congr fun z => ?_
  rw [exp_neg, ← neg_sub a b, cpow_neg]
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv, inv_inv]
  ring

end Complex
