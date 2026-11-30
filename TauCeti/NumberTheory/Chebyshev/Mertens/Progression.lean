/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.Chebyshev.LogPsiAP
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.Analysis.SpecialFunctions.Integrals.Log.Tail
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.Chebyshev.Mertens.WeightedTail
import TauCeti.NumberTheory.Chebyshev.PrimeNumberTheorem
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.PrimeNumberTheorem

/-!
# Mertens' constant and exact transfer in arithmetic progressions

For a modulus `q : ℕ` and a residue class `a : ZMod q`, the Mertens progression constant
`Chebyshev.mertensProgressionConstant q a` (`C(q, a)`) is the limit as `x → ∞` of
`Chebyshev.logPsiAP q a x - Real.log x / q.totient`.

For every reduced residue class `IsUnit a`, the prime number theorem in fixed progressions with
logarithmic-power saving (`Chebyshev.exists_abs_psiAP_sub_div_totient_le_div_log_pow`) makes the
weighted error `(psiAP q a t - t / q.totient) / t ^ 2` integrable on `(y, ∞)` for every `y > 0`,
so the limit exists and equals

`C(q, a) = φ(q)⁻¹ + ∫ t in Ioi 1, (psiAP q a t - t / q.totient) / t ^ 2`.

Subtracting this identity from the Abel summation formula
`Chebyshev.logPsiAP_eq_mul_log_add_sub_integral` gives the exact transfer identity

`logPsiAP q a x - log x / φ(q) - C(q, a) - (ψ(x; q, a) - x / φ(q)) / x =`
`  -∫_{x}^{∞} (ψ(t; q, a) - t / φ(q)) / t² dt`

and the corresponding weighted tail bound. Expanding `logPsiAP` by Dirichlet characters,
splitting off the principal character (whose limit is
`DirichletCharacter.tendsto_sum_one_mul_vonMangoldt_div_sub_log`), and applying
`DirichletCharacter.tendsto_sum_mul_vonMangoldt_div` to each nonprincipal character establishes
Ramaré's closed form:

`C(q, a) = -φ(q)⁻¹ * (γ + ∑_{p ∣ q} log p / (p - 1) + ∑_{χ ≠ 1} conj (χ a) * (L′/L)(1, χ))`.

For non-unit classes, `Chebyshev.tendsto_logPsiAP_sub_log_div_atBot_of_not_isUnit` (in
`TauCeti/NumberTheory/Chebyshev/LogPsiAP.lean`) shows that the centered sum diverges to `-∞`.

## Main definitions

* `Chebyshev.mertensProgressionConstant`: the limit `C(q, a)` of `logPsiAP q a x - log x / φ(q)`.

## Main results

* `Chebyshev.integrableOn_psiAP_sub_div_totient_div_sq`: weighted integrability of the
  progression error above any `y > 0`.
* `Chebyshev.mertensProgressionConstant_eq_inv_totient_add_integral`,
  `Chebyshev.tendsto_logPsiAP_sub_log_div_totient`: existence and integral representation of
  `C(q, a)`.
* `Chebyshev.logPsiAP_sub_log_div_sub_mertensProgressionConstant_sub_eq`,
  `Chebyshev.abs_logPsiAP_sub_log_div_sub_mertensProgressionConstant_le`,
  `Chebyshev.abs_logPsiAP_sub_log_div_sub_mertensProgressionConstant_le_of_inv_log_sq`: the exact
  transfer identity and tail bounds.
* `Chebyshev.ofReal_mertensProgressionConstant_eq`, `Chebyshev.mertensProgressionConstant_eq`:
  Ramaré's closed form for `C(q, a)`.
* `Chebyshev.sum_mertensProgressionConstant_isUnit`, `Chebyshev.mertensProgressionConstant_one`,
  `Chebyshev.mertensProgressionConstant_two_one`,
  `Chebyshev.mertensProgressionConstant_four_one_add_three`,
  `Chebyshev.ofReal_mertensProgressionConstant_four_three_sub_one`,
  `Chebyshev.mertensProgressionConstant_four_three_sub_one`: sum over reduced classes and
  evaluations at moduli `1`, `2`, and `4`.

## References

* O. Ramaré, *Sur un théorème de Mertens*, Manuscripta Math. 108 (2002), Corollaire 1.
-/

public section

open ArithmeticFunction Complex Filter Finset MeasureTheory Set
open scoped Topology

namespace Chebyshev

/-! ### Definition, integrability, and existence -/

/-- The Mertens constant `C(q, a)` of the arithmetic progression `n ≡ a (mod q)`, defined as the
limit of `logPsiAP q a x - log x / φ(q)` as `x → ∞`. For `q ≥ 1` and a reduced residue class `a`,
the limit exists and equals `1 / φ(q) + ∫_{1}^{∞} (ψ(t; q, a) - t / φ(q)) / t² dt`. -/
noncomputable def mertensProgressionConstant (q : ℕ) (a : ZMod q) : ℝ :=
  limUnder atTop fun x : ℝ ↦ logPsiAP q a x - Real.log x / q.totient

/-- Defining equation of `Chebyshev.mertensProgressionConstant`. -/
theorem mertensProgressionConstant_def (q : ℕ) (a : ZMod q) :
    mertensProgressionConstant q a =
      limUnder atTop fun x : ℝ ↦ logPsiAP q a x - Real.log x / q.totient := (rfl)

/-- For a reduced residue class `a` modulo `q`, the weighted progression error
`(ψ(t; q, a) - t / φ(q)) / t²` is integrable on `(y, ∞)` for every `y > 0`. -/
theorem integrableOn_psiAP_sub_div_totient_div_sq {q : ℕ} {a : ZMod q} (ha : IsUnit a)
    {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun t : ℝ ↦ (psiAP q a t - t / q.totient) / t ^ 2) (Ioi y) := by
  obtain ⟨C, _, hC⟩ := exists_abs_psiAP_sub_div_totient_le_div_log_pow q 2
  have hlarge : IntegrableOn (fun t : ℝ ↦ (psiAP q a t - t / q.totient) / t ^ 2) (Ioi 3) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ psiAP q a t - t / q.totient)
        (volume.restrict (Ioi 3)) :=
      ((psiAP_mono q a).measurable.sub (measurable_id.div_const _)).aestronglyMeasurable
    have hbound := TauCeti.integrableOn_Ioi_inv_sq_smul_of_log_pow (n := 0) (x := 3) (C := C)
      (by norm_num) hmeas fun t ht ↦ hC a ha t (mem_Ioi.1 ht).le
    refine hbound.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [smul_eq_mul, inv_mul_eq_div]
  rcases le_or_gt 3 y with hy3 | hy3
  · exact hlarge.mono_set (Ioi_subset_Ioi hy3)
  · have hc : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (uIcc y 3) :=
      (continuousOn_id.pow 2).inv₀ fun t ht ↦
        pow_ne_zero 2 (ordConnected_Ioi.uIcc_subset hy (by norm_num) ht).ne'
    have hsmall : IntegrableOn (fun t : ℝ ↦ (psiAP q a t - t / q.totient) / t ^ 2) (Ioc y 3) := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hy3.le).1 ?_
      simpa only [div_eq_mul_inv] using
        ((psiAP_mono q a).intervalIntegrable.sub
          (Continuous.intervalIntegrable (by fun_prop) y 3)).mul_continuousOn hc
    rw [← Ioc_union_Ioi_eq_Ioi hy3.le]
    exact hsmall.union hlarge

private theorem tendsto_logPsiAP_sub_log_div_totient_add_integral {q : ℕ} {a : ZMod q}
    (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ logPsiAP q a x - Real.log x / q.totient) atTop
      (𝓝 ((q.totient : ℝ)⁻¹ + ∫ t in Ioi (1 : ℝ), (psiAP q a t - t / q.totient) / t ^ 2)) := by
  have hI : IntegrableOn (fun t : ℝ ↦ (psiAP q a t - (q.totient : ℝ)⁻¹ * t) / t ^ 2) (Ioi 1) := by
    simpa only [inv_mul_eq_div] using integrableOn_psiAP_sub_div_totient_div_sq ha zero_lt_one
  have hlim := (tendsto_logPsiAP_sub_mul_log_sub hI).add
    ((tendsto_psiAP_div ha).sub_const (q.totient : ℝ)⁻¹)
  simpa only [sub_self, add_zero, sub_add_cancel, inv_mul_eq_div] using hlim

/-- For a reduced residue class `a` modulo `q`, `mertensProgressionConstant q a` equals
`φ(q)⁻¹ + ∫_{1}^{∞} (ψ(t; q, a) - t / φ(q)) / t² dt`. -/
theorem mertensProgressionConstant_eq_inv_totient_add_integral {q : ℕ} {a : ZMod q}
    (ha : IsUnit a) :
    mertensProgressionConstant q a =
      (q.totient : ℝ)⁻¹ + ∫ t in Ioi (1 : ℝ), (psiAP q a t - t / q.totient) / t ^ 2 :=
  (tendsto_logPsiAP_sub_log_div_totient_add_integral ha).limUnder_eq

/-- For a reduced residue class `a` modulo `q`, `logPsiAP q a x - log x / φ(q)` converges
to `mertensProgressionConstant q a` as `x → ∞`. -/
theorem tendsto_logPsiAP_sub_log_div_totient {q : ℕ} {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ logPsiAP q a x - Real.log x / q.totient) atTop
      (𝓝 (mertensProgressionConstant q a)) := by
  rw [mertensProgressionConstant_eq_inv_totient_add_integral ha]
  exact tendsto_logPsiAP_sub_log_div_totient_add_integral ha

/-! ### Exact transfer and tail bounds -/

/-- **Exact transfer for the logarithmic progression sum.** For a reduced residue class `a`
modulo `q` and every `x > 0`, subtracting `log x / φ(q)`, `C(q, a)`, and the normalized endpoint
error `(ψ(x; q, a) - x / φ(q)) / x` leaves `-∫_{x}^{∞} (ψ(t; q, a) - t / φ(q)) / t² dt`. -/
theorem logPsiAP_sub_log_div_sub_mertensProgressionConstant_sub_eq {q : ℕ} {a : ZMod q}
    (ha : IsUnit a) {x : ℝ} (hx : 0 < x) :
    logPsiAP q a x - Real.log x / q.totient - mertensProgressionConstant q a -
        (psiAP q a x - x / q.totient) / x =
      -∫ t in Ioi x, (psiAP q a t - t / q.totient) / t ^ 2 := by
  have hI : IntegrableOn (fun t : ℝ ↦ (psiAP q a t - (q.totient : ℝ)⁻¹ * t) / t ^ 2) (Ioi 1) := by
    simpa only [inv_mul_eq_div] using integrableOn_psiAP_sub_div_totient_div_sq ha zero_lt_one
  have hid := logPsiAP_eq_mul_log_add_sub_integral hx hI
  simp only [inv_mul_eq_div] at hid
  rw [hid, mertensProgressionConstant_eq_inv_totient_add_integral ha]
  ring

/-- **Tail bound for the logarithmic progression sum.** If `a` is a unit modulo `q`, `x > 0`, and
`|ψ(t; q, a) - t / φ(q)| ≤ ε(t) t / φ(q)` for all `t > x` with `ε(t) / t` integrable on
`(x, ∞)`, then
`|logPsiAP q a x - log x / φ(q) - C(q, a)| ≤`
`|ψ(x; q, a) - x / φ(q)| / x + φ(q)⁻¹ ∫_{x}^{∞} ε(t) / t dt`. -/
theorem abs_logPsiAP_sub_log_div_sub_mertensProgressionConstant_le {q : ℕ} {a : ZMod q}
    (ha : IsUnit a) {ε : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hε : IntegrableOn (fun t : ℝ ↦ ε t / t) (Ioi x))
    (hE : ∀ t ∈ Ioi x, |psiAP q a t - t / q.totient| ≤ ε t * t / q.totient) :
    |logPsiAP q a x - Real.log x / q.totient - mertensProgressionConstant q a| ≤
      |psiAP q a x - x / q.totient| / x + (q.totient : ℝ)⁻¹ * ∫ t in Ioi x, ε t / t := by
  have htr := logPsiAP_sub_log_div_sub_mertensProgressionConstant_sub_eq ha hx
  have heq : logPsiAP q a x - Real.log x / q.totient - mertensProgressionConstant q a =
      (psiAP q a x - x / q.totient) / x - ∫ t in Ioi x, (psiAP q a t - t / q.totient) / t ^ 2 := by
    linarith
  have htail : |∫ t in Ioi x, (psiAP q a t - t / q.totient) / t ^ 2| ≤
      (q.totient : ℝ)⁻¹ * ∫ t in Ioi x, ε t / t := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hε.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht₀ : 0 < t := hx.trans ht
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
    refine (div_le_div_of_nonneg_right (hE t ht) (sq_nonneg t)).trans_eq ?_
    by_cases hφ : (q.totient : ℝ) = 0
    · simp [hφ]
    · field_simp [ht₀.ne', hφ]
  rw [heq]
  refine (abs_sub _ _).trans (add_le_add ?_ htail)
  rw [abs_div, abs_of_pos hx]

/-- Specialization of `Chebyshev.abs_logPsiAP_sub_log_div_sub_mertensProgressionConstant_le` to
a relative error `η / log² t` on `(x, ∞)` for `x > 1`. -/
theorem abs_logPsiAP_sub_log_div_sub_mertensProgressionConstant_le_of_inv_log_sq
    {q : ℕ} {a : ZMod q} (ha : IsUnit a) {η x : ℝ} (hx : 1 < x)
    (hE : ∀ t ∈ Ioi x, |psiAP q a t - t / q.totient| ≤ η * t / (q.totient * Real.log t ^ 2)) :
    |logPsiAP q a x - Real.log x / q.totient - mertensProgressionConstant q a| ≤
      |psiAP q a x - x / q.totient| / x + η / (q.totient * Real.log x) := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have htr := logPsiAP_sub_log_div_sub_mertensProgressionConstant_sub_eq ha hx₀
  have htail : |∫ t in Ioi x, (psiAP q a t - t / q.totient) / t ^ 2| ≤
      η / (q.totient * Real.log x) := by
    have hnorm := TauCeti.norm_integral_Ioi_inv_sq_smul_le_of_log_rpow
      (f := fun t ↦ psiAP q a t - t / q.totient) hx zero_lt_one (C := η / q.totient) fun t ht ↦ ?_
    · rw [Real.rpow_neg_one, div_one] at hnorm
      simpa only [smul_eq_mul, inv_mul_eq_div, Real.norm_eq_abs, div_eq_mul_inv] using
        hnorm.trans_eq (by ring)
    · have hexp : (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (Real.log_pos (hx.trans ht)).le, Real.rpow_natCast, Real.norm_eq_abs]
      exact (hE t ht).trans_eq (by ring)
  calc
    |logPsiAP q a x - Real.log x / q.totient - mertensProgressionConstant q a|
      = |(psiAP q a x - x / q.totient) / x -
          ∫ t in Ioi x, (psiAP q a t - t / q.totient) / t ^ 2| := by
          congr 1; linarith
    _ ≤ |(psiAP q a x - x / q.totient) / x| +
          |∫ t in Ioi x, (psiAP q a t - t / q.totient) / t ^ 2| := abs_sub _ _
    _ ≤ |psiAP q a x - x / q.totient| / x + η / (q.totient * Real.log x) := by
          rw [abs_div, abs_of_pos hx₀]
          gcongr

/-! ### Ramaré's closed form -/

open Classical in
private theorem ofReal_logPsiAP_sub_log_div_eq {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    (x : ℝ) :
    ((logPsiAP q a x - Real.log x / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        (((1 : DirichletCharacter ℂ q) a⁻¹ *
          ((∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ) / n) -
            (Real.log x : ℂ))) +
          ∑ χ : DirichletCharacter ℂ q with χ ≠ 1,
            χ a⁻¹ * ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ) / n) := by
  have h1 : (1 : DirichletCharacter ℂ q) a⁻¹ = 1 :=
    MulChar.one_apply (IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit a ha))
  have hsplit : ∑ χ : DirichletCharacter ℂ q,
        χ a⁻¹ * ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ) / n =
      (1 : DirichletCharacter ℂ q) a⁻¹ *
          ∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ) / n +
        ∑ χ : DirichletCharacter ℂ q with χ ≠ 1,
          χ a⁻¹ * ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ) / n := by
    rw [← sum_filter_add_sum_filter_not (Finset.univ : Finset (DirichletCharacter ℂ q)) (· = 1)]
    congr 1
    rw [Finset.filter_eq' _ (1 : DirichletCharacter ℂ q),
      ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ _)), sum_singleton]
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast, logPsiAP_eq_sum_char ha x,
    hsplit, h1]
  ring

open Classical in
/-- **Ramaré's closed form for the Mertens progression constant** (complex form). For `q ≥ 1` and
a reduced residue class `a` modulo `q`,
`C(q, a) = -φ(q)⁻¹ (γ + ∑_{p ∣ q} log p / (p - 1) + ∑_{χ ≠ 1} conj (χ a) (L′/L)(1, χ))`. -/
theorem ofReal_mertensProgressionConstant_eq {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    (mertensProgressionConstant q a : ℂ) =
      -(q.totient : ℂ)⁻¹ * ((Real.eulerMascheroniConstant : ℂ) +
        ∑ p ∈ q.primeFactors, (Real.log p / ((p : ℝ) - 1) : ℂ) +
        ∑ χ : DirichletCharacter ℂ q with χ ≠ 1,
          starRingEnd ℂ (χ a) * logDeriv χ.LFunction 1) := by
  -- Limit of the normalized progression sum.
  have hleft : Tendsto (fun x : ℝ ↦ ((logPsiAP q a x - Real.log x / q.totient : ℝ) : ℂ)) atTop
      (𝓝 (mertensProgressionConstant q a : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_logPsiAP_sub_log_div_totient ha)
  have h1 : (1 : DirichletCharacter ℂ q) a⁻¹ = 1 :=
    MulChar.one_apply (IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit a ha))
  -- Combine the principal and nonprincipal character limits.
  have hterm : Tendsto (fun x : ℝ ↦
      ((1 : DirichletCharacter ℂ q) a⁻¹ *
        ((∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ) / n) - (Real.log x : ℂ))) +
        ∑ χ : DirichletCharacter ℂ q with χ ≠ 1,
          χ a⁻¹ * ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ) / n) atTop
      (𝓝 ((1 : ℂ) * (-(Real.eulerMascheroniConstant : ℂ) -
        ∑ p ∈ q.primeFactors, (Real.log p / ((p : ℝ) - 1) : ℂ)) +
        ∑ χ : DirichletCharacter ℂ q with χ ≠ 1, χ a⁻¹ * (-logDeriv χ.LFunction 1))) := by
    refine ((tendsto_const_nhds.mul
      (DirichletCharacter.tendsto_sum_one_mul_vonMangoldt_div_sub_log q)).congr
      fun x ↦ by rw [h1]).add ?_
    refine tendsto_finsetSum _ fun χ hχ ↦ ?_
    exact tendsto_const_nhds.mul (χ.tendsto_sum_mul_vonMangoldt_div (mem_filter.mp hχ).2)
  -- Equate limits via the character expansion and rewrite `χ a⁻¹` as `conj (χ a)`.
  have heq := tendsto_nhds_unique hleft
    ((hterm.const_mul (q.totient : ℂ)⁻¹).congr fun x ↦ (ofReal_logPsiAP_sub_log_div_eq ha x).symm)
  rw [heq]
  have hconj : ∑ χ : DirichletCharacter ℂ q with χ ≠ 1, χ a⁻¹ * (-logDeriv χ.LFunction 1) =
      -∑ χ : DirichletCharacter ℂ q with χ ≠ 1, starRingEnd ℂ (χ a) * logDeriv χ.LFunction 1 := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun χ _ ↦ ?_
    rw [← RCLike.star_def, MulChar.star_apply', χ.inv_apply_of_isUnit ha]
    ring
  rw [hconj]
  ring

open Classical in
/-- **Ramaré's closed form for the Mertens progression constant** (real form). -/
theorem mertensProgressionConstant_eq {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    mertensProgressionConstant q a =
      -(q.totient : ℝ)⁻¹ * (Real.eulerMascheroniConstant +
        ∑ p ∈ q.primeFactors, Real.log p / (p - 1) +
        ∑ χ : DirichletCharacter ℂ q with χ ≠ 1,
          (starRingEnd ℂ (χ a) * logDeriv χ.LFunction 1).re) := by
  have h := congrArg Complex.re (ofReal_mertensProgressionConstant_eq ha)
  have hcast : -(q.totient : ℂ)⁻¹ = (((-(q.totient : ℝ)⁻¹ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hsumcast :
      (Real.eulerMascheroniConstant : ℂ) +
          ∑ p ∈ q.primeFactors, (Real.log p / ((p : ℝ) - 1) : ℂ) =
        (((Real.eulerMascheroniConstant +
          ∑ p ∈ q.primeFactors, Real.log p / (p - 1) : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_one]
  rw [Complex.ofReal_re, hcast, Complex.re_ofReal_mul, Complex.add_re, hsumcast, Complex.ofReal_re,
    Complex.re_sum] at h
  exact h

/-- Summing the Mertens progression constant over all reduced residue classes modulo `q ≥ 1`
gives `-γ - ∑_{p ∣ q} log p / (p - 1)`. -/
theorem sum_mertensProgressionConstant_isUnit (q : ℕ) [NeZero q] :
    ∑ a : ZMod q with IsUnit a, mertensProgressionConstant q a =
      -Real.eulerMascheroniConstant - ∑ p ∈ q.primeFactors, Real.log p / (p - 1) := by
  have hleft : Tendsto (fun x : ℝ ↦
      ∑ a : ZMod q with IsUnit a, (logPsiAP q a x - Real.log x / q.totient)) atTop
      (𝓝 (∑ a : ZMod q with IsUnit a, mertensProgressionConstant q a)) :=
    tendsto_finsetSum _ fun a ha ↦ tendsto_logPsiAP_sub_log_div_totient (mem_filter.mp ha).2
  have hright : Tendsto (fun x : ℝ ↦
      ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x) -
        ∑ a : ZMod q with ¬IsUnit a, logPsiAP q a x) atTop
      (𝓝 (-Real.eulerMascheroniConstant - ∑ p ∈ q.primeFactors, Real.log p / (p - 1))) :=
    tendsto_sum_vonMangoldt_div_sub_log.sub (tendsto_sum_logPsiAP_not_isUnit q)
  have hcard : (#(Finset.univ.filter (fun a : ZMod q ↦ IsUnit a)) : ℝ) = q.totient := by
    exact_mod_cast ZMod.card_filter_isUnit q
  have hφ : (q.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hident (x : ℝ) :
      ∑ a : ZMod q with IsUnit a, (logPsiAP q a x - Real.log x / q.totient) =
        ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x) -
          ∑ a : ZMod q with ¬IsUnit a, logPsiAP q a x := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard, mul_div_cancel₀ _ hφ,
      ← sum_logPsiAP (q := q) x,
      ← sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod q)) IsUnit
        (fun a ↦ logPsiAP q a x)]
    ring
  exact tendsto_nhds_unique (hleft.congr hident) hright

/-! ### Explicit evaluations at small moduli -/

/-- At level one, `mertensProgressionConstant 1 a = -γ`. -/
@[simp]
theorem mertensProgressionConstant_one (a : ZMod 1) :
    mertensProgressionConstant 1 a = -Real.eulerMascheroniConstant := by
  have h := sum_mertensProgressionConstant_isUnit 1
  have hfilt : (Finset.univ.filter (fun b : ZMod 1 ↦ IsUnit b)) = {a} := by
    ext b
    exact ⟨fun _ ↦ mem_singleton.mpr (Subsingleton.elim b a),
      fun _ ↦ mem_filter.mpr ⟨Finset.mem_univ _, isUnit_of_subsingleton b⟩⟩
  simp only [hfilt, sum_singleton, Nat.primeFactors_one, sum_empty, sub_zero] at h
  exact h

/-- At level two, `mertensProgressionConstant 2 1 = -γ - log 2`. -/
theorem mertensProgressionConstant_two_one :
    mertensProgressionConstant 2 1 = -Real.eulerMascheroniConstant - Real.log 2 := by
  have h := sum_mertensProgressionConstant_isUnit 2
  have hfilt : (Finset.univ.filter (fun b : ZMod 2 ↦ IsUnit b)) = {1} := by decide
  rw [hfilt, sum_singleton, Nat.prime_two.primeFactors, sum_singleton] at h
  norm_num at h
  exact h

/-- The two reduced classes modulo `4` sum to `-γ - log 2 = C(2, 1)`. -/
theorem mertensProgressionConstant_four_one_add_three :
    mertensProgressionConstant 4 1 + mertensProgressionConstant 4 3 =
      -Real.eulerMascheroniConstant - Real.log 2 := by
  have h := sum_mertensProgressionConstant_isUnit 4
  have hfilt : (Finset.univ.filter (fun b : ZMod 4 ↦ IsUnit b)) = {1, 3} := by decide
  have h13 : (1 : ZMod 4) ≠ 3 := by decide
  have hp4 : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow 2 two_ne_zero,
      Nat.prime_two.primeFactors]
  rw [hfilt, sum_pair h13, hp4, sum_singleton] at h
  norm_num at h
  exact h

open Classical in
private theorem level_four_ne_one_facts {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    (Finset.univ.filter fun χ' : DirichletCharacter ℂ 4 ↦ χ' ≠ 1) = {χ} ∧ χ 3 = -1 := by
  have hcard : Fintype.card (DirichletCharacter ℂ 4) = 2 := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 4]
    decide
  have hsub : (Finset.univ.filter fun χ' : DirichletCharacter ℂ 4 ↦ χ' ≠ 1).card = 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  obtain ⟨χ', hχ'⟩ := Finset.card_eq_one.mp hsub
  have hmem : χ ∈ ({χ'} : Finset (DirichletCharacter ℂ 4)) :=
    hχ' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩
  have hfilt : (Finset.univ.filter fun χ' : DirichletCharacter ℂ 4 ↦ χ' ≠ 1) = {χ} := by
    rw [← Finset.mem_singleton.mp hmem] at hχ'
    exact hχ'
  have hsq : χ (3 : ZMod 4) ^ 2 = 1 := by
    rw [← map_pow, show (3 : ZMod 4) ^ 2 = 1 by decide, map_one]
  have hne : χ 3 ≠ 1 := fun h3 ↦
    hχ (DirichletCharacter.ext_of_level_four (by rw [h3, MulChar.one_apply (by decide)]))
  exact ⟨hfilt, (sq_eq_one_iff.mp hsq).resolve_left hne⟩

open Classical in
/-- For the unique nontrivial Dirichlet character `χ` modulo `4`, the difference `C(4, 3) - C(4, 1)`
equals `(L′/L)(1, χ)`. -/
theorem ofReal_mertensProgressionConstant_four_three_sub_one
    {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    (mertensProgressionConstant 4 3 - mertensProgressionConstant 4 1 : ℂ) =
      logDeriv χ.LFunction 1 := by
  obtain ⟨hfilt, hχ3⟩ := level_four_ne_one_facts hχ
  have hC1 := ofReal_mertensProgressionConstant_eq (q := 4) (a := 1) isUnit_one
  have hC3 := ofReal_mertensProgressionConstant_eq (q := 4) (a := 3) (by decide)
  rw [hfilt, sum_singleton, map_one, map_one] at hC1
  rw [hfilt, sum_singleton, hχ3, map_neg, map_one] at hC3
  have hφ : (Nat.totient 4 : ℂ) = 2 := by norm_num [show Nat.totient 4 = 2 by decide]
  rw [hC3, hC1, hφ]
  ring

/-- Real form of `Chebyshev.ofReal_mertensProgressionConstant_four_three_sub_one`. -/
theorem mertensProgressionConstant_four_three_sub_one
    {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    mertensProgressionConstant 4 3 - mertensProgressionConstant 4 1 =
      (logDeriv χ.LFunction 1).re := by
  have h := congrArg Complex.re (ofReal_mertensProgressionConstant_four_three_sub_one hχ)
  simpa using h

end Chebyshev
