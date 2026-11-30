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
import TauCeti.NumberTheory.Chebyshev.Mertens.WeightedTail
import TauCeti.NumberTheory.Chebyshev.PrimeNumberTheorem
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
splitting off the principal character (whose non-unit correction tends to
`∑_{p ∣ q} log p / (p - 1)` by `Chebyshev.tendsto_sum_logPsiAP_not_isUnit`), and applying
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
* `Chebyshev.tendsto_psiAP_div`: `ψ(x; q, a) / x → φ(q)⁻¹` for reduced residue classes.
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
    have hbound := TauCeti.integrableOn_Ioi_inv_sq_smul_of_log_rpow (x := 3) (b := 1) (C := C)
      (by norm_num) zero_lt_one hmeas fun t ht ↦ ?_
    · refine hbound.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [smul_eq_mul, inv_mul_eq_div]
    · have hexp : (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [Real.norm_eq_abs, hexp,
        Real.rpow_neg (Real.log_pos (by linarith [mem_Ioi.1 ht])).le, Real.rpow_natCast,
        ← div_eq_mul_inv]
      exact hC a ha t (mem_Ioi.1 ht).le
  rcases le_or_gt 3 y with hy3 | hy3
  · exact hlarge.mono_set (Ioi_subset_Ioi hy3)
  · have hsmall : IntegrableOn (fun t : ℝ ↦ (psiAP q a t - t / q.totient) / t ^ 2)
        (Ioc y 3) := by
      have hc : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Icc y 3) :=
        ((continuous_id.pow 2).continuousOn).inv₀ fun t (ht : t ∈ Icc y 3) ↦
          pow_ne_zero 2 (hy.trans_le ht.1).ne'
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (psiAP q a t - t / q.totient) / t ^ 2)
          (volume.restrict (Ioc y 3)) :=
        (((psiAP_mono q a).measurable.sub (measurable_id.div_const _)).div
          (measurable_id.pow_const 2)).aestronglyMeasurable
      refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.const_mul
        (psiAP q a 3 + 3 / q.totient)).mono' hmeas
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
      have ht₀ : 0 < t := hy.trans ht.1
      have hsub : |psiAP q a t - t / q.totient| ≤ psiAP q a 3 + 3 / q.totient := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_of_nonneg (psiAP_nonneg q a t)]
          exact psiAP_mono q a ht.2
        · rw [abs_of_nonneg (div_nonneg ht₀.le (Nat.cast_nonneg _))]
          exact div_le_div_of_nonneg_right ht.2 (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hsub (inv_nonneg.mpr (sq_nonneg t))
    rw [← Ioc_union_Ioi_eq_Ioi hy3.le]
    exact hsmall.union hlarge

/-- The prime number theorem in arithmetic progressions in ratio form: for a reduced residue
class `a` modulo `q`, `ψ(x; q, a) / x → φ(q)⁻¹` as `x → ∞`. -/
theorem tendsto_psiAP_div {q : ℕ} {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ psiAP q a x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  obtain ⟨C, _, hC⟩ := exists_abs_psiAP_sub_div_totient_le_div_log_pow q 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop Real.tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have hx₀ : 0 < x := by linarith
  have hE := hC a ha x hx
  rw [pow_one] at hE
  have hsub : psiAP q a x / x - (q.totient : ℝ)⁻¹ = (psiAP q a x - x / q.totient) / x := by
    field_simp
  rw [Real.norm_eq_abs, hsub, abs_div, abs_of_pos hx₀, div_le_iff₀ hx₀]
  exact hE.trans_eq (by ring)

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
  have hεint : IntegrableOn (fun t : ℝ ↦ (η / Real.log t ^ 2) / t) (Ioi x) := by
    have h : IntegrableOn (fun t : ℝ ↦ η * (t⁻¹ * Real.log t ^ (-2 : ℝ))) (Ioi x) :=
      (TauCeti.integrableOn_Ioi_inv_mul_log_rpow hx (b := -2) (by norm_num)).const_mul η
    refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    have hlogt : 0 < Real.log t := Real.log_pos (hx.trans ht)
    rw [Real.rpow_neg hlogt.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hE' : ∀ t ∈ Ioi x, |psiAP q a t - t / q.totient| ≤ (η / Real.log t ^ 2) * t / q.totient :=
    fun t ht ↦ (hE t ht).trans_eq (by ring)
  refine (abs_logPsiAP_sub_log_div_sub_mertensProgressionConstant_le ha hx₀ hεint hE').trans_eq ?_
  have hint : ∫ t in Ioi x, (η / Real.log t ^ 2) / t = η / Real.log x := by
    have heq : (∫ t in Ioi x, (η / Real.log t ^ 2) / t) =
        η * ∫ t in Ioi x, t⁻¹ * Real.log t ^ (-2 : ℝ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hlogt : 0 < Real.log t := Real.log_pos (hx.trans ht)
      rw [Real.rpow_neg hlogt.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [heq, TauCeti.integral_Ioi_inv_mul_log_rpow hx (b := -2) (by norm_num)]
    have hexp : (-2 + 1 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
    ring
  rw [hint]
  ring

/-! ### Ramaré's closed form -/

private theorem starRingEnd_apply_eq_apply_inv {q : ℕ} (χ : DirichletCharacter ℂ q)
    {a : ZMod q} (ha : IsUnit a) :
    starRingEnd ℂ (χ a) = χ a⁻¹ := by
  rw [← RCLike.star_def, MulChar.star_apply', MulChar.inv_apply_eq_inv']
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]

private theorem sum_one_mul_vonMangoldt_div_eq (q : ℕ) [NeZero q] (x : ℝ) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ) / n) =
      (((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) -
        ∑ a : ZMod q with ¬IsUnit a, logPsiAP q a x : ℝ) : ℂ) := by
  have hnot : ∑ a : ZMod q with ¬IsUnit a, logPsiAP q a x =
      ∑ n ∈ Ioc 0 ⌊x⌋₊ with ¬IsUnit ((n : ℕ) : ZMod q), Λ n / n := by
    simp_rw [logPsiAP_def]
    rw [sum_fiberwise_eq_sum_filter]
    simp only [mem_filter, Finset.mem_univ, true_and]
  have hsplit : ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n =
      (∑ n ∈ Ioc 0 ⌊x⌋₊ with IsUnit ((n : ℕ) : ZMod q), Λ n / n) +
        ∑ n ∈ Ioc 0 ⌊x⌋₊ with ¬IsUnit ((n : ℕ) : ZMod q), Λ n / n :=
    (sum_filter_add_sum_filter_not (Ioc 0 ⌊x⌋₊) (fun n ↦ IsUnit ((n : ℕ) : ZMod q))
      (fun n ↦ Λ n / n)).symm
  have hreal : (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - ∑ a : ZMod q with ¬IsUnit a, logPsiAP q a x =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, if IsUnit ((n : ℕ) : ZMod q) then Λ n / n else 0 := by
    rw [hnot, hsplit, add_sub_cancel_right, sum_filter]
  rw [hreal, Complex.ofReal_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases hn : IsUnit ((n : ℕ) : ZMod q)
  · simp [hn, MulChar.one_apply hn]
  · simp [hn, MulChar.map_nonunit _ hn]

private theorem tendsto_sum_one_mul_vonMangoldt_div_sub_log (q : ℕ) [NeZero q] :
    Tendsto (fun x : ℝ ↦
        (∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ) / n) - (Real.log x : ℂ))
      atTop
      (𝓝 (-(Real.eulerMascheroniConstant : ℂ) -
        ∑ p ∈ q.primeFactors, (Real.log p / ((p : ℝ) - 1) : ℂ))) := by
  have hreal : Tendsto (fun x : ℝ ↦
      ((∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x) -
        ∑ a : ZMod q with ¬IsUnit a, logPsiAP q a x) atTop
      (𝓝 (-Real.eulerMascheroniConstant - ∑ p ∈ q.primeFactors, Real.log p / (p - 1))) :=
    tendsto_sum_vonMangoldt_div_sub_log.sub (tendsto_sum_logPsiAP_not_isUnit q)
  have hcomp := (Complex.continuous_ofReal.tendsto _).comp hreal
  simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_one] at hcomp
  refine hcomp.congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [sum_one_mul_vonMangoldt_div_eq]
  push_cast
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
  have hleft : Tendsto (fun x : ℝ ↦ ((logPsiAP q a x - Real.log x / q.totient : ℝ) : ℂ)) atTop
      (𝓝 (mertensProgressionConstant q a : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_logPsiAP_sub_log_div_totient ha)
  have h1 : (1 : DirichletCharacter ℂ q) a⁻¹ = 1 :=
    MulChar.one_apply (IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit a ha))
  have hterm : Tendsto (fun x : ℝ ↦
      ((1 : DirichletCharacter ℂ q) a⁻¹ *
        ((∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ) / n) - (Real.log x : ℂ))) +
        ∑ χ : DirichletCharacter ℂ q with χ ≠ 1,
          χ a⁻¹ * ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ) / n) atTop
      (𝓝 ((1 : ℂ) * (-(Real.eulerMascheroniConstant : ℂ) -
        ∑ p ∈ q.primeFactors, (Real.log p / ((p : ℝ) - 1) : ℂ)) +
        ∑ χ : DirichletCharacter ℂ q with χ ≠ 1, χ a⁻¹ * (-logDeriv χ.LFunction 1))) := by
    refine ((tendsto_const_nhds.mul (tendsto_sum_one_mul_vonMangoldt_div_sub_log q)).congr
      fun x ↦ by rw [h1]).add ?_
    refine tendsto_finsetSum _ fun χ hχ ↦ ?_
    exact tendsto_const_nhds.mul (χ.tendsto_sum_mul_vonMangoldt_div (mem_filter.mp hχ).2)
  have hright := hterm.const_mul (q.totient : ℂ)⁻¹
  have hident (x : ℝ) : (q.totient : ℂ)⁻¹ *
      (((1 : DirichletCharacter ℂ q) a⁻¹ *
        ((∑ n ∈ Ioc 0 ⌊x⌋₊, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ) / n) - (Real.log x : ℂ))) +
        ∑ χ : DirichletCharacter ℂ q with χ ≠ 1,
          χ a⁻¹ * ∑ n ∈ Ioc 0 ⌊x⌋₊, χ n * (Λ n : ℂ) / n) =
      ((logPsiAP q a x - Real.log x / q.totient : ℝ) : ℂ) := by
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
  have heq := tendsto_nhds_unique hleft (hright.congr hident)
  rw [heq]
  have hconj : ∑ χ : DirichletCharacter ℂ q with χ ≠ 1, χ a⁻¹ * (-logDeriv χ.LFunction 1) =
      -∑ χ : DirichletCharacter ℂ q with χ ≠ 1, starRingEnd ℂ (χ a) * logDeriv χ.LFunction 1 := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun χ _ ↦ ?_
    rw [starRingEnd_apply_eq_apply_inv χ ha]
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
    push_cast
    rfl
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
    let e : ↥(Finset.univ.filter (fun a : ZMod q ↦ IsUnit a)) ≃ (ZMod q)ˣ :=
      { toFun := fun a ↦ (Finset.mem_filter.mp a.property).2.unit
        invFun := fun u ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩
        left_inv := fun a ↦ Subtype.ext (Finset.mem_filter.mp a.property).2.unit_spec
        right_inv := fun u ↦ Units.ext rfl }
    rw [← ZMod.card_units_eq_totient q, ← Fintype.card_coe]
    exact_mod_cast Fintype.card_congr e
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

/-- For the unique nontrivial Dirichlet character `χ` modulo `4`, the difference `C(4, 3) - C(4, 1)`
equals `(L′/L)(1, χ)`. -/
theorem ofReal_mertensProgressionConstant_four_three_sub_one
    {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    (mertensProgressionConstant 4 3 - mertensProgressionConstant 4 1 : ℂ) =
      logDeriv χ.LFunction 1 := by
  classical
  have hcard : Fintype.card (DirichletCharacter ℂ 4) = 2 := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 4]
    decide
  have hfilt : (Finset.univ.filter fun χ' : DirichletCharacter ℂ 4 ↦ χ' ≠ 1) = {χ} := by
    have hsub : (Finset.univ.filter fun χ' : DirichletCharacter ℂ 4 ↦ χ' ≠ 1).card = 1 := by
      have hfl : (Finset.univ.filter fun χ' : DirichletCharacter ℂ 4 ↦ χ' ≠ 1) =
          Finset.univ.erase (1 : DirichletCharacter ℂ 4) :=
        Finset.filter_ne' _ _
      rw [hfl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    obtain ⟨χ', hχ'⟩ := Finset.card_eq_one.mp hsub
    have hmem : χ ∈ ({χ'} : Finset (DirichletCharacter ℂ 4)) := by
      rw [← hχ', Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hχ⟩
    rw [← Finset.mem_singleton.mp hmem] at hχ'
    exact hχ'
  have hsq : χ ((3 : ZMod 4)) ^ 2 = 1 := by
    rw [← map_pow]
    have h3 : ((3 : ZMod 4) ^ 2) = 1 := by decide
    rw [h3, map_one]
  have hne : χ 3 ≠ 1 := by
    intro h3
    apply hχ
    ext a
    have ha : (a : ZMod 4) = 1 ∨ (a : ZMod 4) = 3 :=
      (by decide : ∀ b : ZMod 4, IsUnit b → b = 1 ∨ b = 3) (a : ZMod 4) a.isUnit
    rcases ha with ha | ha <;> rw [ha, MulChar.one_apply (by decide)]
    · exact map_one χ
    · exact h3
  have hχ3 : χ 3 = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne
  have hC1 := ofReal_mertensProgressionConstant_eq (q := 4) (a := 1) isUnit_one
  have hC3 := ofReal_mertensProgressionConstant_eq (q := 4) (a := 3) (by decide)
  rw [hfilt, sum_singleton, map_one, map_one] at hC1
  rw [hfilt, sum_singleton, hχ3, map_neg, map_one] at hC3
  have hφ : (Nat.totient 4 : ℂ) = 2 := by
    rw [show Nat.totient 4 = 2 by decide]
    norm_num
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
