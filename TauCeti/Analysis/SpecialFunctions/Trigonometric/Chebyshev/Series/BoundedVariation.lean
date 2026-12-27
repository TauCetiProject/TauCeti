/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ExtremaInterpolation
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.BoundedVariation.IntervalIntegral
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Oscillation
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.Transfer
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Convergence
import TauCeti.Data.Nat.Factorial.Field
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.AbsolutelyContinuousCurve
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Chebyshev series when a derivative has bounded variation

Let `f` take values in a real normed space with the Radon–Nikodým property, for instance a
finite-dimensional space or a Hilbert space, let `f, f', …, f^(ν-1)` be absolutely continuous on
`[-1, 1]` and let `f^(ν)` agree almost everywhere there with a function of finite variation `V`.
Then `‖a_k‖ ≤ 2 V / (π k (k - 1) ⋯ (k - ν))` for the Chebyshev coefficients `a_k` of `f` with
`k > ν`. The product `k (k - 1) ⋯ (k - ν)` is `k.descFactorial (ν + 1)`.

For `ν ≥ 1` these bounds telescope. Their sum over `k > n` bounds the errors of the Chebyshev
projection `f_n` and of the interpolant `p_n` in the Chebyshev points `cos (jπ/n)`: for `n > ν`,
`‖f - f_n‖ ≤ 2 V / (π ν (n - ν)^ν)` and `‖f - p_n‖ ≤ 4 V / (π ν (n - ν)^ν)` on `[-1, 1]`.

## Main results

* `BoundedVariationOn.norm_chebyshevCoeff_le`: the case `ν = 0`, in every real normed space.
* `AbsolutelyContinuousOnInterval.two_mul_succ_smul_chebyshevCoeff_succ`: the recurrence
  `2 (k + 1) a_{k+1}(f) = a_k(f') - a_{k+2}(f')` for `k ≠ 0`.
* `TauCeti.norm_chebyshevCoeff_le_of_boundedVariation`: the bound for every `ν`, and
  `TauCeti.norm_chebyshevCoeff_le_div_pow_of_boundedVariation`: `‖a_k‖ ≤ 2 V / (π (k - ν)^(ν+1))`.
* `TauCeti.summable_norm_chebyshevCoeff_of_boundedVariation`: absolute summability for `ν ≥ 1`.
* `TauCeti.tsum_norm_chebyshevCoeff_add_le_of_boundedVariation`: the sum of `‖a_k‖` over `k > n` is
  at most `2 V / (π ν n (n - 1) ⋯ (n - ν + 1))` for `n ≥ ν ≥ 1`.
* `TauCeti.norm_sub_chebyshevProj_le_of_boundedVariation`,
  `TauCeti.norm_sub_chebyshevInterp_le_of_boundedVariation`: the two error bounds.
* `TauCeti.tsum_norm_chebyshevCoeff_add_two_mul_add_two_le_of_boundedVariation`: the sum of
  `‖a_k‖` over `k = m + 2, m + 4, …` is at most `V / (π ν m (m - 1) ⋯ (m - ν + 1))` for `m ≥ ν ≥ 1`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 7.1,
  (7.2), and Theorem 7.2, (7.4)–(7.5). Here the case `ν = 0` is the second mean value
  theorem for integrals, and the general case follows by induction from the recurrence, which is one
  integration by parts.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

/-- The real case of `BoundedVariationOn.norm_chebyshevCoeff_le`. -/
private theorem abs_chebyshevCoeff_le {g : ℝ → ℝ} (hg : BoundedVariationOn g (Icc (-1) 1)) {k : ℕ}
    (hk : k ≠ 0) :
    |chebyshevCoeff g k| ≤ 2 * (eVariationOn g (Icc (-1) 1)).toReal / (π * k) := by
  have hle : eVariationOn (g ∘ cos) (Icc 0 π) ≤ eVariationOn g (Icc (-1) 1) :=
    eVariationOn.comp_le_of_antitoneOn g cos antitoneOn_cos (mapsTo_cos _)
  have hG := BoundedVariationOn.locallyBoundedVariationOn (ne_top_of_le_ne_top hg hle)
  have hint {p : ℝ → ℝ} (hp : MonotoneOn p (Icc 0 π)) :
      IntervalIntegrable (fun θ ↦ p θ * cos (k * θ)) volume 0 π :=
    (MonotoneOn.intervalIntegrable (uIcc_of_le pi_pos.le ▸ hp)).mul_continuousOn (by fun_prop)
  -- Write `g ∘ cos` as a difference of monotone functions whose increments add up to its variation.
  obtain ⟨p, q, hp, hq, heq, hvar⟩ := hG.exists_monotoneOn_sub_monotoneOn'
  have hV := hvar 0 (left_mem_Icc.2 pi_pos.le) π (right_mem_Icc.2 pi_pos.le)
  rw [variationOnFromTo.eq_of_le _ _ pi_pos.le, inter_self] at hV
  have hpq (θ : ℝ) : cos (k * θ) * g (cos θ) = p θ * cos (k * θ) - q θ * cos (k * θ) := by
    rw [← sub_mul, mul_comm, ← Pi.sub_apply, ← heq, Function.comp_apply]
  have hsum := (abs_sub _ _).trans (add_le_add (hp.abs_integral_mul_cos_nat_mul_le hk)
    (hq.abs_integral_mul_cos_nat_mul_le hk))
  rw [← intervalIntegral.integral_sub (hint hp) (hint hq), ← add_div, hV] at hsum
  simp only [chebyshevCoeff_of_ne_zero g hk, smul_eq_mul, hpq, abs_mul, abs_div, abs_two, abs_pi]
  rw [mul_div_mul_comm]
  exact mul_le_mul_of_nonneg_left (hsum.trans (by gcongr)) (by positivity)

/-- For `g` of bounded variation on `[-1, 1]`, `θ ↦ g (cos θ)` is integrable on `[0, π]`. -/
private theorem intervalIntegrable_comp_cos {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : BoundedVariationOn g (Icc (-1) 1)) : IntervalIntegrable (fun θ ↦ g (cos θ)) volume 0 π :=
  hg.intervalIntegrable_comp_of_antitoneOn (uIcc_of_le pi_pos.le ▸ antitoneOn_cos)
    (uIcc_of_le pi_pos.le ▸ mapsTo_cos _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g`, with values in a real normed space, has finite variation `V` on `[-1, 1]`, then its
Chebyshev coefficients satisfy `‖a_k‖ ≤ 2 V / (π k)` for `k ≠ 0`. -/
theorem _root_.BoundedVariationOn.norm_chebyshevCoeff_le {g : ℝ → E}
    (hg : BoundedVariationOn g (Icc (-1) 1)) {k : ℕ} (hk : k ≠ 0) :
    ‖chebyshevCoeff g k‖ ≤ 2 * (eVariationOn g (Icc (-1) 1)).toReal / (π * k) := by
  by_cases hE : CompleteSpace E; swap
  · rw [chebyshevCoeff_def, intervalIntegral.integral_of_not_completeSpace hE, smul_zero, norm_zero]
    positivity
  -- Apply the real case to `φ ∘ g` for a functional `φ` of norm at most `1` that norms `a_k`.
  obtain ⟨φ, hφ, h⟩ := exists_dual_vector'' ℝ (chebyshevCoeff g k)
  have hle : eVariationOn (fun x ↦ φ (g x)) (Icc (-1) 1) ≤ eVariationOn g (Icc (-1) 1) := by
    simpa using! ((φ.lipschitzWith.weaken (by exact_mod_cast hφ : ‖φ‖₊ ≤ 1)).lipschitzOnWith
      (s := univ)).comp_eVariationOn_le (mapsTo_univ g (Icc (-1) 1))
  rw [φ.map_chebyshevCoeff (intervalIntegrable_comp_cos hg), RCLike.ofReal_real_eq_id, id] at h
  exact (h.ge.trans (le_abs_self _)).trans
    ((abs_chebyshevCoeff_le (ne_top_of_le_ne_top hg hle) hk).trans (by gcongr))

/-- **Chebyshev coefficients of a derivative.** Let `f`, with values in a real normed space with
the Radon–Nikodým property, be absolutely continuous on `[-1, 1]` with derivative `f'` there, and
let `θ ↦ f' (cos θ)` be integrable on `[0, π]`. Then
`2 (k + 1) a_{k+1}(f) = a_k(f') - a_{k+2}(f')` for `k ≠ 0`. -/
theorem _root_.AbsolutelyContinuousOnInterval.two_mul_succ_smul_chebyshevCoeff_succ
    {f : ℝ → E} (hf : AbsolutelyContinuousOnInterval f (-1) 1) (hE : HasRNP E)
    (hf' : IntervalIntegrable (fun θ ↦ derivWithin f (Icc (-1) 1) (cos θ)) volume 0 π)
    {k : ℕ} (hk : k ≠ 0) :
    (2 * (k + 1 : ℕ) : ℝ) • chebyshevCoeff f (k + 1) =
      chebyshevCoeff (derivWithin f (Icc (-1) 1)) k -
        chebyshevCoeff (derivWithin f (Icc (-1) 1)) (k + 2) := by
  have := hE.completeSpace
  set f' := derivWithin f (Icc (-1) 1)
  have hI : uIcc 0 π = Icc 0 π := uIcc_of_le pi_pos.le
  have hJ : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hcos : AbsolutelyContinuousOnInterval cos 0 π :=
    contDiff_cos.contDiffOn.absolutelyContinuousOnInterval
  have hu := hf.comp_antitoneOn hcos (hI ▸ antitoneOn_cos) (hJ ▸ mapsTo_cos _)
  have hv : AbsolutelyContinuousOnInterval (fun θ ↦ sin ((k + 1 : ℕ) * θ)) 0 π :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hdiff : ∀ᵐ θ, θ ∈ Ioc 0 π → DifferentiableAt ℝ f (cos θ) := by
    rw [← ae_restrict_iff' measurableSet_Ioc, ← chebyshevAngleMeasure_def]
    exact quasiMeasurePreserving_cos_chebyshevAngleMeasure.ae
      ((ae_restrict_iff' measurableSet_Icc).2 (hJ ▸ hf.ae_differentiableAt_of_hasRNP hE))
  -- Integrate the derivative of `sin ((k + 1) θ) f (cos θ)`, which vanishes at `0` and `π`. The
  -- term `-sin ((k + 1) θ) sin θ f' (cos θ)` is a difference of two cosines times `f' (cos θ)`.
  have h := (hv.fun_smul hu).integral_eq_sub_of_ae_hasDerivAt
    (V := fun θ ↦ ((k + 1 : ℕ) : ℝ) • cos ((k + 1 : ℕ) * θ) • f (cos θ) +
      (2⁻¹ : ℝ) • (cos ((k + 2 : ℕ) * θ) • f' (cos θ) - cos (k * θ) • f' (cos θ))) (by
    filter_upwards [hdiff, volume.ae_ne π] with θ h hπ hθ
    rw [uIoc_of_le pi_pos.le] at hθ
    have hmem := mapsTo_cos_Ioo ⟨hθ.1, lt_of_le_of_ne hθ.2 hπ⟩
    refine (((hasDerivAt_id θ).const_mul ((k + 1 : ℕ) : ℝ)).sin.fun_smul
      ((h hθ).hasDerivAt.scomp θ (Real.hasDerivAt_cos θ))).congr_deriv ?_
    have e1 : ((k + 2 : ℕ) : ℝ) * θ = (k + 1 : ℕ) * θ + θ := by push_cast; ring
    have e2 : (k : ℝ) * θ = (k + 1 : ℕ) * θ - θ := by push_cast; ring
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2), e1, e2, cos_add, cos_sub]
    simp only [id, Function.comp_apply]
    module)
  have hint (m : ℕ) : IntervalIntegrable (fun θ ↦ cos (m * θ) • f' (cos θ)) volume 0 π :=
    hf'.continuousOn_smul (by fun_prop)
  have hint' : IntervalIntegrable (fun θ ↦ cos ((k + 1 : ℕ) * θ) • f (cos θ)) volume 0 π :=
    hu.continuousOn.intervalIntegrable.continuousOn_smul (by fun_prop)
  rw [intervalIntegral.integral_add (hint'.fun_smul _) (((hint _).sub (hint _)).fun_smul _),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul,
    intervalIntegral.integral_sub (hint _) (hint _)] at h
  simp only [sin_nat_mul_pi, mul_zero, sin_zero, zero_smul, sub_zero] at h
  simp only [chebyshevCoeff_of_ne_zero _ hk, chebyshevCoeff_of_ne_zero _ (Nat.succ_ne_zero _)]
  linear_combination (norm := module) (4 / π) • h

section Coefficients

variable (hE : HasRNP E) {f g : ℝ → E} {ν : ℕ}
  (hac : ∀ j < ν, AbsolutelyContinuousOnInterval (iteratedDerivWithin j f (Icc (-1) 1)) (-1) 1)
  (hg : ∀ᵐ x ∂volume.restrict (Icc (-1) 1), iteratedDerivWithin ν f (Icc (-1) 1) x = g x)
  (hV : BoundedVariationOn g (Icc (-1) 1))
include hE hac hg hV

/-- The coefficient bound and the integrability that its proof by induction on `ν` needs. -/
private theorem intervalIntegrable_and_norm_chebyshevCoeff_le :
    IntervalIntegrable (fun θ ↦ f (cos θ)) volume 0 π ∧ ∀ k, ν < k → ‖chebyshevCoeff f k‖ ≤
      2 * (eVariationOn g (Icc (-1) 1)).toReal / (π * k.descFactorial (ν + 1)) := by
  induction ν generalizing f with
  | zero =>
    simp only [iteratedDerivWithin_zero] at hg
    refine ⟨(intervalIntegrable_comp_cos hV).congr_ae ?_, fun k hk ↦ ?_⟩
    · rw [uIoc_of_le pi_pos.le, ← chebyshevAngleMeasure_def]
      exact quasiMeasurePreserving_cos_chebyshevAngleMeasure.ae (hg.mono fun _ ↦ Eq.symm)
    · simpa [chebyshevCoeff_congr_ae hg] using hV.norm_chebyshevCoeff_le hk.ne'
  | succ ν ih =>
    have hf : AbsolutelyContinuousOnInterval f (-1) 1 := by simpa using hac 0 ν.succ_pos
    obtain ⟨hint, hb⟩ := ih (f := derivWithin f (Icc (-1) 1))
      (fun j hj ↦ by simpa only [iteratedDerivWithin_succ'] using hac (j + 1) (by omega))
      (by simpa only [iteratedDerivWithin_succ'] using hg)
    refine ⟨intervalIntegrable_comp_cos
      (by simpa [uIcc_of_le] using hf.boundedVariationOn), fun k hk ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hk' : ν < k := by omega
    have hd : (0 : ℝ) < k.descFactorial (ν + 1) := by exact_mod_cast Nat.descFactorial_pos.2 hk'
    have h2 : ‖chebyshevCoeff (derivWithin f (Icc (-1) 1)) (k + 2)‖ ≤
        2 * (eVariationOn g (Icc (-1) 1)).toReal / (π * k.descFactorial (ν + 1)) :=
      (hb (k + 2) (by omega)).trans (by gcongr; omega)
    have h3 := norm_sub_le (chebyshevCoeff (derivWithin f (Icc (-1) 1)) k)
      (chebyshevCoeff (derivWithin f (Icc (-1) 1)) (k + 2))
    rw [← hf.two_mul_succ_smul_chebyshevCoeff_succ hE hint (by omega),
      norm_smul_of_nonneg (by positivity)] at h3
    rw [Nat.succ_descFactorial_succ, Nat.cast_mul, mul_left_comm, mul_comm ((k + 1 : ℕ) : ℝ),
      ← div_div, le_div_iff₀ (by positivity)]
    linarith [hb k hk']

/-- **Decay of the Chebyshev coefficients** (Trefethen, Theorem 7.1, (7.2)). Let `f` take values in
a real normed space with the Radon–Nikodým property, let `f, f', …, f^(ν-1)` be absolutely
continuous on `[-1, 1]`, and let `f^(ν)` agree almost everywhere on `[-1, 1]` with a function `g` of
finite variation `V` there. Then the Chebyshev coefficients of `f` satisfy
`‖a_k‖ ≤ 2 V / (π k (k - 1) ⋯ (k - ν))` for every `k > ν`. -/
theorem norm_chebyshevCoeff_le_of_boundedVariation {k : ℕ} (hk : ν < k) : ‖chebyshevCoeff f k‖ ≤
    2 * (eVariationOn g (Icc (-1) 1)).toReal / (π * k.descFactorial (ν + 1)) :=
  (intervalIntegrable_and_norm_chebyshevCoeff_le hE hac hg hV).2 k hk

/-- The weaker form of `TauCeti.norm_chebyshevCoeff_le_of_boundedVariation` with a power in the
denominator: let `f` take values in a real normed space with the Radon–Nikodým property, let
`f, f', …, f^(ν-1)` be absolutely continuous on `[-1, 1]`, and let `f^(ν)` agree almost everywhere
on `[-1, 1]` with a function `g` of finite variation `V` there. Then
`‖a_k‖ ≤ 2 V / (π (k - ν)^(ν+1))` for every `k > ν`. -/
theorem norm_chebyshevCoeff_le_div_pow_of_boundedVariation {k : ℕ} (hk : ν < k) :
    ‖chebyshevCoeff f k‖ ≤
      2 * (eVariationOn g (Icc (-1) 1)).toReal / (π * ((k : ℝ) - ν) ^ (ν + 1)) := by
  have hkν : (0 : ℝ) < (k : ℝ) - ν := sub_pos.2 (by exact_mod_cast hk)
  refine (norm_chebyshevCoeff_le_of_boundedVariation hE hac hg hV hk).trans ?_
  gcongr
  exact Nat.cast_sub_pow_le_cast_descFactorial hk.le (by omega)

/-- Summability and the bound for the sum of the `‖a_k‖` over `k > n`, both from the telescoping of
the bounds `2 V / (π k (k - 1) ⋯ (k - ν))`. -/
private theorem summable_and_tsum_norm_chebyshevCoeff_add_le (hν : ν ≠ 0) {n : ℕ} (hn : ν ≤ n) :
    (Summable fun k ↦ ‖chebyshevCoeff f (k + (n + 1))‖) ∧
      ∑' k, ‖chebyshevCoeff f (k + (n + 1))‖ ≤
        2 * (eVariationOn g (Icc (-1) 1)).toReal / π * (1 / (ν * n.descFactorial ν)) := by
  have h := summable_and_tsum_le_sub_of_add_le (m := 0)
    (e := fun k ↦ 2 * (eVariationOn g (Icc (-1) 1)).toReal / π *
      (1 / (ν * (k + n).descFactorial ν)))
    (fun k ↦ norm_nonneg (chebyshevCoeff f (k + (n + 1)))) (fun k ↦ ?_) fun _ ↦ by positivity
  · simpa only [zero_add, sub_zero] using h
  · have h1 := Nat.one_div_descFactorial_succ_succ (K := ℝ) hν (by omega : ν ≤ k + n)
    have h2 := norm_chebyshevCoeff_le_of_boundedVariation hE hac hg hV (by omega : ν < k + n + 1)
    rw [← div_div, ← mul_one_div, h1] at h2
    rw [add_right_comm k 1 n, ← add_assoc]
    linarith

/-- Let `ν ≥ 1`, let `f` take values in a real normed space with the Radon–Nikodým property, let
`f, f', …, f^(ν-1)` be absolutely continuous on `[-1, 1]`, and let `f^(ν)` agree almost everywhere
on `[-1, 1]` with a function of finite variation there. Then the Chebyshev coefficients of `f` are
absolutely summable. -/
theorem summable_norm_chebyshevCoeff_of_boundedVariation (hν : ν ≠ 0) :
    Summable fun k ↦ ‖chebyshevCoeff f k‖ :=
  (summable_nat_add_iff (ν + 1)).1
    (summable_and_tsum_norm_chebyshevCoeff_add_le hE hac hg hV hν le_rfl).1

/-- Let `ν ≥ 1`, let `f` take values in a real normed space with the Radon–Nikodým property, let
`f, f', …, f^(ν-1)` be absolutely continuous on `[-1, 1]`, and let `f^(ν)` agree almost everywhere
on `[-1, 1]` with a function of finite variation `V` there. Then for `n ≥ ν` the sum of `‖a_k‖` over
all `k > n` is at most `2 V / (π ν n (n - 1) ⋯ (n - ν + 1))`. -/
theorem tsum_norm_chebyshevCoeff_add_le_of_boundedVariation (hν : ν ≠ 0) {n : ℕ} (hn : ν ≤ n) :
    ∑' k, ‖chebyshevCoeff f (k + (n + 1))‖ ≤
      2 * (eVariationOn g (Icc (-1) 1)).toReal / (π * ν * n.descFactorial ν) :=
  (summable_and_tsum_norm_chebyshevCoeff_add_le hE hac hg hV hν hn).2.trans_eq
    (by rw [mul_one_div, div_div, ← mul_assoc])

/-- The bound for the sum of the `‖a_k‖` over `k > n`, with a power in the denominator. -/
private theorem tsum_norm_chebyshevCoeff_add_le_div_pow (hν : ν ≠ 0) {n : ℕ} (hn : ν < n) :
    ∑' k, ‖chebyshevCoeff f (k + (n + 1))‖ ≤
      2 * (eVariationOn g (Icc (-1) 1)).toReal / (π * ν * ((n : ℝ) - ν) ^ ν) := by
  have hnν : (0 : ℝ) < (n : ℝ) - ν := sub_pos.2 (by exact_mod_cast hn)
  refine (tsum_norm_chebyshevCoeff_add_le_of_boundedVariation hE hac hg hV hν hn.le).trans ?_
  gcongr
  exact Nat.cast_sub_pow_le_cast_descFactorial hn.le (by omega)

/-- **Algebraic convergence of Chebyshev projections** (Trefethen, Theorem 7.2, (7.4)). Let `ν ≥ 1`,
let `f` take values in a real normed space with the Radon–Nikodým property, let `f, f', …, f^(ν-1)`
be absolutely continuous on `[-1, 1]`, and let `f^(ν)` agree almost everywhere on `[-1, 1]` with a
function `g` of finite variation `V` there. Then for `n > ν` the Chebyshev projection `f_n`
satisfies `‖f - f_n‖ ≤ 2 V / (π ν (n - ν)^ν)` on `[-1, 1]`. -/
theorem norm_sub_chebyshevProj_le_of_boundedVariation (hν : ν ≠ 0) {n : ℕ} (hn : ν < n) {x : ℝ}
    (hx : x ∈ Icc (-1) 1) : ‖f x - chebyshevProj f n x‖ ≤
      2 * (eVariationOn g (Icc (-1) 1)).toReal / (π * ν * ((n : ℝ) - ν) ^ ν) := by
  have := hE.completeSpace
  have hf : ContinuousOn f (Icc (-1) 1) := by
    simpa [uIcc_of_le] using (hac 0 (Nat.pos_of_ne_zero hν)).continuousOn
  exact (hf.norm_sub_chebyshevProj_le_tsum
    (summable_norm_chebyshevCoeff_of_boundedVariation hE hac hg hV hν) n hx).trans
      (tsum_norm_chebyshevCoeff_add_le_div_pow hE hac hg hV hν hn)

/-- **Algebraic convergence of Chebyshev interpolants** (Trefethen, Theorem 7.2, (7.5)). Let
`ν ≥ 1`, let `f` take values in a real normed space with the Radon–Nikodým property, let
`f, f', …, f^(ν-1)` be absolutely continuous on `[-1, 1]`, and let `f^(ν)` agree almost everywhere
on `[-1, 1]` with a function `g` of finite variation `V` there. Then for `n > ν` the interpolant
`p_n` in the Chebyshev points `cos (jπ/n)`, `j ≤ n`, satisfies
`‖f - p_n‖ ≤ 4 V / (π ν (n - ν)^ν)` on `[-1, 1]`. -/
theorem norm_sub_chebyshevInterp_le_of_boundedVariation (hν : ν ≠ 0) {n : ℕ} (hn : ν < n) {x : ℝ}
    (hx : x ∈ Icc (-1) 1) : ‖f x - chebyshevInterp f n x‖ ≤
      4 * (eVariationOn g (Icc (-1) 1)).toReal / (π * ν * ((n : ℝ) - ν) ^ ν) := by
  have := hE.completeSpace
  have hf : ContinuousOn f (Icc (-1) 1) := by
    simpa [uIcc_of_le] using (hac 0 (Nat.pos_of_ne_zero hν)).continuousOn
  have h := hf.norm_sub_chebyshevInterp_le_two_mul_tsum
    (summable_norm_chebyshevCoeff_of_boundedVariation hE hac hg hV hν) n hx
  linear_combination h + 2 * tsum_norm_chebyshevCoeff_add_le_div_pow hE hac hg hV hν hn

/-- Let `ν ≥ 1`, let `f` take values in a real normed space with the Radon–Nikodým property, let
`f, f', …, f^(ν-1)` be absolutely continuous on `[-1, 1]`, and let `f^(ν)` agree almost everywhere
on `[-1, 1]` with a function of finite variation `V` there. Then for `m ≥ ν` the sum of `‖a_k‖` over
`k = m + 2, m + 4, …` is at most `V / (π ν m (m - 1) ⋯ (m - ν + 1))`. -/
theorem tsum_norm_chebyshevCoeff_add_two_mul_add_two_le_of_boundedVariation (hν : ν ≠ 0)
    {m : ℕ} (hm : ν ≤ m) :
    ∑' i, ‖chebyshevCoeff f (m + 2 * i + 2)‖ ≤
      (eVariationOn g (Icc (-1) 1)).toReal / π * (1 / (ν * m.descFactorial ν)) := by
  have h := summable_and_tsum_le_sub_of_add_le (m := 0)
    (e := fun i ↦ (eVariationOn g (Icc (-1) 1)).toReal / π *
      (1 / (ν * (m + 2 * i).descFactorial ν)))
    (fun i ↦ norm_nonneg (chebyshevCoeff f (m + 2 * i + 2))) (fun i ↦ ?_) fun _ ↦ by positivity
  · simpa only [mul_zero, add_zero, sub_zero] using h.2
  -- The bound for `a_k` is at most the mean of the bounds for `k - 1` and `k`, which telescope.
  · have h1 := Nat.one_div_descFactorial_succ_succ (K := ℝ) hν (by omega : ν ≤ m + 2 * i)
    have h2 := Nat.one_div_descFactorial_succ_succ (K := ℝ) hν (by omega : ν ≤ m + 2 * i + 1)
    have h3 : 1 / ((m + 2 * i + 1 + 1).descFactorial (ν + 1) : ℝ) ≤
        1 / (m + 2 * i + 1).descFactorial (ν + 1) :=
      one_div_le_one_div_of_le (by exact_mod_cast Nat.descFactorial_pos.2 (by omega))
        (by exact_mod_cast Nat.descFactorial_le _ (Nat.le_succ _))
    rw [show m + 2 * (i + 1) = m + 2 * i + 1 + 1 by ring]
    linear_combination (eVariationOn g (Icc (-1) 1)).toReal / π * (h1 + h2 + h3) +
      norm_chebyshevCoeff_le_of_boundedVariation hE hac hg hV (by omega : ν < m + 2 * i + 1 + 1)

end Coefficients

end TauCeti
