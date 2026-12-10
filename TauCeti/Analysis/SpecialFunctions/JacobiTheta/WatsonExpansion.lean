/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.SpecialFunctions.Elliptic.Liouville
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Watson's expansion of `θ₂(0)θ₃θ₄/θ₂`

For `0 < τ.im` and `q = e^{iπτ}` (DLMF 20.8.1),

  `θ₂(0|τ) θ₃(z|τ) θ₄(z|τ) / θ₂(z|τ) =
    2 ∑_{n∈ℤ} (-1)ⁿ q^{n²} e^{2inz} / (q^{-n} e^{-iz} + qⁿ e^{iz})`,

stated with `HasSum` (`TauCeti.hasSum_watson`). The denominators `q^{-n} e^{-iz} + qⁿ e^{iz}`
vanish exactly at the zeros of `θ₂(z|τ)`, and there only for one `n`. At those points the identity
holds without a hypothesis `θ₂(z|τ) ≠ 0`: the left side is the junk value `0`, and so is the sum,
since with the vanishing term read as `0` the remaining terms cancel in pairs.

## Proof

After the translation `z = πt + π/2` the series becomes the Gaussian-weighted cosecant series
`S(t) = ∑ₙ e^{iπτn² + 2πint} / sin(π(t + nτ))`, which converges normally away from the poles: off
the term `n = 0` the sines are bounded below on the strip `|Im t| < ¾ Im τ`, and every point is a
lattice translate of a point of that strip. The series `S` and the theta quotient
`Q(t) = θ₂(0)θ₃(πt)θ₄(πt)/θ₁(πt)` have the same quasi-periodicity under `t ↦ t + m + jτ`, so
`(S − Q)/θ₁(π·)` is elliptic for the periods `1` and `2τ` and changes sign under `t ↦ t + τ`. At
`t = 0` the poles of `S` and `Q` have the same residue (since `θ₁′(0) = θ₂θ₃θ₄(0)`), and the
oddness of `S − Q` makes the quotient by `θ₁(π·)` removable as well. By Liouville's theorem for
elliptic functions the quotient is constant, hence `0` by the sign change. At the lattice
points, where `θ₁(πt) = 0`, the value `0` of the series comes from `t ↦ −t` and the lattice law.

## Main results

* `TauCeti.hasSum_watson`: DLMF 20.8.1.

The proof is adapted from `jacobiTheta_watson_expansion` in
`DLMF/Theta/Identities/WatsonExpansion.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).

## References

* NIST *Digital Library of Mathematical Functions*, 20.8.1, <https://dlmf.nist.gov/20.8>.
-/

public section

open Complex Filter Set
open scoped Real Topology

namespace TauCeti

namespace WatsonExpansion

/-- The `n`-th term `e^{iπτn² + 2πint} / sin(π(t + nτ))` of the cosecant series. -/
private noncomputable def term (τ : ℂ) (n : ℤ) (t : ℂ) : ℂ :=
  jacobiTheta₂_term n t τ / sin (π * (t + n * τ))

/-- The cosecant series. -/
private noncomputable def series (τ t : ℂ) : ℂ := ∑' n : ℤ, term τ n t

/-- The terms of the cosecant series with the term `n = 0` removed. -/
private noncomputable def regularTerm (τ : ℂ) (n : ℤ) (t : ℂ) : ℂ :=
  if n = 0 then 0 else term τ n t

/-- The cosecant series with the term `n = 0` removed. -/
private noncomputable def regularPart (τ t : ℂ) : ℂ := ∑' n : ℤ, regularTerm τ n t

/-- The strip `|Im t| < ¾ Im τ`. -/
private def centralStrip (τ : ℂ) : Set ℂ := {t | |t.im| < 3 / 4 * τ.im}

private theorem isOpen_centralStrip (τ : ℂ) : IsOpen (centralStrip τ) :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

private theorem sinh_abs_im_le_norm_sin (w : ℂ) : Real.sinh |w.im| ≤ ‖sin w‖ := by
  have h := abs_sinh_im_le_norm_cos (π / 2 - w)
  rw [cos_pi_div_two_sub] at h
  simpa [Real.abs_sinh] using h

private theorem sinh_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < Real.sinh (π * τ.im / 4) :=
  Real.sinh_pos_iff.2 (by positivity)

private theorem sinh_le_norm_sin {τ t : ℂ} (ht : |t.im| ≤ 3 / 4 * τ.im) {n : ℤ}
    (hn : n ≠ 0) : Real.sinh (π * τ.im / 4) ≤ ‖sin (π * (t + n * τ))‖ := by
  have hτ : 0 ≤ τ.im := by linarith [abs_nonneg t.im]
  have h : (π * (t + n * τ)).im = π * (t.im + n * τ.im) := by simp
  have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hdiff := abs_sub_abs_le_abs_sub ((n : ℝ) * τ.im) (-t.im)
  rw [abs_mul, abs_of_nonneg hτ, abs_neg, sub_neg_eq_add, add_comm] at hdiff
  have hmin : π * τ.im / 4 ≤ |(π * (t + n * τ)).im| := by
    rw [h, abs_mul, abs_of_pos Real.pi_pos]
    have hnτ := mul_le_mul_of_nonneg_right hn' hτ
    have := mul_le_mul_of_nonneg_left (show τ.im / 4 ≤ |t.im + n * τ.im| by linarith)
      Real.pi_pos.le
    linarith
  exact (Real.sinh_le_sinh.2 hmin).trans (sinh_abs_im_le_norm_sin _)

/-- A summable majorant of the regular terms on the closed strip `|Im t| ≤ ¾ Im τ`. -/
private noncomputable def majorant (τ : ℂ) (n : ℤ) : ℝ :=
  Real.exp (-π * (τ.im * n ^ 2 - 2 * (3 / 4 * τ.im) * ((|n| : ℤ) : ℝ))) /
    Real.sinh (π * τ.im / 4)

private theorem summable_majorant {τ : ℂ} (hτ : 0 < τ.im) : Summable (majorant τ) := by
  refine ((summable_pow_mul_jacobiTheta₂_term_bound (3 / 4 * τ.im) hτ 0).div_const
    (Real.sinh (π * τ.im / 4))).congr fun n ↦ ?_
  simp [majorant]

private theorem norm_regularTerm_le {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : |t.im| ≤ 3 / 4 * τ.im) (n : ℤ) : ‖regularTerm τ n t‖ ≤ majorant τ n := by
  by_cases hn : n = 0
  · simp only [regularTerm, hn, ite_true, norm_zero]
    exact div_nonneg (Real.exp_pos _).le (sinh_pos hτ).le
  simp only [regularTerm, hn, ite_false, term, majorant, norm_div]
  exact div_le_div₀ (Real.exp_pos _).le (norm_jacobiTheta₂_term_le hτ ht le_rfl n)
    (sinh_pos hτ) (sinh_le_norm_sin ht hn)

private theorem summable_regularTerm {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : |t.im| ≤ 3 / 4 * τ.im) : Summable (fun n ↦ regularTerm τ n t) :=
  (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_regularTerm_le hτ ht n)
    (summable_majorant hτ)).of_norm

private theorem hasSum_term_of_strip {τ t : ℂ} (hτ : 0 < τ.im) (ht : |t.im| ≤ 3 / 4 * τ.im) :
    HasSum (fun n ↦ term τ n t) (1 / sin (π * t) + regularPart τ t) := by
  have h := (hasSum_ite_eq (0 : ℤ) (term τ 0 t)).add (summable_regularTerm hτ ht).hasSum
  convert h using 1
  · funext n
    by_cases hn : n = 0 <;> simp [regularTerm, hn]
  · simp [term, regularPart, jacobiTheta₂_term]

private theorem differentiableOn_regularPart {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableOn ℂ (regularPart τ) (centralStrip τ) := by
  refine differentiableOn_tsum_of_summable_norm (F := regularTerm τ) (summable_majorant hτ)
    (fun n ↦ ?_) (isOpen_centralStrip τ) (fun n t ht ↦ norm_regularTerm_le hτ (le_of_lt ht) n)
  change DifferentiableOn ℂ (fun t ↦ if n = 0 then 0 else term τ n t) (centralStrip τ)
  by_cases hn : n = 0
  · simpa only [hn, ite_true] using differentiableOn_const (0 : ℂ)
  · simp only [hn, ite_false, term, jacobiTheta₂_term]
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    exact norm_pos_iff.1 ((sinh_pos hτ).trans_le (sinh_le_norm_sin (le_of_lt ht) hn))

private theorem exists_central_translate {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    ∃ j : ℤ, |(t - j * τ).im| ≤ 1 / 2 * τ.im := by
  refine ⟨round (t.im / τ.im), ?_⟩
  have h := abs_sub_round (t.im / τ.im)
  have he : (t - (round (t.im / τ.im) : ℂ) * τ).im =
      τ.im * (t.im / τ.im - round (t.im / τ.im)) := by
    simp
    field_simp
  rw [he, abs_mul, abs_of_pos hτ]
  nlinarith

/-- The common multiplier of the cosecant series and the theta quotient under `t ↦ t + jτ`. -/
private noncomputable def multiplier (τ : ℂ) (j : ℤ) (t : ℂ) : ℂ :=
  cexp (-(π * I * τ * j ^ 2) - 2 * π * I * j * t)

private theorem multiplier_ne_zero (τ : ℂ) (j : ℤ) (t : ℂ) : multiplier τ j t ≠ 0 :=
  exp_ne_zero _

private theorem multiplier_eq (τ : ℂ) (j : ℤ) (t : ℂ) :
    multiplier τ j t = cexp (-(π * I * τ * j ^ 2)) * cexp (-(2 * I * j * (π * t))) := by
  rw [multiplier, ← exp_add]
  ring_nf

private theorem sign_sq (m : ℤ) : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  norm_num

private theorem sign_inv (m : ℤ) : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m :=
  inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using sign_sq m)

private theorem term_add_lattice (τ : ℂ) (m j n : ℤ) (t : ℂ) :
    term τ n (t + (m + j * τ)) = (-1 : ℂ) ^ m * multiplier τ j t * term τ (n + j) t := by
  have hd : π * (t + ((m : ℂ) + j * τ) + n * τ) =
      π * (t + ((n + j : ℤ) : ℂ) * τ) + m * π := by push_cast; ring
  have hn : jacobiTheta₂_term n (t + (m + j * τ)) τ =
      multiplier τ j t * jacobiTheta₂_term (n + j) t τ := by
    rw [jacobiTheta₂_term, jacobiTheta₂_term, multiplier, ← exp_add, exp_eq_exp_iff_exists_int]
    exact ⟨n * m, by push_cast; ring⟩
  have hs := sin_antiperiodic.add_int_mul_eq (x := π * (t + ((n + j : ℤ) : ℂ) * τ)) m
  rw [Int.cast_negOnePow] at hs
  rw [term, term, hd, hn, hs]
  simp only [div_eq_mul_inv, mul_inv_rev, sign_inv]
  ring

private theorem term_neg (τ : ℂ) (n : ℤ) (t : ℂ) : term τ n (-t) = -term τ (-n) t := by
  rw [term, term, ← div_neg, jacobiTheta₂_term, jacobiTheta₂_term, ← sin_neg]
  congr 2
  · push_cast
    ring
  · push_cast
    ring

private theorem series_add_lattice (τ : ℂ) (m j : ℤ) (t : ℂ) :
    series τ (t + (m + j * τ)) = (-1 : ℂ) ^ m * multiplier τ j t * series τ t := by
  simp only [series, term_add_lattice, tsum_mul_left]
  congr 1
  exact (Equiv.addRight j).tsum_eq fun n ↦ term τ n t

private theorem summable_term {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    Summable fun n : ℤ ↦ term τ n t := by
  obtain ⟨j, hj⟩ := exists_central_translate hτ t
  have h := (hasSum_term_of_strip hτ (t := t - j * τ) (by linarith)).summable
  have ht (n : ℤ) : term τ n t = multiplier τ j (t - j * τ) * term τ (n + j) (t - j * τ) := by
    simpa using term_add_lattice τ 0 j n (t - j * τ)
  simp_rw [ht]
  exact ((Equiv.addRight j).summable_iff.2 h).mul_left _

private theorem regularPart_zero (τ : ℂ) : regularPart τ 0 = 0 := by
  have ht (n : ℤ) : regularTerm τ n 0 = -regularTerm τ (-n) 0 := by
    by_cases hn : n = 0
    · simp [regularTerm, hn]
    · simpa [regularTerm, hn] using term_neg τ n 0
  have h := calc
    regularPart τ 0 = ∑' n, -regularTerm τ (-n) 0 := tsum_congr ht
    _ = -(∑' n, regularTerm τ (-n) 0) := tsum_neg
    _ = -regularPart τ 0 :=
      congrArg Neg.neg ((Equiv.neg ℤ).tsum_eq (fun n ↦ regularTerm τ n 0))
  linear_combination h / 2

/-- The denominator `θ₁(πt|τ)` of the theta quotient. -/
private noncomputable def thetaDenominator (τ t : ℂ) : ℂ := jacobiThetaOne (π * t) τ

/-- The numerator `θ₂(0|τ)θ₃(πt|τ)θ₄(πt|τ)` of the theta quotient. -/
private noncomputable def thetaNumerator (τ t : ℂ) : ℂ :=
  jacobiThetaTwo 0 τ * jacobiThetaThree (π * t) τ * jacobiThetaFour (π * t) τ

/-- The theta quotient. -/
private noncomputable def quotient (τ t : ℂ) : ℂ := thetaNumerator τ t / thetaDenominator τ t

/-- The difference of the cosecant series and the theta quotient, divided by `θ₁(πt|τ)`. -/
private noncomputable def comparison (τ t : ℂ) : ℂ :=
  (series τ t - quotient τ t) / thetaDenominator τ t

private theorem pi_ne_zero : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero

private theorem thetaDenominator_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    thetaDenominator τ t = 0 ↔ ∃ m j : ℤ, t = m + j * τ := by
  rw [thetaDenominator, jacobiThetaOne_eq_zero_iff hτ]
  constructor
  · rintro ⟨m, j, h⟩
    exact ⟨m, j, mul_left_cancel₀ pi_ne_zero (by linear_combination h)⟩
  · rintro ⟨m, j, rfl⟩
    exact ⟨m, j, mul_comm _ _⟩

private theorem thetaDenominator_add_lattice (τ : ℂ) (m j : ℤ) (t : ℂ) :
    thetaDenominator τ (t + (m + j * τ)) =
      (-1 : ℂ) ^ (m + j) * multiplier τ j t * thetaDenominator τ t := by
  simp only [thetaDenominator, show (π : ℂ) * (t + (m + j * τ)) =
    π * t + (m + j * τ) * π by ring, jacobiThetaOne_add_lattice, multiplier_eq, mul_assoc]

private theorem thetaNumerator_add_lattice (τ : ℂ) (m j : ℤ) (t : ℂ) :
    thetaNumerator τ (t + (m + j * τ)) =
      (-1 : ℂ) ^ j * multiplier τ j t ^ 2 * thetaNumerator τ t := by
  simp only [thetaNumerator, show (π : ℂ) * (t + (m + j * τ)) =
    π * t + (m + j * τ) * π by ring, jacobiThetaThree_add_lattice,
    jacobiThetaFour_add_lattice, multiplier_eq]
  ring

private theorem quotient_add_lattice (τ : ℂ) (m j : ℤ) (t : ℂ) :
    quotient τ (t + (m + j * τ)) = (-1 : ℂ) ^ m * multiplier τ j t * quotient τ t := by
  rw [quotient, thetaNumerator_add_lattice, thetaDenominator_add_lattice, quotient,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp only [div_eq_mul_inv, mul_inv_rev, sign_inv]
  have hm₁ := mul_inv_cancel₀ (multiplier_ne_zero τ j t)
  have hm₂ := sign_sq j
  calc
    _ = ((-1 : ℂ) ^ m * multiplier τ j t *
          (thetaNumerator τ t * (thetaDenominator τ t)⁻¹)) *
        (((-1 : ℂ) ^ j) ^ 2 * (multiplier τ j t * (multiplier τ j t)⁻¹)) := by ring
    _ = _ := by rw [hm₁, hm₂, mul_one, mul_one]

private theorem comparison_add_lattice (τ : ℂ) (m j : ℤ) (t : ℂ) :
    comparison τ (t + (m + j * τ)) = (-1 : ℂ) ^ j * comparison τ t := by
  rw [comparison, series_add_lattice, quotient_add_lattice, ← mul_sub,
    thetaDenominator_add_lattice, comparison, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp only [div_eq_mul_inv, mul_inv_rev, sign_inv]
  have hm₁ := mul_inv_cancel₀ (multiplier_ne_zero τ j t)
  have hm₂ := sign_sq m
  calc
    _ = ((-1 : ℂ) ^ j * ((series τ t - quotient τ t) * (thetaDenominator τ t)⁻¹)) *
        (((-1 : ℂ) ^ m) ^ 2 * (multiplier τ j t * (multiplier τ j t)⁻¹)) := by ring
    _ = _ := by rw [hm₁, hm₂, mul_one, mul_one]

private theorem analyticAt_thetaDenominator {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    AnalyticAt ℂ (thetaDenominator τ) t :=
  ((differentiable_jacobiThetaOne hτ).comp (differentiable_id.const_mul (π : ℂ))).analyticAt t

private theorem analyticAt_thetaNumerator {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    AnalyticAt ℂ (thetaNumerator τ) t := by
  have h₃ := ((differentiable_jacobiThetaThree hτ).comp
    (differentiable_id.const_mul (π : ℂ))).analyticAt t
  have h₄ := ((differentiable_jacobiThetaFour hτ).comp
    (differentiable_id.const_mul (π : ℂ))).analyticAt t
  exact (analyticAt_const.mul h₃).mul h₄

private theorem analyticAt_regularPart {τ t : ℂ} (hτ : 0 < τ.im) (ht : t ∈ centralStrip τ) :
    AnalyticAt ℂ (regularPart τ) t :=
  (differentiableOn_regularPart hτ).analyticAt ((isOpen_centralStrip τ).mem_nhds ht)

private theorem sin_ne_zero_of_thetaDenominator_ne_zero {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : thetaDenominator τ t ≠ 0) : sin (π * t) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 h
  refine ht ((thetaDenominator_eq_zero_iff hτ t).2 ⟨m, 0, ?_⟩)
  refine mul_left_cancel₀ pi_ne_zero ?_
  push_cast
  linear_combination hm

private theorem analyticAt_series {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : thetaDenominator τ t ≠ 0) : AnalyticAt ℂ (series τ) t := by
  obtain ⟨j, hj⟩ := exists_central_translate hτ t
  let v (s : ℂ) := s - j * τ
  have hv : v t ∈ centralStrip τ := by
    change |(t - j * τ).im| < 3 / 4 * τ.im
    linarith
  have hθ : thetaDenominator τ (v t) ≠ 0 := by
    intro hz
    apply ht
    simpa [v, hz] using thetaDenominator_add_lattice τ 0 j (v t)
  have h₁ : AnalyticAt ℂ (fun s ↦ 1 / sin (π * s)) (v t) :=
    analyticAt_const.div (by fun_prop) (sin_ne_zero_of_thetaDenominator_ne_zero hτ hθ)
  have hS : AnalyticAt ℂ (fun s ↦ 1 / sin (π * s) + regularPart τ s) (v t) :=
    h₁.add (analyticAt_regularPart hτ hv)
  have hM : AnalyticAt ℂ (fun s ↦ multiplier τ j (v s)) t := by
    unfold multiplier v
    fun_prop
  refine (hM.mul (hS.comp_of_eq (by unfold v; fun_prop) rfl)).congr ?_
  have hV : v ⁻¹' centralStrip τ ∈ 𝓝 t :=
    (show Continuous v by unfold v; fun_prop).continuousAt.preimage_mem_nhds
      ((isOpen_centralStrip τ).mem_nhds hv)
  filter_upwards [hV] with s hs
  have hstrip := (hasSum_term_of_strip hτ (t := v s) (le_of_lt hs)).tsum_eq
  have e := series_add_lattice τ 0 j (v s)
  simp only [v, Int.cast_zero, zero_add, sub_add_cancel, zpow_zero, one_mul] at e
  rw [e]
  exact congrArg (multiplier τ j (v s) * ·) hstrip.symm

private theorem analyticAt_comparison {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : thetaDenominator τ t ≠ 0) : AnalyticAt ℂ (comparison τ) t :=
  ((analyticAt_series hτ ht).sub
    ((analyticAt_thetaNumerator hτ t).div (analyticAt_thetaDenominator hτ t) ht)).div
      (analyticAt_thetaDenominator hτ t) ht

private theorem eq_mul_dslope_zero {f : ℂ → ℂ} (hf : f 0 = 0) (t : ℂ) :
    f t = t * dslope f 0 t := by
  simpa only [sub_zero, hf, smul_eq_mul] using (sub_smul_dslope f 0 t).symm

private theorem even_dslope_zero {f : ℂ → ℂ} (hf : Function.Odd f) :
    Function.Even (dslope f 0) := by
  intro t
  by_cases ht : t = 0
  · simp [ht]
  have h0 : f 0 = 0 := CharZero.eq_neg_self_iff.1 (by simpa only [neg_zero] using hf 0)
  rw [dslope_of_ne _ (neg_ne_zero.2 ht), dslope_of_ne _ ht, slope_def_field, slope_def_field,
    h0, hf t]
  simp

/-- The slope of `sin(π·)` at `0`. -/
private noncomputable def sineSlope : ℂ → ℂ := dslope (fun t ↦ sin (π * t)) 0

/-- The slope of `θ₁(π·|τ)` at `0`. -/
private noncomputable def thetaSlope (τ : ℂ) : ℂ → ℂ := dslope (thetaDenominator τ) 0

/-- The even function `thetaSlope τ − thetaNumerator τ · sineSlope`, which vanishes at `0`. -/
private noncomputable def slopeDiff (τ t : ℂ) : ℂ :=
  thetaSlope τ t - thetaNumerator τ t * sineSlope t

/-- The function `R` with `comparison τ t = dslope R 0 t / thetaSlope τ t` near `0`. -/
private noncomputable def germ (τ t : ℂ) : ℂ :=
  dslope (slopeDiff τ) 0 t / (sineSlope t * thetaSlope τ t) + regularPart τ t

private theorem analyticAt_sineSlope : AnalyticAt ℂ sineSlope 0 :=
  (show AnalyticAt ℂ (fun t : ℂ ↦ sin (π * t)) 0 by fun_prop).dslope 0

private theorem sineSlope_zero : sineSlope 0 = π := by
  have h : HasDerivAt (fun t : ℂ ↦ sin (π * t)) (cos 0 * π) 0 :=
    (hasDerivAt_sin 0).comp_of_eq (0 : ℂ) (hasDerivAt_const_mul (π : ℂ)) (by simp)
  rw [cos_zero, one_mul] at h
  rw [sineSlope, dslope_same, h.deriv]

private theorem thetaSlope_zero {τ : ℂ} (hτ : 0 < τ.im) :
    thetaSlope τ 0 = π * thetaNumerator τ 0 := by
  have hd := ((differentiable_jacobiThetaOne hτ) 0).hasDerivAt
  rw [deriv_jacobiThetaOne_zero] at hd
  have he : HasDerivAt (thetaDenominator τ)
      (jacobiThetaTwo 0 τ * jacobiThetaThree 0 τ * jacobiThetaFour 0 τ * π) 0 :=
    hd.comp_of_eq (0 : ℂ) (hasDerivAt_const_mul (π : ℂ)) (by simp)
  rw [thetaSlope, dslope_same, he.deriv]
  simp [thetaNumerator, mul_comm]

private theorem thetaNumerator_zero_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    thetaNumerator τ 0 ≠ 0 := by
  simpa [thetaNumerator] using mul_ne_zero (mul_ne_zero (jacobiThetaTwo_zero_ne_zero hτ)
    (jacobiThetaThree_zero_ne_zero hτ)) (jacobiThetaFour_zero_ne_zero hτ)

private theorem slopeDiff_zero {τ : ℂ} (hτ : 0 < τ.im) : slopeDiff τ 0 = 0 := by
  simp [slopeDiff, sineSlope_zero, thetaSlope_zero hτ, mul_comm]

private theorem even_slopeDiff (τ : ℂ) : Function.Even (slopeDiff τ) := by
  have hA : Function.Even sineSlope := even_dslope_zero fun t ↦ by simp only [mul_neg, sin_neg]
  have hB : Function.Even (thetaSlope τ) :=
    even_dslope_zero fun t ↦ by simp only [thetaDenominator, mul_neg, jacobiThetaOne_neg]
  intro t
  simp only [slopeDiff, hA t, hB t, thetaNumerator, mul_neg, jacobiThetaThree_neg,
    jacobiThetaFour_neg]

private theorem zero_mem_centralStrip {τ : ℂ} (hτ : 0 < τ.im) : (0 : ℂ) ∈ centralStrip τ := by
  change |(0 : ℂ).im| < 3 / 4 * τ.im
  simp [hτ]

private theorem analyticAt_germ {τ : ℂ} (hτ : 0 < τ.im) : AnalyticAt ℂ (germ τ) 0 := by
  have hb : AnalyticAt ℂ (thetaSlope τ) 0 := (analyticAt_thetaDenominator hτ 0).dslope 0
  have hF : AnalyticAt ℂ (slopeDiff τ) 0 :=
    hb.sub ((analyticAt_thetaNumerator hτ 0).mul analyticAt_sineSlope)
  refine ((hF.dslope 0).div (analyticAt_sineSlope.mul hb) ?_).add
    (analyticAt_regularPart hτ (zero_mem_centralStrip hτ))
  rw [Pi.mul_apply, sineSlope_zero, thetaSlope_zero hτ]
  exact mul_ne_zero pi_ne_zero (mul_ne_zero pi_ne_zero (thetaNumerator_zero_ne_zero hτ))

private theorem germ_zero (τ : ℂ) : germ τ 0 = 0 := by
  simp [germ, dslope_same, (even_slopeDiff τ).deriv_zero, regularPart_zero]

private theorem exists_analyticAt_comparison_germ {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ comparison τ =ᶠ[𝓝[≠] 0] G := by
  have ha : AnalyticAt ℂ sineSlope 0 := analyticAt_sineSlope
  have hb : AnalyticAt ℂ (thetaSlope τ) 0 := (analyticAt_thetaDenominator hτ 0).dslope 0
  have ha_ne : sineSlope 0 ≠ 0 := sineSlope_zero ▸ pi_ne_zero
  have hb_ne : thetaSlope τ 0 ≠ 0 :=
    thetaSlope_zero hτ ▸ mul_ne_zero pi_ne_zero (thetaNumerator_zero_ne_zero hτ)
  refine ⟨fun t ↦ dslope (germ τ) 0 t / thetaSlope τ t, ((analyticAt_germ hτ).dslope 0).div hb
    hb_ne, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((isOpen_centralStrip τ).mem_nhds (zero_mem_centralStrip hτ)),
    nhdsWithin_le_nhds (ha.continuousAt.eventually_ne ha_ne),
    nhdsWithin_le_nhds (hb.continuousAt.eventually_ne hb_ne), self_mem_nhdsWithin]
    with t ht hat hbt (ht₀ : t ≠ 0)
  have hseries := (hasSum_term_of_strip hτ (t := t) (le_of_lt ht)).tsum_eq
  have ha_t : sin (π * t) = t * sineSlope t :=
    eq_mul_dslope_zero (f := fun t ↦ sin (π * t)) (by simp) t
  have hb_t : thetaDenominator τ t = t * thetaSlope τ t :=
    eq_mul_dslope_zero (f := thetaDenominator τ) (by simp [thetaDenominator, jacobiThetaOne_zero]) t
  have hF_t : slopeDiff τ t = t * dslope (slopeDiff τ) 0 t :=
    eq_mul_dslope_zero (slopeDiff_zero hτ) t
  have hR_t := eq_mul_dslope_zero (germ_zero τ) t
  rw [comparison, quotient, series, hseries, ha_t, hb_t]
  have hsub : 1 / (t * sineSlope t) - thetaNumerator τ t / (t * thetaSlope τ t) =
      dslope (slopeDiff τ) 0 t / (sineSlope t * thetaSlope τ t) := by
    rw [slopeDiff] at hF_t
    field_simp
    linear_combination hF_t
  rw [show 1 / (t * sineSlope t) + regularPart τ t - thetaNumerator τ t / (t * thetaSlope τ t) =
    (1 / (t * sineSlope t) - thetaNumerator τ t / (t * thetaSlope τ t)) + regularPart τ t by ring,
    hsub]
  change germ τ t / (t * thetaSlope τ t) = _
  rw [hR_t, mul_div_mul_left _ _ ht₀]

private theorem meromorphicAt_and_order_comparison {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    MeromorphicAt (comparison τ) t ∧ 0 ≤ meromorphicOrderAt (comparison τ) t := by
  by_cases ht : thetaDenominator τ t = 0
  · obtain ⟨m, j, hT⟩ := (thetaDenominator_eq_zero_iff hτ t).1 ht
    obtain ⟨G, hG, hcomp⟩ := exists_analyticAt_comparison_germ hτ
    have hsub : AnalyticAt ℂ (fun u : ℂ ↦ u - t) t := by fun_prop
    have hlimit : Tendsto (fun u : ℂ ↦ u - t) (𝓝[≠] t) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa only [sub_self] using hsub.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_ne_zero.2 hu
    have hg : AnalyticAt ℂ (fun u ↦ (-1 : ℂ) ^ j * G (u - t)) t :=
      analyticAt_const.mul (hG.comp_of_eq hsub (sub_self t))
    have he : comparison τ =ᶠ[𝓝[≠] t] fun u ↦ (-1 : ℂ) ^ j * G (u - t) := by
      filter_upwards [hcomp.comp_tendsto hlimit] with u hu
      change comparison τ (u - t) = G (u - t) at hu
      simpa only [← hT, sub_add_cancel, hu] using comparison_add_lattice τ m j (u - t)
    exact ⟨hg.meromorphicAt.congr he.symm, by
      rw [meromorphicOrderAt_congr he]
      exact hg.meromorphicOrderAt_nonneg⟩
  · have h := analyticAt_comparison hτ ht
    exact ⟨h.meromorphicAt, h.meromorphicOrderAt_nonneg⟩

/-- The comparison function is elliptic for the periods `1` and `2τ`. -/
private theorem isEllipticFunction_comparison {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ L : PeriodPair, L.IsEllipticFunction (comparison τ) := by
  have hind : LinearIndependent ℝ ![(1 : ℂ), 2 * τ] := by
    refine LinearIndependent.pair_iff.2 fun x y h ↦ ?_
    have hy : y = 0 := by simpa [hτ.ne'] using congrArg im h
    subst y
    exact ⟨by simpa using congrArg re h, rfl⟩
  refine ⟨⟨1, 2 * τ, hind⟩, fun s ↦ (meromorphicAt_and_order_comparison hτ s).1, ?_⟩
  intro l hl s
  obtain ⟨m, j, rfl⟩ := PeriodPair.mem_lattice.1 hl
  have hh := comparison_add_lattice τ m (2 * j) s
  rw [(show Even (2 * j) from even_two.mul_right j).neg_one_zpow, one_mul] at hh
  convert hh using 2
  push_cast
  ring

private theorem comparison_eq_zero {τ t : ℂ} (hτ : 0 < τ.im)
    (ht : thetaDenominator τ t ≠ 0) : comparison τ t = 0 := by
  obtain ⟨L, hL⟩ := isEllipticFunction_comparison hτ
  obtain ⟨c, hc⟩ := hL.exists_eventuallyEq_const
    fun s ↦ (meromorphicAt_and_order_comparison hτ s).2
  have hc' (s : ℂ) (hs : thetaDenominator τ s ≠ 0) : comparison τ s = c := by
    have h1 := eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.1 hc s (mem_univ s)
    refine tendsto_nhds_unique (l := 𝓝[≠] s)
      ((analyticAt_comparison hτ hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [h1] with u hu using (hu (mem_univ u)).symm
  have ht' : thetaDenominator τ (t + τ) ≠ 0 := by
    have h := thetaDenominator_add_lattice τ 0 1 t
    rw [Int.cast_zero, Int.cast_one, zero_add, one_mul, zero_add, zpow_one] at h
    exact h.symm ▸ mul_ne_zero (mul_ne_zero (by norm_num) (multiplier_ne_zero τ 1 t)) ht
  have hs := comparison_add_lattice τ 0 1 t
  simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add, zpow_one, neg_one_mul] at hs
  rw [hc' _ ht', hc' _ ht] at hs
  exact (hc' _ ht).trans (CharZero.eq_neg_self_iff.1 hs)

private theorem series_zero (τ : ℂ) : series τ 0 = 0 := by
  refine (tsum_congr fun n ↦ ?_).trans (regularPart_zero τ)
  by_cases hn : n = 0 <;> simp [regularTerm, term, hn]

/-- The cosecant series sums to the theta quotient everywhere: at the lattice points both are
`0`, the series because its terms cancel in pairs. -/
private theorem hasSum_term {τ : ℂ} (hτ : 0 < τ.im) (t : ℂ) :
    HasSum (fun n ↦ term τ n t) (quotient τ t) := by
  by_cases ht : thetaDenominator τ t = 0
  · obtain ⟨m, j, rfl⟩ := (thetaDenominator_eq_zero_iff hτ t).1 ht
    have h := series_add_lattice τ m j 0
    rw [zero_add, series_zero, mul_zero] at h
    rw [quotient, ht, div_zero, ← h]
    exact (summable_term hτ _).hasSum
  have he : series τ t = quotient τ t :=
    sub_eq_zero.1 ((div_eq_zero_iff.1 (comparison_eq_zero hτ ht)).resolve_right ht)
  exact he ▸ (summable_term hτ t).hasSum

private theorem summand_eq_neg_term (τ t : ℂ) (n : ℤ) :
    2 * (-1) ^ n * cexp (π * I * τ * n ^ 2) * cexp (2 * I * n * (π * t + π / 2)) /
        (cexp (-(π * I * τ * n)) * cexp (-(I * (π * t + π / 2))) +
          cexp (π * I * τ * n) * cexp (I * (π * t + π / 2))) = -term τ n t := by
  have hn : (-1 : ℂ) ^ n * cexp (π * I * τ * n ^ 2) * cexp (2 * I * n * (π * t + π / 2)) =
      jacobiTheta₂_term n t τ := by
    rw [neg_one_zpow_eq_exp_intCast_mul_pi_mul_I, ← exp_add, ← exp_add, jacobiTheta₂_term,
      exp_eq_exp_iff_exists_int]
    exact ⟨n, by ring⟩
  have hd : cexp (-(π * I * τ * n)) * cexp (-(I * (π * t + π / 2))) +
      cexp (π * I * τ * n) * cexp (I * (π * t + π / 2)) = -2 * sin (π * (t + n * τ)) := by
    have hw (x : ℂ) : cexp (-x * I) + cexp (x * I) = 2 * cos x := by
      rw [exp_mul_I, exp_mul_I, cos_neg, sin_neg]
      ring
    calc
      _ = cexp (-(π * (t + n * τ) + π / 2) * I) + cexp ((π * (t + n * τ) + π / 2) * I) := by
        rw [← exp_add, ← exp_add]
        ring_nf
      _ = _ := by
        rw [hw, cos_add_pi_div_two]
        ring
  rw [mul_assoc 2, mul_assoc 2, hn, hd, term]
  by_cases h : sin (π * (t + n * τ)) = 0
  · simp [h]
  · field_simp

end WatsonExpansion

open WatsonExpansion

/-- **Watson's expansion** (DLMF 20.8.1): for `0 < τ.im`, with `q = e^{iπτ}`,
`θ₂(0|τ)θ₃(z|τ)θ₄(z|τ)/θ₂(z|τ) = 2 ∑_{n∈ℤ} (-1)ⁿ q^{n²} e^{2inz}/(q^{-n} e^{-iz} + qⁿ e^{iz})`.
At the zeros of `θ₂(z|τ)` both sides are `0`. -/
theorem hasSum_watson {z τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ ↦ 2 * (-1) ^ n * cexp (π * I * τ * n ^ 2) * cexp (2 * I * n * z) /
        (cexp (-(π * I * τ * n)) * cexp (-(I * z)) + cexp (π * I * τ * n) * cexp (I * z)))
      (jacobiThetaTwo 0 τ * jacobiThetaThree z τ * jacobiThetaFour z τ / jacobiThetaTwo z τ) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℂ, z = π * t + π / 2 :=
    ⟨z / π - 1 / 2, by field_simp [pi_ne_zero]; ring⟩
  rw [jacobiThetaTwo_add_pi_div_two, jacobiThetaThree_add_pi_div_two,
    jacobiThetaFour_add_pi_div_two]
  convert (hasSum_term hτ t).neg using 1
  · exact funext (summand_eq_neg_term τ t)
  · rw [quotient, thetaNumerator, thetaDenominator, div_neg]
    ring

end TauCeti
