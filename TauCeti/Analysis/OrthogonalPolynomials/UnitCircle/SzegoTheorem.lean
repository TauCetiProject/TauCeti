/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.BernsteinSzego
-- Proof-only: the entropy of a reciprocal density and its semicontinuity, the Mahler measure, the
-- zeros and norms of the orthogonal polynomials, and infinite products.
import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Support
import TauCeti.Analysis.OrthogonalPolynomials.UnitCircle.Zeros
import TauCeti.Analysis.Polynomial.MahlerMeasure
import TauCeti.Analysis.Polynomial.MahlerMeasure.Circle
import TauCeti.InformationTheory.KullbackLeibler.Reciprocal
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.LogLikelihoodRatio
import TauCeti.MeasureTheory.Measure.PolynomialZeroLocus
import TauCeti.MeasureTheory.Measure.Real

/-!
# Szegő's theorem

Let `m` be normalized arc length on the unit circle and `w` the density of the absolutely
continuous part of a finite measure `μ`. Szegő's theorem says that the squared norms
`‖Φₙ‖² = μ(circle) ∏_{j<n} (1 - |αⱼ|²)` of the monic orthogonal polynomials of `μ` converge to
`exp ∫ log w dm` if `w > 0` almost everywhere and `log w` is integrable, and to `0` otherwise. The
singular part of `μ` plays no role.

The proof reads the theorem as a statement on relative entropy. With `M = μ(circle)`,
`klDiv m μ = M - 1 - ∫ log w dm` under the Szegő condition, and `klDiv m μ = ∞` without it. The
Bernstein-Szegő approximation `μₙ = ‖Φₙ‖² |Φₙ|⁻² dm` has `klDiv m μₙ = M - 1 - log ‖Φₙ‖²`, since
the mean of `log |Φₙ|` over the circle is `0`: `Φₙ` is monic with all zeros in the disc. The
variational formula for the entropy, with the test function `log (|Φₙ|² / ‖Φₙ‖²)`, gives
`klDiv m μₙ ≤ klDiv m μ`, and `μₙ → μ` weakly together with the lower semicontinuity of the entropy
gives the reverse inequality in the limit. So `klDiv m μₙ → klDiv m μ`, which is Szegő's theorem for
a measure `μ` that no finite set carries. A nonzero measure carried by a finite set has a Verblunsky
coefficient of modulus one, and the products vanish from there on.

## Main definitions

* `MeasureTheory.Measure.circleWeight μ`: the density of `μ` with respect to `m`, as a real
  function.
* `TauCeti.SzegoCondition μ`: the density is positive `m`-almost everywhere and its logarithm is
  integrable.

## Main statements

* `MeasureTheory.Measure.circleWeight_withDensity_ofReal`: the density of `w dm` is `w`, for a
  nonnegative `w`.
* `TauCeti.szegoCondition_iff_klDiv_ne_top`: for a σ-finite measure the Szegő condition says that
  `klDiv m μ < ∞`.
* `TauCeti.SzegoCondition.isNontrivial`: no finite set carries a measure with the Szegő condition.
* `TauCeti.klDiv_normalizedCircleArcLength_of_not_isNontrivial`: `klDiv m μ = ∞` if a finite set
  carries `μ`.
* `TauCeti.SzegoCondition.toReal_klDiv`: `klDiv m μ = M - 1 - ∫ log w dm` for a finite measure with
  the Szegő condition.
* `TauCeti.klDiv_bernsteinSzegoMeasure` and `TauCeti.szegoCondition_bernsteinSzegoMeasure`: the
  entropy `klDiv m (c |P|⁻² dm)` for `c > 0` and `P ≠ 0`, and the Szegő condition for these
  measures.
* `TauCeti.klDiv_bernsteinSzego`, `TauCeti.klDiv_bernsteinSzego_le` and
  `TauCeti.tendsto_klDiv_bernsteinSzego`: for a finite measure `μ`, `klDiv m μₙ` is at most
  `klDiv m μ` and converges to it; if no finite set carries `μ`, then
  `klDiv m μₙ = M - 1 - log (M ∏_{j<n} (1 - |αⱼ|²))`.
* `TauCeti.tendsto_measureReal_univ_mul_verblunskyProd` and
  `TauCeti.tendsto_measureReal_univ_mul_verblunskyProd_zero`: Szegő's theorem for finite measures,
  and its degenerate case.
* `TauCeti.tendsto_verblunskyProd`: Szegő's theorem for probability measures, and
  `TauCeti.tendsto_verblunskyProd_zero`: its degenerate case, for nonzero finite measures.
* `TauCeti.szegoCondition_iff_isNontrivial_and_summable`: a finite measure satisfies the Szegő
  condition if and only if no finite set carries it and `∑ |αₙ|² < ∞`.

## References

* S. Khrushchev, *Orthogonal Polynomials and Continued Fractions: From Euler's Point of View*,
  Encyclopedia of Mathematics and its Applications 122, Cambridge University Press, 2008,
  Theorem 8.43, p. 347.
* B. Simon, *OPUC on one foot*, Bull. Amer. Math. Soc. 42 (2005), Theorem 8.1 and Corollary 8.3
  in §8 of the preprint arXiv:math/0502485v1.
* L. Golinskii, *Orthogonal polynomials on the unit circle*, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, *Encyclopedia of Special Functions: The Askey-Bateman Project*,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; Theorem 9.3.1 and (9.3.4), p. 207.

The use of the lower semicontinuity of the entropy follows
`TauCeti.klDiv_normalizedCircleArcLength_toCircle_diracSpectralMeasure_le`, the Szegő condition for
Dirac systems.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Polynomial Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-! ## The density with respect to normalized arc length -/

/-- The density of a measure on the unit circle with respect to normalized arc length, as a real
function. For a σ-finite measure it is the density of the absolutely continuous part. -/
def circleWeight (μ : Measure Circle) (z : Circle) : ℝ :=
  (μ.rnDeriv TauCeti.normalizedCircleArcLength z).toReal

variable {μ : Measure Circle}

/-- The defining formula of `circleWeight`. -/
theorem circleWeight_def (μ : Measure Circle) (z : Circle) :
    μ.circleWeight z = (μ.rnDeriv TauCeti.normalizedCircleArcLength z).toReal := (rfl)

/-- The density is nonnegative. -/
theorem circleWeight_nonneg (μ : Measure Circle) (z : Circle) : 0 ≤ μ.circleWeight z := by
  simp [circleWeight_def]

/-- The density is measurable. -/
@[fun_prop]
theorem measurable_circleWeight (μ : Measure Circle) : Measurable μ.circleWeight := by
  simpa only [funext (circleWeight_def μ)] using (μ.measurable_rnDeriv _).ennreal_toReal

/-- The density of a finite measure is integrable. -/
theorem integrable_circleWeight [IsFiniteMeasure μ] :
    Integrable μ.circleWeight TauCeti.normalizedCircleArcLength := by
  simpa only [funext (circleWeight_def μ)] using integrable_toReal_rnDeriv

/-- The density of `w dm` with respect to normalized arc length `m` is `w`, if `w` is nonnegative
`m`-almost everywhere. -/
theorem circleWeight_withDensity_ofReal {w : Circle → ℝ}
    (hw : AEMeasurable w TauCeti.normalizedCircleArcLength)
    (h0 : 0 ≤ᵐ[TauCeti.normalizedCircleArcLength] w) :
    (TauCeti.normalizedCircleArcLength.withDensity fun z ↦ ENNReal.ofReal (w z)).circleWeight
      =ᵐ[TauCeti.normalizedCircleArcLength] w := by
  filter_upwards [rnDeriv_withDensity₀ _ hw.ennreal_ofReal, h0] with z hz h0z
  rw [circleWeight_def, hz, ENNReal.toReal_ofReal h0z]

/-- The density of normalized arc length with respect to itself is `1`. -/
theorem circleWeight_normalizedCircleArcLength :
    TauCeti.normalizedCircleArcLength.circleWeight =ᵐ[TauCeti.normalizedCircleArcLength] 1 := by
  simpa using circleWeight_withDensity_ofReal (w := 1) aemeasurable_const
    (.of_forall fun _ ↦ zero_le_one)

end MeasureTheory.Measure

namespace TauCeti

variable {μ ν : Measure Circle} {c : ℝ} {P : ℂ[X]}

/-! ## The Szegő condition -/

/-- The Szegő condition on a measure on the unit circle: its density with respect to normalized arc
length is positive almost everywhere, and the logarithm of the density is integrable. The first part
is not implied by the second, since `Real.log 0 = 0`. -/
def SzegoCondition (μ : Measure Circle) : Prop :=
  (∀ᵐ z ∂normalizedCircleArcLength, 0 < μ.circleWeight z) ∧
    Integrable (fun z ↦ Real.log (μ.circleWeight z)) normalizedCircleArcLength

/-- The defining formula of `SzegoCondition`. -/
theorem szegoCondition_iff : SzegoCondition μ ↔
    (∀ᵐ z ∂normalizedCircleArcLength, 0 < μ.circleWeight z) ∧
      Integrable (fun z ↦ Real.log (μ.circleWeight z)) normalizedCircleArcLength := Iff.rfl

/-- The Szegő condition depends only on the density up to null sets. -/
theorem szegoCondition_congr
    (h : μ.circleWeight =ᵐ[normalizedCircleArcLength] ν.circleWeight) :
    SzegoCondition μ ↔ SzegoCondition ν := by
  rw [szegoCondition_iff, szegoCondition_iff,
    integrable_congr (h.mono fun z hz ↦ congrArg Real.log hz)]
  exact and_congr_left' (eventually_congr (h.mono fun z hz ↦ by rw [hz]))

/-- A σ-finite measure satisfies the Szegő condition exactly when the relative entropy of normalized
arc length with respect to it is finite. -/
theorem szegoCondition_iff_klDiv_ne_top [SigmaFinite μ] :
    SzegoCondition μ ↔ klDiv normalizedCircleArcLength μ ≠ ∞ := by
  rw [Ne, klDiv_eq_top_iff_reverse_rnDeriv, not_not, szegoCondition_iff]
  simp only [Measure.circleWeight_def]

/-- A measure with the Szegő condition is nontrivial: no finite set carries it. -/
theorem SzegoCondition.isNontrivial (h : SzegoCondition μ) : IsNontrivial μ :=
  isNontrivial_iff.2 fun s hs ↦ by
    have hsing : μ ⟂ₘ normalizedCircleArcLength :=
      ⟨(↑s)ᶜ, s.measurableSet.compl, hs, by simpa using s.finite_toSet.measure_zero _⟩
    obtain ⟨z, hz, hz0⟩ := ((szegoCondition_iff.1 h).1.and hsing.rnDeriv_ae_eq_zero).exists
    simp [Measure.circleWeight_def, hz0] at hz

/-- If a finite set carries a measure, the relative entropy of normalized arc length with
respect to it is infinite. -/
theorem klDiv_normalizedCircleArcLength_of_not_isNontrivial (hμ : ¬IsNontrivial μ) :
    klDiv normalizedCircleArcLength μ = ∞ :=
  klDiv_of_not_ac fun h ↦ hμ (IsNontrivial.of_nullSingletonClass.mono_ac h)

/-- For a finite measure `μ` of mass `M` with the Szegő condition and density `w`, the relative
entropy of normalized arc length `m` with respect to `μ` is the real number
`M - 1 - ∫ log w dm`, which is therefore nonnegative. -/
theorem SzegoCondition.toReal_klDiv [IsFiniteMeasure μ] (h : SzegoCondition μ) :
    (klDiv normalizedCircleArcLength μ).toReal =
      μ.real univ - 1 - ∫ z, Real.log (μ.circleWeight z) ∂normalizedCircleArcLength := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 (szegoCondition_iff_klDiv_ne_top.1 h)
  rw [InformationTheory.toReal_klDiv hac hint,
    integral_congr_ae (llr_ae_eq_neg_log_rnDeriv hac), integral_neg,
    probReal_univ (μ := normalizedCircleArcLength)]
  simp only [Measure.circleWeight_def]
  ring

/-! ## The entropy of the Bernstein-Szegő measures -/

/-- The logarithm of the density of `c |P|⁻² dm`. -/
private theorem log_circleWeight_bernsteinSzegoMeasure (hc : 0 < c) (hP : P ≠ 0) :
    ∀ᵐ z ∂normalizedCircleArcLength, 0 < (bernsteinSzegoMeasure c P).circleWeight z ∧
      Real.log ((bernsteinSzegoMeasure c P).circleWeight z) =
        Real.log c - 2 * Real.log ‖P.eval (z : ℂ)‖ := by
  rw [bernsteinSzegoMeasure_eq_withDensity]
  filter_upwards [Measure.circleWeight_withDensity_ofReal (w := fun z : Circle ↦
      c / ‖P.eval (z : ℂ)‖ ^ 2) (by fun_prop) (.of_forall fun z ↦ by positivity),
    ae_eval_ne_zero hP Circle.coe_injective] with z hz hPz
  rw [hz, Real.log_div hc.ne' (by positivity), Real.log_pow]
  exact ⟨by positivity, by norm_num⟩

/-- For `c > 0` and `P ≠ 0` the measure `c |P|⁻² dm` satisfies the Szegő condition. The zeros of `P`
may lie anywhere, also on the circle. -/
theorem szegoCondition_bernsteinSzegoMeasure (hc : 0 < c) (hP : P ≠ 0) :
    SzegoCondition (bernsteinSzegoMeasure c P) := by
  have h := log_circleWeight_bernsteinSzegoMeasure hc hP
  exact szegoCondition_iff.2 ⟨h.mono fun _ ↦ And.left, (((integrable_const _).sub
    ((integrable_log_norm_eval_circle P).const_mul 2)).congr (h.mono fun _ hz ↦ hz.2.symm))⟩

/-- Normalized arc length satisfies the Szegő condition. -/
theorem szegoCondition_normalizedCircleArcLength : SzegoCondition normalizedCircleArcLength := by
  simpa using szegoCondition_bernsteinSzegoMeasure one_pos (one_ne_zero (α := ℂ[X]))

/-- For `c > 0` and `P ≠ 0`, the relative entropy of normalized arc length `m` with respect to
`c |P|⁻² dm` is `M - 1 - log c + 2 ∫ log |P| dm`; the integral is the logarithmic Mahler measure of
`P`, and `M` is the total mass of `c |P|⁻² dm`, read as `0` if the mass is infinite because `P` has
a zero on the circle. -/
theorem klDiv_bernsteinSzegoMeasure (hc : 0 < c) (hP : P ≠ 0) :
    klDiv normalizedCircleArcLength (bernsteinSzegoMeasure c P) = ENNReal.ofReal
      ((bernsteinSzegoMeasure c P).real univ - 1 - Real.log c + 2 * P.logMahlerMeasure) := by
  have : SigmaFinite (bernsteinSzegoMeasure c P) := by
    rw [bernsteinSzegoMeasure_eq_withDensity]
    infer_instance
  have h := szegoCondition_iff.1 (szegoCondition_bernsteinSzegoMeasure hc hP)
  have hlog := integral_congr_ae
    ((log_circleWeight_bernsteinSzegoMeasure hc hP).mono fun _ ↦ And.right)
  simp only [Measure.circleWeight_def] at h hlog
  rw [klDiv_of_ae_pos_reverse_rnDeriv h.1 h.2, hlog, integral_sub (integrable_const _)
    ((integrable_log_norm_eval_circle P).const_mul 2), integral_const_mul,
    integral_log_norm_eval_circle]
  simp [sub_add]

/-! ## Szegő's theorem -/

section Nontrivial

variable [IsFiniteMeasure μ]

/-- The squared norms `M ∏_{j<n} (1 - |αⱼ|²)` of a nontrivial finite measure are positive. -/
private theorem measureReal_univ_mul_verblunskyProd_pos (hμ : IsNontrivial μ) (n : ℕ) :
    0 < μ.real univ * verblunskyProd μ n := by
  simpa [polyInner_monicOP_self hμ] using hμ.re_polyInner_self_pos (monicOP_monic μ n).ne_zero

omit [IsFiniteMeasure μ] in
/-- The mean of `log |Φₙ|` over the unit circle is `0`, since `Φₙ` is monic with all zeros in the
disc. -/
private theorem logMahlerMeasure_monicOP (hμ : IsNontrivial μ) (n : ℕ) :
    (monicOP μ n).logMahlerMeasure = 0 := by
  rw [logMahlerMeasure_eq_log_MahlerMeasure, mahlerMeasure_eq_norm_leadingCoeff_of_norm_le_one
    fun z hz ↦ (μ.norm_lt_one_of_isRoot_monicOP hμ (isRoot_of_mem_roots hz)).le,
    (monicOP_monic μ n).leadingCoeff, norm_one, Real.log_one]

/-- For a nontrivial finite measure `μ` of mass `M`, the relative entropy of normalized arc length
with respect to the `n`-th Bernstein-Szegő approximation is
`M - 1 - log (M ∏_{j<n} (1 - |αⱼ|²))`. -/
theorem klDiv_bernsteinSzego (hμ : IsNontrivial μ) (n : ℕ) :
    klDiv normalizedCircleArcLength (bernsteinSzego μ n) =
      ENNReal.ofReal (μ.real univ - 1 - Real.log (μ.real univ * verblunskyProd μ n)) := by
  have hfin := isFiniteMeasure_bernsteinSzego hμ n
  have hmass : (bernsteinSzego μ n).real univ = μ.real univ := by
    rw [measureReal_def, bernsteinSzego_univ hμ, measureReal_def]
  rw [bernsteinSzego_def, polyInner_monicOP_self hμ, Complex.ofReal_re] at hfin hmass ⊢
  rw [klDiv_bernsteinSzegoMeasure (measureReal_univ_mul_verblunskyProd_pos hμ n)
    (monicOP_monic μ n).ne_zero, hmass, logMahlerMeasure_monicOP hμ, mul_zero, add_zero]

/-- The relative entropy of normalized arc length with respect to a Bernstein-Szegő approximation of
a finite measure is at most that with respect to the measure itself. -/
theorem klDiv_bernsteinSzego_le (μ : Measure Circle) [IsFiniteMeasure μ] (n : ℕ) :
    klDiv normalizedCircleArcLength (bernsteinSzego μ n) ≤ klDiv normalizedCircleArcLength μ := by
  by_cases hμ : IsNontrivial μ
  swap
  · rw [klDiv_normalizedCircleArcLength_of_not_isNontrivial hμ]
    exact le_top
  have hpos := measureReal_univ_mul_verblunskyProd_pos hμ n
  set N := μ.real univ * verblunskyProd μ n
  -- The test function is `log (|Φₙ|² / N)`, whose exponential has integral `1` against `μ`.
  let f : Circle → ℝ := fun z ↦ 2 * Real.log ‖(monicOP μ n).eval (z : ℂ)‖ - Real.log N
  have hexp : (fun z ↦ Real.exp (f z)) = fun z : Circle ↦
      ‖(monicOP μ n).eval (z : ℂ)‖ ^ 2 / N := by
    funext z
    have hz : 0 < ‖(monicOP μ n).eval (z : ℂ)‖ := norm_pos_iff.2 fun h ↦
      (μ.norm_lt_one_of_isRoot_monicOP hμ (IsRoot.def.2 h)).ne z.norm_coe
    rw [Real.exp_sub, Real.exp_log hpos, two_mul, Real.exp_add, Real.exp_log hz, sq]
  have hint : Integrable (fun z ↦ Real.exp (f z)) μ := by
    rw [hexp]
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hone : ∫ z, Real.exp (f z) ∂μ = 1 := by
    have h := polyInner_self_eq_integral_norm_sq μ (monicOP μ n)
    rw [polyInner_monicOP_self hμ, Complex.ofReal_inj] at h
    rw [hexp, integral_div, ← h, div_self hpos.ne']
  have hlog := (integrable_log_norm_eval_circle (monicOP μ n)).const_mul 2
  have hf : ∫ z, f z ∂normalizedCircleArcLength = -Real.log N := by
    rw [integral_sub hlog (integrable_const _), integral_const_mul,
      integral_log_norm_eval_circle, logMahlerMeasure_monicOP hμ]
    simp
  have h := ofReal_integral_sub_integral_exp_sub_one_le_klDiv (f := f)
    (hlog.sub (integrable_const _)) hint
  rw [hf, integral_sub hint (integrable_const _), hone] at h
  rw [klDiv_bernsteinSzego hμ]
  refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_)).trans h
  simp only [integral_const, smul_eq_mul, mul_one]
  ring

/-- **Convergence of the entropy.** For a finite measure `μ`, the relative entropies of
normalized arc length with respect to the Bernstein-Szegő approximations of `μ` converge to that
with respect to `μ`, which may be infinite. -/
theorem tendsto_klDiv_bernsteinSzego (μ : Measure Circle) [IsFiniteMeasure μ] :
    Tendsto (fun n ↦ klDiv normalizedCircleArcLength (bernsteinSzego μ n)) atTop
      (𝓝 (klDiv normalizedCircleArcLength μ)) := by
  by_cases hμ : IsNontrivial μ
  swap
  · -- The approximations are eventually `0`.
    rw [klDiv_normalizedCircleArcLength_of_not_isNontrivial hμ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_polyInner_monicOP_self_eq_zero hμ] with n hn
    rw [bernsteinSzego_def, hn, Complex.zero_re, bernsteinSzegoMeasure_of_nonpos le_rfl,
      klDiv_zero_right]
  let m : FiniteMeasure Circle := ⟨normalizedCircleArcLength, inferInstance⟩
  have h := (tendsto_const_nhds (x := m)).prodMk_nhds (tendsto_bernsteinSzego hμ)
  exact tendsto_order.2 ⟨fun y hy ↦ h.eventually (lowerSemicontinuous_klDiv_finiteMeasure _ y hy),
    fun y hy ↦ .of_forall fun n ↦ (klDiv_bernsteinSzego_le μ n).trans_lt hy⟩

/-- **Szegő's theorem.** Let `μ` be a finite measure on the unit circle whose density `w` with
respect to normalized arc length `m` is positive almost everywhere with integrable logarithm. Then
the squared norms `μ(circle) ∏_{j<n} (1 - |αⱼ|²)` of its monic orthogonal polynomials converge to
`exp ∫ log w dm`. -/
theorem tendsto_measureReal_univ_mul_verblunskyProd (hS : SzegoCondition μ) :
    Tendsto (fun n ↦ μ.real univ * verblunskyProd μ n) atTop
      (𝓝 (Real.exp (∫ z, Real.log (μ.circleWeight z) ∂normalizedCircleArcLength))) := by
  have hμ := hS.isNontrivial
  have hlog (n : ℕ) : (klDiv normalizedCircleArcLength (bernsteinSzego μ n)).toReal =
      μ.real univ - 1 - Real.log (μ.real univ * verblunskyProd μ n) := by
    rw [klDiv_bernsteinSzego hμ, ENNReal.toReal_ofReal]
    have h := antitone_re_polyInner_monicOP_self μ n.zero_le
    simp only [polyInner_monicOP_self hμ, Complex.ofReal_re, verblunskyProd_zero, mul_one] at h
    linarith [Real.log_le_sub_one_of_pos (measureReal_univ_mul_verblunskyProd_pos hμ n)]
  have h := (ENNReal.tendsto_toReal (szegoCondition_iff_klDiv_ne_top.1 hS)).comp
    (tendsto_klDiv_bernsteinSzego μ)
  simp only [Function.comp_def, hlog, hS.toReal_klDiv] at h
  refine ((h.const_sub (μ.real univ - 1)).rexp.congr fun n ↦ ?_).trans_eq ?_
  · rw [sub_sub_cancel, Real.exp_log (measureReal_univ_mul_verblunskyProd_pos hμ n)]
  · rw [sub_sub_cancel]

end Nontrivial

/-- **Szegő's theorem, the degenerate case.** If the density of a measure on the unit circle fails
to be positive almost everywhere, or its logarithm is not integrable, then the squared norms
`μ(circle) ∏_{j<n} (1 - |αⱼ|²)` of the monic orthogonal polynomials converge to `0`. For a measure
of infinite mass they are all `0`, since then `μ.real univ = 0`. -/
theorem tendsto_measureReal_univ_mul_verblunskyProd_zero (hS : ¬SzegoCondition μ) :
    Tendsto (fun n ↦ μ.real univ * verblunskyProd μ n) atTop (𝓝 0) := by
  by_cases h0 : μ.real univ = 0
  · simp [h0]
  have := isFiniteMeasure_of_measureReal_univ_ne_zero h0
  have : NeZero μ := ⟨by rintro rfl; simp at h0⟩
  by_cases hμ : IsNontrivial μ
  · have h := tendsto_klDiv_bernsteinSzego μ
    rw [not_not.1 (szegoCondition_iff_klDiv_ne_top.not.1 hS)] at h
    simp only [klDiv_bernsteinSzego hμ, ENNReal.tendsto_ofReal_nhds_top] at h
    -- The logarithms of the squared norms tend to `-∞`.
    have hlog : Tendsto (fun n ↦ Real.log (μ.real univ * verblunskyProd μ n)) atTop atBot := by
      simpa using tendsto_atBot_add_const_left _ (μ.real univ - 1) (tendsto_neg_atTop_atBot.comp h)
    exact (Real.tendsto_exp_atBot.comp hlog).congr fun n ↦
      Real.exp_log (measureReal_univ_mul_verblunskyProd_pos hμ n)
  · -- Some Verblunsky coefficient has modulus one, and the products vanish after it.
    obtain ⟨N, hN⟩ : ∃ N, ‖verblunsky μ N‖ = 1 := by
      simpa [isNontrivial_iff_forall_norm_verblunsky_ne_one] using hμ
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop N).mono fun n hn ↦ ?_)
    dsimp only
    rw [verblunskyProd_def, Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp [hN]), mul_zero]

/-- **Szegő's theorem.** If the density `w` of a probability measure on the unit circle with respect
to normalized arc length `m` is positive almost everywhere with integrable logarithm, then
`∏_{j<n} (1 - |αⱼ|²) → exp ∫ log w dm` for its Verblunsky coefficients `αⱼ`. -/
theorem tendsto_verblunskyProd [IsProbabilityMeasure μ] (hS : SzegoCondition μ) :
    Tendsto (verblunskyProd μ) atTop
      (𝓝 (Real.exp (∫ z, Real.log (μ.circleWeight z) ∂normalizedCircleArcLength))) := by
  simpa using tendsto_measureReal_univ_mul_verblunskyProd hS

/-- **Szegő's theorem, the degenerate case.** If the density of a nonzero finite measure on the unit
circle fails to be positive almost everywhere, or its logarithm is not integrable, then
`∏_{j<n} (1 - |αⱼ|²) → 0` for its Verblunsky coefficients `αⱼ`. -/
theorem tendsto_verblunskyProd_zero [IsFiniteMeasure μ] [NeZero μ] (hS : ¬SzegoCondition μ) :
    Tendsto (verblunskyProd μ) atTop (𝓝 0) := by
  have h := (tendsto_measureReal_univ_mul_verblunskyProd_zero hS).const_mul (μ.real univ)⁻¹
  simpa [inv_mul_cancel_left₀ (measureReal_univ_ne_zero (μ := μ))] using h

/-- **The Szegő condition in terms of the Verblunsky coefficients.** A finite measure on the unit
circle satisfies the Szegő condition if and only if no finite set carries it and its Verblunsky
coefficients are square summable. -/
theorem szegoCondition_iff_isNontrivial_and_summable [IsFiniteMeasure μ] :
    SzegoCondition μ ↔ IsNontrivial μ ∧ Summable fun n ↦ ‖verblunsky μ n‖ ^ 2 := by
  have hprod (hμ : IsNontrivial μ) := hasProd_one_sub_zero_iff (u := fun n ↦ ‖verblunsky μ n‖ ^ 2)
    (fun _ ↦ by positivity) fun n ↦ pow_le_one₀ (norm_nonneg _) (norm_verblunsky_lt_one hμ n).le
  refine ⟨fun hS ↦ ⟨hS.isNontrivial, ?_⟩, fun ⟨hμ, hs⟩ ↦ ?_⟩
  · by_contra hs
    have h0 := ((hprod hS.isNontrivial).2 (.inr hs)).tendsto_prod_nat.const_mul (μ.real univ)
    simp only [← verblunskyProd_def, mul_zero] at h0
    exact (Real.exp_pos _).ne'
      (tendsto_nhds_unique (tendsto_measureReal_univ_mul_verblunskyProd hS) h0)
  · by_contra hS
    have : NeZero μ := ⟨by rintro rfl; exact isNontrivial_iff.1 hμ ∅ (by simp)⟩
    have hmul := (multipliable_one_sub_of_summable hs.norm).hasProd
    have hlim := hmul.tendsto_prod_nat
    simp only [← verblunskyProd_def] at hlim
    rw [tendsto_nhds_unique hlim (tendsto_verblunskyProd_zero hS), hprod hμ] at hmul
    obtain ⟨n, hn⟩ | h := hmul
    · exact (pow_lt_one₀ (norm_nonneg _) (norm_verblunsky_lt_one hμ n) two_ne_zero).ne hn
    · exact h hs

end TauCeti
