/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.GrowthOrder.Exponential
import TauCeti.Analysis.Polynomial.ComplexGrowth
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Analytic continuation of a moment-generating function

The moment-generating function of a real random variable `X` is the restriction to the real axis
of `ProbabilityTheory.complexMGF X μ`, which is analytic on the vertical strip over the interior
of the exponential-integrability domain.  A closed form for `mgf X μ` on a real interval therefore
determines `complexMGF X μ` on the whole strip above it, as soon as the proposed formula is itself
analytic there.  For an a.e.-measurable `X`, `complexMGF X μ` on the imaginary axis is the
characteristic function of the law of `X`, so this is the standard route from a moment-generating
function to a characteristic function.

For almost surely nonnegative variables under a finite measure,
`TauCeti.continuousOn_complexMGF_of_nonneg` gives continuity on the closed left
half-plane. This also covers the imaginary-axis boundary when positive exponential moments
do not exist.

`TauCeti.eqOn_complexMGF_of_eqOn_mgf` packages that continuation step, and
`MeasureTheory.charFun_eq_complexMGF_inner` supplies its vector-valued end point: on a type
carrying a real-valued pairing `⟪·, ·⟫`, the characteristic function at `t` is the value at
`Complex.I` of the complex moment-generating function of the statistic `x ↦ ⟪x, t⟫`.  The bulk of
the file carries the continuation out for the closed form

`mgf X μ t = ∏ j, (1 - 2 * t * lam j) ^ (-a j)`,

a product of real powers of a pencil of linear factors.  This is the shape taken by the trace
statistic of a Wishart matrix and, more generally, by any weighted sum of independent scaled
chi-squared variables with weights `lam j`.  On the imaginary axis the answer must be written as
an exponential of a *sum* of principal logarithms rather than as a single complex power of the
product: multiplying the factors before taking the logarithm can cross the branch cut.

Four general facts complete the file. The complex moment-generating function of a sum of
independent random variables factors, at every point and with no integrability assumption. A
random variable whose complex moment-generating function is nonzero at a point off the imaginary
axis is a.e.-measurable, so such a nonvanishing hypothesis supplies measurability for free. And
under a square-exponential moment the complex moment-generating function is entire of order at
most two, so when it has no zeros it is the exponential of a polynomial of degree at most two.
Finally, with no moment assumption, a polynomial `p` such that the complex moment-generating
function is `exp ∘ p` on all of `ℂ` has degree at most two.

## Main results

* `TauCeti.complexMGF_id_neg`: the complex moment-generating function of an even measure is even.
* `TauCeti.differentiable_complexMGF_of_integrableExpSet_eq_univ`: if all exponential moments are
  finite, the complex moment-generating function is entire.
* `TauCeti.eqOn_complexMGF_of_eqOn_mgf`: an analytic function agreeing with `mgf X μ` on an open
  convex set of reals inside the exponential-integrability domain agrees with `complexMGF X μ` on
  the vertical strip above that set.
* `TauCeti.complexMGF_eq_exp_of_mgf_eq_prod_rpow`: the value of `complexMGF X μ` at any point of
  the strip on which the pencil `1 - 2 * z.re * lam j` is positive.
* `TauCeti.complexMGF_I_eq_exp_of_mgf_eq_prod_rpow`: its value at `Complex.I`, which for a
  measurable `X` is the characteristic function of the law of `X` at `1`.
* `MeasureTheory.charFun_eq_complexMGF_inner`: for a real-valued pairing `⟪·, ·⟫`, the
  characteristic function at `t` is the value at `Complex.I` of the complex moment-generating
  function of the statistic `x ↦ ⟪x, t⟫`.
* `TauCeti.aemeasurable_of_complexMGF_ne_zero`: a random variable whose complex
  moment-generating function does not vanish at a point off the imaginary axis is
  a.e.-measurable.
* `ProbabilityTheory.IndepFun.complexMGF_add`: the complex moment-generating function of a sum of
  independent random variables is the product of theirs.
* `TauCeti.exists_complexMGF_eq_cexp_eval_of_integrable_exp_mul_sq`: if `exp (a X²)` is
  integrable for some `a > 0` and `complexMGF X μ` has no zeros, then it is `exp ∘ p` for a
  complex polynomial `p` of degree at most two.
* `TauCeti.natDegree_le_two_of_complexMGF_eq_cexp_eval`: if `complexMGF X μ = exp ∘ p` on `ℂ` for
  a complex polynomial `p`, then `p` has degree at most two.

## References

* E. Mayerhofer, *Reforming the Wishart characteristic function*,
  [arXiv:1901.09347](https://arxiv.org/abs/1901.09347), for the branch analysis that forces the
  sum-of-logarithms form.
* The identity-theorem argument follows `ProbabilityTheory.eqOn_complexMGF_of_mgf'` in
  `Mathlib/Probability/Moments/ComplexMGF.lean`.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TauCeti

/-- For an almost surely nonnegative random variable under a finite measure, the complex
moment-generating function is continuous on the closed left half-plane, including its
characteristic-function boundary. -/
theorem continuousOn_complexMGF_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hpos : ∀ᵐ ω ∂μ, 0 ≤ X ω) :
    ContinuousOn (complexMGF X μ) {z : ℂ | z.re ≤ 0} := by
  refine continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ by fun_prop)
    (fun z hz ↦ ?_) (integrable_const 1) (ae_of_all _ fun _ ↦ by fun_prop)
  filter_upwards [hpos] with ω hω
  simpa [Complex.norm_exp] using mul_nonpos_of_nonpos_of_nonneg hz hω

/-- The complex moment-generating function of an even measure is even. -/
@[simp]
theorem complexMGF_id_neg {μ : Measure ℝ} [μ.IsNegInvariant] (z : ℂ) :
    complexMGF id μ (-z) = complexMGF id μ z := by
  rw [complexMGF, ← integral_neg_eq_self]
  simp [complexMGF]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- A real random variable whose complex moment-generating function does not vanish at a point
off the imaginary axis is a.e.-measurable: there `exp (Re z * X)` is the norm of an integrable
function, and `X` is recovered from it. -/
theorem aemeasurable_of_complexMGF_ne_zero {z : ℂ} (hz : z.re ≠ 0) (h : complexMGF X μ z ≠ 0) :
    AEMeasurable X μ := by
  have hint : Integrable (fun ω ↦ cexp (z * X ω)) μ := Integrable.of_integral_ne_zero h
  refine Real.aemeasurable_of_aemeasurable_exp_mul hz ?_
  simpa [Complex.norm_exp] using hint.aestronglyMeasurable.norm.aemeasurable

/-- If the exponential moments of `X` of every order are finite, then the complex moment-generating
function of `X` is entire. -/
theorem differentiable_complexMGF_of_integrableExpSet_eq_univ
    (h : integrableExpSet X μ = Set.univ) : Differentiable ℂ (complexMGF X μ) := by
  simpa [h, differentiableOn_univ] using differentiableOn_complexMGF (X := X) (μ := μ)

/-! ### Continuation from a real interval to a vertical strip -/

/-- **Analytic continuation of a moment-generating function.**  If `g` is analytic on the vertical
strip over an open convex set `s` of reals on which the exponential moments of `X` are finite, and
`g` agrees with `mgf X μ` on `s`, then `g` agrees with `complexMGF X μ` on the whole strip. -/
theorem eqOn_complexMGF_of_eqOn_mgf {s : Set ℝ} {g : ℂ → ℂ} (hs : IsOpen s) (hconv : Convex ℝ s)
    (hsub : s ⊆ integrableExpSet X μ) (hg : AnalyticOnNhd ℂ g {z : ℂ | z.re ∈ s})
    (hmgf : ∀ t ∈ s, g t = mgf X μ t) :
    EqOn (complexMGF X μ) g {z : ℂ | z.re ∈ s} := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  have hX : AnalyticOnNhd ℂ (complexMGF X μ) {z : ℂ | z.re ∈ s} :=
    analyticOnNhd_complexMGF.mono fun _ hz ↦ interior_maximal hsub hs hz
  have hconn : IsPreconnected {z : ℂ | z.re ∈ s} :=
    (hconv.linear_preimage Complex.reLm).isPreconnected
  refine hX.eqOn_of_preconnected_of_frequently_eq hg hconn (z₀ := (t₀ : ℂ)) (by simpa using ht₀) ?_
  have hreal : ∀ᶠ x : ℝ in 𝓝[≠] t₀, complexMGF X μ x = g x := by
    filter_upwards [nhdsWithin_le_nhds (hs.mem_nhds ht₀)] with x hx
    rw [complexMGF_ofReal, hmgf x hx]
  exact (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    fun _ hx ↦ by simpa using hx).frequently hreal.frequently

/-! ### A product of real powers of a linear pencil -/

/-- The set of reals at which every factor of the pencil `1 - 2 * t * lam j` is positive is
open. -/
private theorem isOpen_setOf_forall_pencil_pos {ι : Type*} [Finite ι] (lam : ι → ℝ) :
    IsOpen {t : ℝ | ∀ j, 0 < 1 - 2 * t * lam j} := by
  simpa only [ofPred_forall] using isOpen_iInter_of_finite fun j ↦
    isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * t * lam j)

private theorem convex_setOf_forall_pencil_pos {ι : Type*} (lam : ι → ℝ) :
    Convex ℝ {t : ℝ | ∀ j, 0 < 1 - 2 * t * lam j} := by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb hab ↦ ?_
  simp only [mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
  exact fun j ↦ by linarith [mul_pos ha (hx j), mul_pos hb (hy j)]

variable {ι : Type*} [Fintype ι]

/-- On the positivity region of the pencil, the exponential of minus the sum of the principal
logarithms is the real product of powers. -/
private theorem exp_neg_sum_mul_log_eq (lam a : ι → ℝ) {t : ℝ}
    (ht : ∀ j, 0 < 1 - 2 * t * lam j) :
    cexp (-∑ j, (a j : ℂ) * Complex.log (1 - 2 * (t : ℂ) * (lam j : ℂ)))
      = ((∏ j, (1 - 2 * t * lam j) ^ (-a j) : ℝ) : ℂ) := by
  rw [← Finset.sum_neg_distrib, Complex.exp_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_cpow (ht j).le, Complex.cpow_def_of_ne_zero (mod_cast (ht j).ne')]
  push_cast
  congr 1
  ring

private theorem analyticOnNhd_exp_neg_sum_mul_log (lam a : ι → ℝ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ cexp (-∑ j, (a j : ℂ) * Complex.log (1 - 2 * z * (lam j : ℂ))))
      {z : ℂ | z.re ∈ {t : ℝ | ∀ j, 0 < 1 - 2 * t * lam j}} := by
  refine .cexp (.neg (Finset.analyticOnNhd_fun_sum _ fun j _ ↦ analyticOnNhd_const.mul
    (AnalyticOnNhd.clog (by fun_prop) fun z hz ↦ mem_slitPlane_iff.2 (.inl ?_))))
  simpa using hz j

/-- **Continuation of a product-of-powers moment-generating function.**  If the
moment-generating function of `X` is the product `∏ j, (1 - 2 * t * lam j) ^ (-a j)` wherever
every factor of the pencil is positive, then `complexMGF X μ` is given at every point of the
corresponding vertical strip by the exponential of minus the sum of the principal logarithms.

The value is *not* a principal complex power of `∏ j, (1 - 2 * z * lam j)`: collecting the factors
before taking the logarithm can cross the branch cut. -/
theorem complexMGF_eq_exp_of_mgf_eq_prod_rpow (lam a : ι → ℝ)
    (hmgf : ∀ t : ℝ, (∀ j, 0 < 1 - 2 * t * lam j) →
      mgf X μ t = ∏ j, (1 - 2 * t * lam j) ^ (-a j))
    {z : ℂ} (hz : ∀ j, 0 < 1 - 2 * z.re * lam j) :
    complexMGF X μ z = cexp (-∑ j, (a j : ℂ) * Complex.log (1 - 2 * z * (lam j : ℂ))) := by
  refine eqOn_complexMGF_of_eqOn_mgf (isOpen_setOf_forall_pencil_pos lam)
    (convex_setOf_forall_pencil_pos lam) (fun t ht ↦ ?_)
    (analyticOnNhd_exp_neg_sum_mul_log lam a) (fun t ht ↦ ?_) hz
  · -- A nonzero moment-generating function forces the exponential moment to be finite.
    by_contra hcon
    have hpos : 0 < ∏ j, (1 - 2 * t * lam j) ^ (-a j) :=
      Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (ht j) _
    rw [← hmgf t ht, mgf_undef hcon] at hpos
    exact hpos.false
  · rw [exp_neg_sum_mul_log_eq lam a ht, hmgf t ht]

/-- The value of `complexMGF X μ` at `Complex.I`, for a moment-generating function that is a
product of real powers of a linear pencil.  Every factor `1 - 2 * I * lam j` has real part `1`, so
the principal logarithms are unambiguous.

For a measurable `X` this is the characteristic function of the law of `X` at `1`, by
`ProbabilityTheory.complexMGF_mul_I`. -/
theorem complexMGF_I_eq_exp_of_mgf_eq_prod_rpow (lam a : ι → ℝ)
    (hmgf : ∀ t : ℝ, (∀ j, 0 < 1 - 2 * t * lam j) →
      mgf X μ t = ∏ j, (1 - 2 * t * lam j) ^ (-a j)) :
    complexMGF X μ Complex.I =
      cexp (-∑ j, (a j : ℂ) * Complex.log (1 - 2 * Complex.I * (lam j : ℂ))) :=
  complexMGF_eq_exp_of_mgf_eq_prod_rpow lam a hmgf fun j ↦ by simp

end TauCeti

/-! ### The characteristic function of a real-valued pairing -/

namespace MeasureTheory

open scoped RealInnerProductSpace in
/-- For a type carrying a real-valued pairing `⟪·, ·⟫`, the characteristic function at `t` is the
value at `Complex.I` of the complex moment-generating function of the statistic `x ↦ ⟪x, t⟫`.  This
is the vector-valued companion of `ProbabilityTheory.complexMGF_id_mul_I`, and it is how a closed
form for the moment-generating function of such a statistic turns into a characteristic function.
No inner-product axioms are needed: both sides read off the same `Inner ℝ E` instance. -/
theorem charFun_eq_complexMGF_inner {E : Type*} [Inner ℝ E] [MeasurableSpace E] (μ : Measure E)
    (t : E) : charFun μ t = complexMGF (fun x ↦ ⟪x, t⟫) μ Complex.I := by
  simp only [charFun_apply, complexMGF, mul_comm]

end MeasureTheory

namespace ProbabilityTheory.IndepFun

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ}

/-- The complex moment-generating function of a sum of independent real random variables is the
product of their complex moment-generating functions, at every point and with no integrability
assumption: where one factor is not integrable its value is `0` on both sides. -/
theorem complexMGF_add (h : X ⟂ᵢ[μ] Y) (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (z : ℂ) : complexMGF (X + Y) μ z = complexMGF X μ z * complexMGF Y μ z := by
  simp only [complexMGF, Pi.add_apply, ofReal_add, mul_add, Complex.exp_add]
  exact (h.comp (φ := fun x : ℝ ↦ cexp (z * x)) (ψ := fun x : ℝ ↦ cexp (z * x)) (by fun_prop)
    (by fun_prop)).integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)

end ProbabilityTheory.IndepFun

/-! ### Zero-free complex moment-generating functions -/

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- **An entire complex moment-generating function without zeros, under a square-exponential
moment, is the exponential of a quadratic polynomial.** If `exp (a X²)` is integrable for some
`a > 0` and `complexMGF X μ` has no zeros, then `complexMGF X μ = exp ∘ p` for a complex
polynomial `p` of degree at most two: `complexMGF X μ` is entire of order at most two, since
`‖complexMGF X μ z‖ ≤ exp (‖z‖² / (4 a)) ∫ exp (a X²)`. -/
theorem exists_complexMGF_eq_cexp_eval_of_integrable_exp_mul_sq {a : ℝ} (ha : 0 < a)
    (hint : Integrable (fun ω ↦ Real.exp (a * X ω ^ 2)) μ) (hne : ∀ z, complexMGF X μ z ≠ 0) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ 2 ∧ ∀ z, complexMGF X μ z = cexp (p.eval z) := by
  have hX : AEMeasurable X μ := aemeasurable_of_complexMGF_ne_zero (z := 1) one_ne_zero (hne 1)
  have hdiff : Differentiable ℂ (complexMGF X μ) :=
    differentiable_complexMGF_of_integrableExpSet_eq_univ
      (integrableExpSet_eq_univ_of_integrable_exp_mul_sq ha hX hint)
  -- `‖complexMGF X μ z‖ ≤ K exp (‖z‖² / (4 a))`, with `K = ∫ exp (a X²)`: order at most two.
  set K := ∫ ω, Real.exp (a * X ω ^ 2) ∂μ
  have hbound (z : ℂ) : ‖complexMGF X μ z‖ ≤ K * ‖Real.exp (1 / (4 * a) * ‖z‖ ^ (2 : ℝ))‖ := by
    refine norm_complexMGF_le_mgf.trans
      ((mgf_le_exp_mul_integral_exp_mul_sq ha hint z.re).trans ?_)
    rw [mul_comm, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    rw [Real.rpow_two, one_div_mul_eq_div]
    gcongr ?_ / _
    exact sq_le_sq.2 ((abs_re_le_norm z).trans (le_abs_self _))
  have horder : OrderLE (complexMGF X μ) 2 := orderLE_def.2 fun _ hA' ↦
    (Asymptotics.IsBigO.of_bound K (.of_forall hbound)).trans (isBigO_exp_mul_norm_rpow _ hA')
  obtain ⟨p, hp, hpX⟩ := horder.exists_eq_cexp_polynomial_eval_of_forall_ne_zero hdiff hne
  exact ⟨p, by simpa using hp, hpX⟩

/-- If the complex moment-generating function of `X` is `exp ∘ p` on all of `ℂ` for a complex
polynomial `p`, then `p` has degree at most two. No moment or finiteness assumption is needed. -/
theorem natDegree_le_two_of_complexMGF_eq_cexp_eval {p : Polynomial ℂ}
    (h : ∀ z, complexMGF X μ z = cexp (p.eval z)) : p.natDegree ≤ 2 := by
  refine Polynomial.natDegree_le_two_of_eventually_re_eval_le (.of_forall fun z ↦ ?_)
  -- This is `‖complexMGF X μ z‖ ≤ mgf X μ (Re z) = ‖complexMGF X μ (Re z)‖`.
  rw [← Real.exp_le_exp, ← norm_exp, ← norm_exp, ← h, ← h, complexMGF_ofReal, norm_real,
    Real.norm_of_nonneg mgf_nonneg]
  exact norm_complexMGF_le_mgf

end TauCeti
